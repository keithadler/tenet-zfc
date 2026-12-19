using TenetZfc.Metamath;
using Proof = (System.Collections.Generic.List<string> Proof, TenetZfc.Metamath.Expr Proves);

namespace TenetZfc;

/// <summary>
/// Nat's arithmetic by its recursion equations (docs/mathlib.md), as Lean's smart unfolding does: Nat.add, Nat.sub,
/// Nat.mul, Nat.pred, Nat.ble and Nat.beq are compiled through brecOn, so unfolding one step of them in a conversion
/// drags Nat.below and PProd through hundreds of conversions (Nat.sqrt_le: about 200 unfolds, about 41,000
/// conversions). Instead, the argument the function recurses on is brought to Nat.zero or Nat.succ X, and the matching
/// equation, add a (succ b) = succ (add a b) and the like, is cited: a lemma over class variables, proved once by the
/// ordinary conversion (so trust is unchanged) under the universe hypothesis and the arguments' membership in Nat,
/// |- ( ( ( U e. … /\ A e. Nat ) /\ B e. Nat ) -> L = R ). Anything that doesn't fit falls back to the ordinary step.
/// </summary>
public sealed partial class Model
{
    private readonly HashSet<string> _natEqInProgress = new();

    /// <summary>
    /// A covered call whose recursion argument is stuck (not zero, succ or a literal) is first left as it is, as a
    /// stuck recursor isn't reduced; a conversion that fails after leaving one so is redone unfolding everything (Conv).
    /// Nat.sqrt_le (docs/mathlib.md) reached the same point in 4.5 minutes instead of 92, with the fallback taken 3
    /// times. TENET_NAT_UNFOLD_STUCK turns it off.
    /// </summary>
    private static readonly bool NatNeutral = System.Environment.GetEnvironmentVariable("TENET_NAT_UNFOLD_STUCK") is null;
    private bool _natStuck;
    private bool _natNeutralOff;
    private int _natNeutralSkips;

    /// <summary>One step of f args by f's recursion equation, with ( ph -> ⟦f args⟧ = ⟦next⟧ ), or null.</summary>
    private (Expr, Proof)? NatEqStep(PCtx c, Const k, List<Expr> args)
    {
        _natStuck = false;
        string f = BaseName(k.Name);
        int arity = f == "Nat.pred" ? 1 : 2;
        if (f is not ("Nat.add" or "Nat.sub" or "Nat.mul" or "Nat.pred" or "Nat.ble" or "Nat.beq" or "Nat.shiftRight" or "Nat.shiftLeft") || args.Count != arity || k.Levels.Length != 0)
        {
            return null;
        }
        try
        {
            // The arguments the equations match on, each brought to Nat.zero or Nat.succ X: the last for add, sub and
            // mul; the only one for pred; both, the first first, for ble and beq.
            var shaped = new List<Expr>(args);
            Proof cur = _d.Refl(c.Ph, TrIn(c, t.MkApp(k, args)));
            var which = f switch
            {
                "Nat.pred" => new[] { 0 },
                "Nat.ble" or "Nat.beq" => new[] { 0, 1 },
                _ => new[] { 1 },
            };
            var forms = new Dictionary<int, (bool Succ, Expr? Pred)>();
            foreach (int i in which)
            {
                if (ToCtor(c, shaped[i], allowBig: f == "Nat.pred") is not (Expr ctor, Proof pc, bool isSucc, var pred))
                {
                    _natStuck = true;
                    return null;
                }
                if (!ReferenceEquals(ctor, shaped[i]))
                {
                    cur = _d.Trans(cur, ArgCong(c, k, shaped, i, pc));
                    shaped[i] = ctor;
                }
                forms[i] = (isSucc, pred);
                // ble's first argument at zero decides it alone.
                if (f == "Nat.ble" && i == 0 && !isSucc)
                {
                    break;
                }
            }
            (string shape, Expr[] vars) = f switch
            {
                "Nat.pred" => forms[0].Succ ? ("succ", new[] { forms[0].Pred! }) : ("zero", Array.Empty<Expr>()),
                "Nat.ble" when !forms[0].Succ => ("zero_any", new[] { shaped[1] }),
                "Nat.ble" or "Nat.beq" => (forms[0].Succ, forms[1].Succ) switch
                {
                    (true, true) => ("succ_succ", new[] { forms[0].Pred!, forms[1].Pred! }),
                    (true, false) => ("succ_zero", new[] { forms[0].Pred! }),
                    (false, true) => ("zero_succ", new[] { forms[1].Pred! }),
                    _ => ("zero_zero", Array.Empty<Expr>()),
                },
                _ => forms[1].Succ ? ("succ", new[] { shaped[0], forms[1].Pred! }) : ("zero", new[] { shaped[0] }),
            };
            if (NatEqLemma(k, f, shape, vars.Length) is not string label)
            {
                return null;
            }
            Expr next = NatEqRhs(k, f, shape, vars);
            Proof inst = CiteNatEq(c, label, vars);
            if (Lhs(inst) != Rhs(cur))
            {
                inst = _d.Trans(AlphaTo(c, Rhs(cur), Lhs(inst)), inst);
            }
            return (next, Reconcile(c, _d.Trans(cur, inst), next));
        }
        catch (Refused e)
        {
            Debug($"NatEqStep {f}: {e.Message}");
            return null;
        }
    }

    /// <summary>x in constructor form: ( ph -> ⟦x⟧ = ⟦Nat.zero⟧ ) or ( ph -> ⟦x⟧ = ⟦Nat.succ X⟧ ), or null.</summary>
    private (Expr Ctor, Proof P, bool Succ, Expr? Pred)? ToCtor(PCtx c, Expr x, bool allowBig = false)
    {
        (Expr w, Proof pw) = WhnfFull(c, x);
        if (w is NatLit lit)
        {
            // A big literal only for Nat.pred, which takes one step ( x - 1 on UInt32.size ); the others would walk it.
            (Expr ctor, Proof pl) = LitToCtor(c, lit.Value, allowBig);
            (w, pw) = (ctor, _d.Trans(pw, pl));
        }
        Expr head = Ops.Spine(w, out List<Expr> wargs);
        if (head is not Const hk || hk.Levels.Length != 0)
        {
            return null;
        }
        string h = $"{hk.Name}";
        return h switch
        {
            "Nat.zero" when wargs.Count == 0 => (w, pw, false, null),
            "Nat.succ" when wargs.Count == 1 => (w, pw, true, wargs[0]),
            _ => null,
        };
    }

    /// <summary>The right-hand side of f's equation for this shape, at these arguments.</summary>
    private Expr NatEqRhs(Const k, string f, string shape, Expr[] v)
    {
        Expr zero = t.Const(t.Of("Nat.zero"), []), succ = t.Const(t.Of("Nat.succ"), []);
        Expr tt = t.Const(t.Of("Bool.true"), []), ff = t.Const(t.Of("Bool.false"), []);
        Expr Op(string name, params Expr[] xs) => t.MkApp(name == f ? k : t.Const(t.Of(name), []), xs);
        Expr nat = t.Const(t.Of("Nat"), []);
        // Constants at closed levels are instances named by their levels (Monomorph.cs): HDiv.hDiv.{0,0,0}.
        Expr Inst(string name, string levels) => t.Const(t.Str(t.Of(name), levels), []);
        Expr Two() => t.MkApp(Inst("OfNat.ofNat", "{0}"), [nat, t.Nat(2), t.App(t.Const(t.Of("instOfNatNat"), []), t.Nat(2))]);
        Expr Bin(string h, string inst, string natInst, Expr a, Expr b) => t.MkApp(Inst(h, "{0,0,0}"),
            [nat, nat, nat, t.MkApp(Inst(inst, "{0}"), [nat, t.Const(t.Of(natInst), [])]), a, b]);
        return (f, shape) switch
        {
            ("Nat.add", "zero") => v[0],
            ("Nat.add", "succ") => t.App(succ, Op("Nat.add", v[0], v[1])),
            ("Nat.sub", "zero") => v[0],
            ("Nat.sub", "succ") => Op("Nat.pred", Op("Nat.sub", v[0], v[1])),
            ("Nat.mul", "zero") => zero,
            ("Nat.mul", "succ") => Op("Nat.add", Op("Nat.mul", v[0], v[1]), v[0]),
            ("Nat.pred", "zero") => zero,
            ("Nat.pred", "succ") => v[0],
            // shiftRight n (succ m) = shiftRight n m / 2 and shiftLeft n (succ m) = shiftLeft (2 * n) m, as Lean wrote
            // them (HDiv and HMul at Nat, the literal 2 through OfNat).
            ("Nat.shiftRight", "zero") or ("Nat.shiftLeft", "zero") => v[0],
            ("Nat.shiftRight", "succ") => Bin("HDiv.hDiv", "instHDiv", "Nat.instDiv", Op("Nat.shiftRight", v[0], v[1]), Two()),
            ("Nat.shiftLeft", "succ") => Op("Nat.shiftLeft", Bin("HMul.hMul", "instHMul", "instMulNat", Two(), v[0]), v[1]),
            ("Nat.ble", "zero_any") => tt,
            ("Nat.ble", "succ_zero") => ff,
            ("Nat.ble", "succ_succ") => Op("Nat.ble", v[0], v[1]),
            ("Nat.beq", "zero_zero") => tt,
            ("Nat.beq", "zero_succ") => ff,
            ("Nat.beq", "succ_zero") => ff,
            ("Nat.beq", "succ_succ") => Op("Nat.beq", v[0], v[1]),
            _ => throw new Refused($"no equation for {f} at {shape}"),
        };
    }

    /// <summary>The left-hand side of f's equation for this shape, at these arguments.</summary>
    private Expr NatEqLhs(Const k, string f, string shape, Expr[] v)
    {
        Expr zero = t.Const(t.Of("Nat.zero"), []), succ = t.Const(t.Of("Nat.succ"), []);
        Expr S1(Expr x) => t.App(succ, x);
        return (f, shape) switch
        {
            ("Nat.pred", "zero") => t.App(k, zero),
            ("Nat.pred", "succ") => t.App(k, S1(v[0])),
            ("Nat.ble", "zero_any") => t.MkApp(k, [zero, v[0]]),
            (_, "zero_zero") => t.MkApp(k, [zero, zero]),
            (_, "zero_succ") => t.MkApp(k, [zero, S1(v[0])]),
            (_, "succ_zero") => t.MkApp(k, [S1(v[0]), zero]),
            (_, "succ_succ") => t.MkApp(k, [S1(v[0]), S1(v[1])]),
            (_, "zero") => t.MkApp(k, [v[0], zero]),
            (_, "succ") => t.MkApp(k, [v[0], S1(v[1])]),
            _ => throw new Refused($"no equation for {f} at {shape}"),
        };
    }

    /// <summary>
    /// The lemma for f's equation at this shape, |- ( ( ( U e. … /\ A e. Nat ) /\ B e. Nat ) -> L = R ), proved by the
    /// ordinary conversion the first time it is asked for. Null while it is being proved (the ordinary path then runs).
    /// </summary>
    private string? NatEqLemma(Const k, string f, string shape, int n)
    {
        string label = $"lean-eqn-{f}-{shape}";
        if (pr.Database.Statements.ContainsKey(label))
        {
            return label;
        }
        if (!_natEqInProgress.Add(label))
        {
            return null;
        }
        try
        {
            Expr nat = t.Const(t.Of("Nat"), []);
            var c0 = new PCtx { Ph = UHyp };
            string natText = TrIn(c0, nat);
            var vars = new Expr[n];
            for (int i = 0; i < n; i++)
            {
                ulong id = ulong.MaxValue - 16 - (ulong)i;
                string name = ClassVars[i];
                string hyp = $"{name} e. {natText}";
                c0.Ph = $"( {c0.Ph} /\\ {hyp} )";
                vars[i] = t.FVar(id);
                c0.Vars[id] = name;
                c0.Types[id] = nat;
            }
            for (int i = 0; i < n; i++)
            {
                ulong id = ulong.MaxValue - 16 - (ulong)i;
                c0.Mems[id] = (Hyp(c0.Ph, $"{ClassVars[i]} e. {natText}") ?? throw new Refused("no membership"), natText);
            }
            Expr lhs = NatEqLhs(k, f, shape, vars), rhs = NatEqRhs(k, f, shape, vars);
            Proof p = Conv(c0, lhs, rhs);
            EmitLemma(label, $"{f}'s recursion equation ({shape}), proved once by the ordinary conversion and cited where the conversion unfolds {f}.", p);
            return label;
        }
        finally
        {
            _natEqInProgress.Remove(label);
        }
    }

    /// <summary>( ph -> L = R ) at these arguments: the lemma instantiated, its hypotheses discharged.</summary>
    private Proof CiteNatEq(PCtx c, string label, Expr[] vars)
    {
        Expr nat = t.Const(t.Of("Nat"), []);
        string natText = TrIn(c, nat);
        var sub = new Dictionary<string, string> { ["U"] = "U" };
        Proof hyps = Hyp(c.Ph, UHyp) ?? throw new Refused($"no {UHyp}");
        for (int i = 0; i < vars.Length; i++)
        {
            string at = TrIn(c, vars[i]);
            sub[ClassVars[i]] = at;
            hyps = _d.Jca(hyps, Check(c, vars[i], nat, natText));
        }
        return _d.Syl(hyps, pr.Apply(label, sub));
    }

    // ---- literal arithmetic in one step ------------------------------------------------------------------------

    /// <summary>Builds the Nat bridge up to lean-nat-litadd, -litmul and -litpow in this run (set by the theorem translator).</summary>
    internal Action? NatBridgeBuilder { get; set; }

    /// <summary>Adds the division bridge on its own (TheoremTranslator.BuildNatDivBridge): for a run whose library has the
    /// rest of the Nat bridge, so EnsureNatBridge builds nothing, but not lean-nat-litdiv.</summary>
    internal Action? NatDivBuilder { get; set; }

    private bool _natDivTried;

    private bool _natBridgeBuilding, _natBridgeFailed;
    private DecimalArith? _arith;

    /// <summary>For the bridge built inside this run: its theorems are written as this run's lemmas.</summary>
    internal void EmitBridgeLemma(string label, string comment, Proof p) => EmitLemma(label, comment, p);

    /// <summary>Whether lean-nat-litadd, -litmul and -litpow are there: from a library, or built now, once.</summary>
    private bool EnsureNatBridge()
    {
        if (pr.Database.Statements.ContainsKey("lean-nat-litpow"))
        {
            return true;
        }
        if (_natBridgeBuilding || _natBridgeFailed || NatBridgeBuilder is null)
        {
            return false;
        }
        _natBridgeBuilding = true;
        try
        {
            NatBridgeBuilder();
            return pr.Database.Statements.ContainsKey("lean-nat-litpow");
        }
        catch (Refused e)
        {
            Debug($"NatLitStep: no bridge: {e.Message}");
            _natBridgeFailed = true;
            return false;
        }
        finally
        {
            _natBridgeBuilding = false;
        }
    }

    /// <summary>The Nat bridge with its division rules: built here if a library brought the bridge without them. Tried once.</summary>
    private bool EnsureNatDivBridge(string label)
    {
        if (!EnsureNatBridge())
        {
            return false;
        }
        if (pr.Database.Statements.ContainsKey(label))
        {
            return true;
        }
        if (_natDivTried || _natBridgeBuilding || NatDivBuilder is null)
        {
            return false;
        }
        _natDivTried = true;
        _natBridgeBuilding = true;
        try
        {
            NatDivBuilder();
        }
        finally
        {
            _natBridgeBuilding = false;
        }
        Debug($"NatDivBridge: built on its own, {label} {(pr.Database.Statements.ContainsKey(label) ? "now there" : "still missing")}");
        return pr.Database.Statements.ContainsKey(label);
    }

    /// <summary>
    /// The value of a term that is plainly a literal: a literal, OfNat.ofNat Nat n inst, Nat.zero, Nat.succ of one, or a
    /// constant defined as one (UInt8.size). Read off the term; nothing is reduced and nothing is proved.
    /// </summary>
    private System.Numerics.BigInteger? LitValue(Expr x, int depth = 0)
    {
        if (x is NatLit l)
        {
            return l.Value;
        }
        if (depth > 64 || Ops.Spine(x, out List<Expr> a) is not Const k)
        {
            return null;
        }
        string n = BaseName(k.Name);
        return (n, a.Count) switch
        {
            ("OfNat.ofNat", 3) when a[1] is NatLit o => o.Value,
            ("Nat.zero", 0) => System.Numerics.BigInteger.Zero,
            ("Nat.succ", 1) => LitValue(a[0], depth + 1) + 1,
            // Arithmetic on literals, bare or through Lean's notation at Nat (its first argument): what NatLitStep
            // itself evaluates when the term is reduced.
            ("Nat.add" or "Nat.mul" or "Nat.pow", 2) => LitArith(n, LitValue(a[0], depth + 1), LitValue(a[1], depth + 1)),
            ("HAdd.hAdd" or "HMul.hMul" or "HPow.hPow", 6) when a[0] is Const { Levels.Length: 0 } ty && $"{ty.Name}" == "Nat" =>
                LitArith(n, LitValue(a[4], depth + 1), LitValue(a[5], depth + 1)),
            (_, 0) when env.Find(k.Name) is { Kind: ConstKind.Definition, Value: Expr v } => LitValue(v, depth + 1),
            _ => null,
        };
    }

    private static System.Numerics.BigInteger? LitArith(string op, System.Numerics.BigInteger? a, System.Numerics.BigInteger? b)
    {
        if (a is not { } x || b is not { } y)
        {
            return null;
        }
        return op switch
        {
            "Nat.add" or "HAdd.hAdd" => x + y,
            "Nat.mul" or "HMul.hMul" => x * y,
            _ when y > 4096 || (x > 1 && (double)y * System.Numerics.BigInteger.Log10(x) > 400) => null,
            _ => System.Numerics.BigInteger.Pow(x, (int)y),
        };
    }

    /// <summary>
    /// A term reduced to a literal: its value and ( ph -> ⟦x⟧ = ⟦n⟧ ) (no proof when x is that literal already), or
    /// null when it doesn't reduce to one. Weak head normal form, then under Nat.succ: what the kernel does to an
    /// argument of Nat.ble before it computes ( UInt32.toNat of a constant, succ ( 2 ^ 8 ) ).
    /// </summary>
    private (System.Numerics.BigInteger Value, Proof? P)? LitOf(PCtx c, Expr x, int depth = 0)
    {
        if (x is NatLit xl)
        {
            return (xl.Value, null);
        }
        if (depth > 16)
        {
            return null;
        }
        (Expr w, Proof pw) = WhnfFull(c, x);
        if (w is NatLit wl)
        {
            return (wl.Value, pw);
        }
        Proof hu = Hyp(c.Ph, UHyp) ?? throw new Refused($"no {UHyp}");
        Proof Aligned(Proof step) => Lhs(step) == Rhs(pw) ? _d.Trans(pw, step) : _d.Trans(pw, _d.Trans(AlphaTo(c, Rhs(pw), Lhs(step)), step));
        Expr head = Ops.Spine(w, out List<Expr> a);
        if (head is Const { Levels.Length: 0 } hk && $"{hk.Name}" == "Nat.zero" && a.Count == 0 && pr.Database.Statements.ContainsKey("lean-nat-litzero"))
        {
            return (0, Aligned(_d.Syl(hu, pr.Apply("lean-nat-litzero", S(("U", "U"))))));
        }
        if (head is Const { Levels.Length: 0 } sk && $"{sk.Name}" == "Nat.succ" && a.Count == 1 && pr.Database.Statements.ContainsKey("lean-nat-litsucc")
            && LitOf(c, a[0], depth + 1) is var (m, inner))
        {
            if (inner is not null)
            {
                pw = _d.Trans(pw, ArgCong(c, head, a, 0, inner.Value));
            }
            _arith ??= new DecimalArith(pr, pr.Database);
            string A = DecimalArith.Numeral(m), C = DecimalArith.Numeral(m + 1);
            Proof cf = pr.Apply("pm3.2i", S(("ph", $"{C} e. NN0"), ("ps", $"( {A} + 1 ) = {C}")), _arith.Nn0(m + 1), _arith.Add(m, 1));
            Proof hyps = _d.Jca(_d.Jca(hu, _d.Lift(c.Ph, _arith.Nn0(m))), _d.Lift(c.Ph, cf));
            return (m + 1, Aligned(_d.Syl(hyps, pr.Apply("lean-nat-litsucc", S(("U", "U"), ("A", A), ("C", C))))));
        }
        return null;
    }

    /// <summary>
    /// Nat.div or Nat.mod at two literals (the divisor not 0), in one step at any size: ( ph -> ⟦f a b⟧ = ⟦q⟧ ) by
    /// lean-nat-litdiv or lean-nat-litmod (NatBridge.Div.cs) and set.mm's decimal arithmetic for ( ( r + e ) + 1 ) = b and
    /// ( ( b x. q ) + r ) = a. Unfolding Nat.div runs on fuel and well-founded recursion, a long way even at 15 / 2.
    /// </summary>
    private (Expr, Proof)? NatDivStep(PCtx c, Const k, List<Expr> args, string f)
    {
        // Each argument plainly a literal, or closed and to be reduced to one (Nat.shiftRight 15 4 is
        // shiftRight 15 3 / 2: the dividend is a closed call, evaluated first, as the kernel does).
        System.Numerics.BigInteger? l0 = LitValue(args[0]), l1 = LitValue(args[1]);
        if ((l0 is null && Open(args[0])) || (l1 is null && Open(args[1])) || l1 is { IsZero: true })
        {
            return null;
        }
        static bool Open(Expr x) => x.HasFVar || x.LooseBVarRange > 0;
        try
        {
            string label = f == "Nat.div" ? "lean-nat-litdiv" : "lean-nat-litmod";
            if (!EnsureNatDivBridge(label))
            {
                return null;
            }
            var shaped = new List<Expr>(args);
            Proof cur = _d.Refl(c.Ph, TrIn(c, t.MkApp(k, args)));
            var v = new System.Numerics.BigInteger[2];
            for (int i = 0; i < 2; i++)
            {
                if (LitOf(c, shaped[i]) is not var (wv, wp) || (i == 0 ? l0 : l1) is { } lv && wv != lv)
                {
                    return null;
                }
                v[i] = wv;
                if (wp is { } pl)
                {
                    cur = _d.Trans(cur, ArgCong(c, k, shaped, i, pl));
                    shaped[i] = t.Nat(v[i]);
                }
            }
            System.Numerics.BigInteger r0 = v[0], r1 = v[1];
            if (r1.IsZero)
            {
                return null;
            }
            System.Numerics.BigInteger q = System.Numerics.BigInteger.Divide(r0, r1), r = r0 - q * r1, e = r1 - r - 1;
            _arith ??= new DecimalArith(pr, pr.Database);
            string A = DecimalArith.Numeral(r0), B = DecimalArith.Numeral(r1), Q = DecimalArith.Numeral(q), R = DecimalArith.Numeral(r), E = DecimalArith.Numeral(e);
            string P = DecimalArith.Numeral(r1 * q);
            // ( ( B x. Q ) + R ) = A, from ( B x. Q ) = P and ( P + R ) = A.
            Proof prodR = pr.Apply("oveq1i", S(("A", $"( {B} x. {Q} )"), ("B", P), ("C", R), ("F", "+")), _arith.Mul(r1, q));
            Proof val = pr.Apply("eqtri", S(("A", $"( ( {B} x. {Q} ) + {R} )"), ("B", $"( {P} + {R} )"), ("C", A)), prodR, _arith.Add(r1 * q, r));
            Proof below = _arith.AddPlusOne(r, e);   // ( ( R + E ) + 1 ) = B
            Proof ab = pr.Apply("pm3.2i", S(("ph", $"{A} e. NN0"), ("ps", $"{B} e. NN0")), _arith.Nn0(r0), _arith.Nn0(r1));
            Proof re = pr.Apply("pm3.2i", S(("ph", $"{R} e. NN0"), ("ps", $"{E} e. NN0")), _arith.Nn0(r), _arith.Nn0(e));
            Proof qre = pr.Apply("pm3.2i", S(("ph", $"{Q} e. NN0"), ("ps", $"( {R} e. NN0 /\\ {E} e. NN0 )")), _arith.Nn0(q), re);
            Proof facts = pr.Apply("pm3.2i", S(("ph", $"( ( {R} + {E} ) + 1 ) = {B}"), ("ps", $"( ( {B} x. {Q} ) + {R} ) = {A}")), below, val);
            Proof spec = pr.Apply("pm3.2i", S(("ph", $"( {Q} e. NN0 /\\ ( {R} e. NN0 /\\ {E} e. NN0 ) )"), ("ps", $"( ( ( {R} + {E} ) + 1 ) = {B} /\\ ( ( {B} x. {Q} ) + {R} ) = {A} )")), qre, facts);
            Proof hu = Hyp(c.Ph, UHyp) ?? throw new Refused($"no {UHyp}");
            Proof hyps = _d.Jca(_d.Jca(hu, _d.Lift(c.Ph, ab)), _d.Lift(c.Ph, spec));
            Proof step = _d.Syl(hyps, pr.Apply(label, S(("U", "U"), ("A", A), ("B", B), ("Q", Q), ("R", R), ("E", E))));
            if (Lhs(step) != Rhs(cur))
            {
                step = _d.Trans(AlphaTo(c, Rhs(cur), Lhs(step)), step);
            }
            Expr next = t.Nat(f == "Nat.div" ? q : r);
            Debug($"NatLitStep {f} {r0} {r1}");
            return (next, Reconcile(c, _d.Trans(cur, step), next));
        }
        catch (Exception ex) when (ex is Refused or InvalidOperationException)
        {
            Debug($"NatLitStep {f}: {ex.Message}");
            return null;
        }
    }

    /// <summary>
    /// Nat.add, Nat.mul, Nat.pow or Nat.ble at two literals, in one step: ( ph -> ⟦f a b⟧ = ⟦c⟧ ) for the literal (or
    /// Bool) c the kernel computes, by lean-nat-litadd, -litmul, -litpow, -litble-t or -litble-f (NatBridge.LiteralRules,
    /// NatBleRules) and set.mm's decimal arithmetic (DecimalArith). Only past 10, where unfolding one successor at a
    /// time stops being possible (UInt8.size = 2 ^ 8, 2 ^ 32, 2 ^ 64, decide ( 0 &lt; 2 ^ 32 )); small numbers keep the
    /// recursion equations. Null when it doesn't apply.
    /// </summary>
    private (Expr, Proof)? NatLitStep(PCtx c, Const k, List<Expr> args)
    {
        string f = BaseName(k.Name);
        if (f is not ("Nat.add" or "Nat.mul" or "Nat.pow" or "Nat.ble" or "Nat.beq" or "Nat.div" or "Nat.mod") || args.Count != 2 || k.Levels.Length != 0 || lowered || _natBridgeBuilding
            )
        {
            return null;
        }
        if (f is "Nat.div" or "Nat.mod")
        {
            return NatDivStep(c, k, args, f);
        }
        // Both plainly literals; or, for Nat.ble, one a literal past 10 and the other to be reduced (the recursion
        // equations can't take a literal past 10 apart, so nothing is lost by trying).
        System.Numerics.BigInteger? r0 = LitValue(args[0]), r1 = LitValue(args[1]);
        bool reduce = (f is "Nat.ble" or "Nat.beq") && ((r0 is null && r1 > 10) || (r1 is null && r0 > 10));
        // Or a literal and a bare constant that may reduce to one: 2 ^ System.Platform.numBits, where numBits is
        // the first field of a structure value and not a literal by definition.
        reduce |= (r0 is null) != (r1 is null) && args[r0 is null ? 0 : 1] is Const { Levels.Length: 0 };
        if ((r0 is null || r1 is null) && !reduce)
        {
            return null;
        }
        try
        {
            System.Numerics.BigInteger v0 = r0 ?? 0, v1 = r1 ?? 0;
            Proof?[] argEq = [null, null];
            if (reduce)
            {
                if (!EnsureNatBridge() || !pr.Database.Statements.ContainsKey(f == "Nat.beq" ? "lean-nat-litbeq-gt" : "lean-nat-litble-f")
                    || LitOf(c, args[0]) is not var (w0, p0) || LitOf(c, args[1]) is not var (w1, p1))
                {
                    return null;
                }
                (v0, v1, argEq) = (w0, w1, [p0, p1]);
            }
            if (f == "Nat.pow" && (v1 > 4096 || (v0 > 1 && (double)v1 * System.Numerics.BigInteger.Log10(v0) > 400)))
            {
                return null;   // a number of more than 400 digits
            }
            System.Numerics.BigInteger r = f switch
            {
                "Nat.add" => v0 + v1,
                "Nat.mul" => v0 * v1,
                "Nat.pow" => System.Numerics.BigInteger.Pow(v0, (int)v1),
                _ => 0,
            };
            if (v0 <= 10 && v1 <= 10 && r <= 10)
            {
                return null;
            }
            if (!EnsureNatBridge() || (f == "Nat.ble" && !pr.Database.Statements.ContainsKey("lean-nat-litble-f"))
                || (f == "Nat.beq" && !pr.Database.Statements.ContainsKey("lean-nat-litbeq-gt")))
            {
                return null;
            }
            var shaped = new List<Expr>(args);
            Proof cur = _d.Refl(c.Ph, TrIn(c, t.MkApp(k, args)));
            var v = new[] { v0, v1 };
            for (int i = 0; i < 2; i++)
            {
                if (!reduce)
                {
                    if (LitOf(c, shaped[i]) is not var (wv, wp) || wv != v[i])
                    {
                        return null;
                    }
                    argEq[i] = wp;
                }
                if (argEq[i] is { } pl)
                {
                    cur = _d.Trans(cur, ArgCong(c, k, shaped, i, pl));
                    shaped[i] = t.Nat(v[i]);
                }
            }
            _arith ??= new DecimalArith(pr, pr.Database);
            if (f == "Nat.beq" && v0 == v1)
            {
                // The same numeral twice: lean-nat-litbeq-t needs no fact from set.mm.
                Proof hu1 = Hyp(c.Ph, UHyp) ?? throw new Refused($"no {UHyp}");
                Proof same = _d.Syl(_d.Jca(hu1, _d.Lift(c.Ph, _arith.Nn0(v0))), pr.Apply("lean-nat-litbeq-t", S(("U", "U"), ("A", DecimalArith.Numeral(v0)))));
                if (Lhs(same) != Rhs(cur))
                {
                    same = _d.Trans(AlphaTo(c, Rhs(cur), Lhs(same)), same);
                }
                Expr tru = t.Const(t.Of("Bool.true"), []);
                Debug($"NatLitStep {f} {v0} {v1}");
                return (tru, Reconcile(c, _d.Trans(cur, same), tru));
            }
            // The lemma, its numerals A, B and C, and set.mm's fact about them.
            (string label, System.Numerics.BigInteger a, System.Numerics.BigInteger b, System.Numerics.BigInteger cc, Proof fact, Expr next) = f switch
            {
                "Nat.add" => ("lean-nat-litadd", v0, v1, r, _arith.Add(v0, v1), t.Nat(r)),
                "Nat.mul" => ("lean-nat-litmul", v0, v1, r, _arith.Mul(v0, v1), t.Nat(r)),
                "Nat.pow" => ("lean-nat-litpow", v0, v1, r, _arith.Pow(v0, (int)v1), t.Nat(r)),
                "Nat.beq" when v0 < v1 => ("lean-nat-litbeq-lt", v0, v1 - v0 - 1, v1, _arith.AddPlusOne(v0, v1 - v0 - 1), (Expr)t.Const(t.Of("Bool.false"), [])),
                "Nat.beq" => ("lean-nat-litbeq-gt", v1, v0 - v1 - 1, v0, _arith.AddPlusOne(v1, v0 - v1 - 1), (Expr)t.Const(t.Of("Bool.false"), [])),
                _ when v0 <= v1 => ("lean-nat-litble-t", v0, v1 - v0, v1, _arith.Add(v0, v1 - v0), (Expr)t.Const(t.Of("Bool.true"), [])),
                _ => ("lean-nat-litble-f", v1, v0 - v1 - 1, v0, _arith.AddPlusOne(v1, v0 - v1 - 1), (Expr)t.Const(t.Of("Bool.false"), [])),
            };
            string A = DecimalArith.Numeral(a), B = DecimalArith.Numeral(b), C = DecimalArith.Numeral(cc);
            Proof ab = pr.Apply("pm3.2i", S(("ph", $"{A} e. NN0"), ("ps", $"{B} e. NN0")), _arith.Nn0(a), _arith.Nn0(b));
            Proof cf = pr.Apply("pm3.2i", S(("ph", $"{C} e. NN0"), ("ps", $"{fact.Proves}"[3..])), _arith.Nn0(cc), fact);
            Proof hu = Hyp(c.Ph, UHyp) ?? throw new Refused($"no {UHyp}");
            Proof hyps = _d.Jca(_d.Jca(hu, _d.Lift(c.Ph, ab)), _d.Lift(c.Ph, cf));
            Proof step = _d.Syl(hyps, pr.Apply(label, S(("U", "U"), ("A", A), ("B", B), ("C", C))));
            if (Lhs(step) != Rhs(cur))
            {
                step = _d.Trans(AlphaTo(c, Rhs(cur), Lhs(step)), step);
            }
            Debug($"NatLitStep {f} {v0} {v1}");
            return (next, Reconcile(c, _d.Trans(cur, step), next));
        }
        catch (Refused e)
        {
            Debug($"NatLitStep {f}: {e.Message}");
            return null;
        }
    }
}
