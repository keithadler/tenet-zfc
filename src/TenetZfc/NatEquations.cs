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
                if (ToCtor(c, shaped[i]) is not (Expr ctor, Proof pc, bool isSucc, var pred))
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
            Debug("NATTRACE " + string.Join(" < ", (e.StackTrace ?? "").Split('\n').Take(22).Select(l => System.Text.RegularExpressions.Regex.Replace(l.Trim(), @"^at TenetZfc\.Model\.|\(.*\) in .*/|\(.*\)$", " "))));
            return null;
        }
    }

    /// <summary>x in constructor form: ( ph -> ⟦x⟧ = ⟦Nat.zero⟧ ) or ( ph -> ⟦x⟧ = ⟦Nat.succ X⟧ ), or null.</summary>
    private (Expr Ctor, Proof P, bool Succ, Expr? Pred)? ToCtor(PCtx c, Expr x)
    {
        (Expr w, Proof pw) = WhnfFull(c, x);
        if (w is NatLit lit)
        {
            (Expr ctor, Proof pl) = LitToCtor(c, lit.Value);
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
        Level[] Zeros(int n) => Enumerable.Repeat(t.Zero, n).ToArray();
        Expr Two() => t.MkApp(t.Const(t.Of("OfNat.ofNat"), Zeros(1)), [nat, t.Nat(2), t.App(t.Const(t.Of("instOfNatNat"), []), t.Nat(2))]);
        Expr Bin(string h, string inst, string natInst, Expr a, Expr b) => t.MkApp(t.Const(t.Of(h), Zeros(3)),
            [nat, nat, nat, t.MkApp(t.Const(t.Of(inst), Zeros(1)), [nat, t.Const(t.Of(natInst), [])]), a, b]);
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
            Debug($"NATEQ-BEGIN {label}: {lhs}  ==  {rhs}");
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
}
