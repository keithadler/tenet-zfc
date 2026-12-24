using TenetZfc.Metamath;
using Proof = (System.Collections.Generic.List<string> Proof, TenetZfc.Metamath.Expr Proves);

namespace TenetZfc;

/// <summary>
/// Types as members of universes (docs/milestone3.md, "Theorems through the model"): ( ph -> X e. ( U ` K ) ) for the
/// set X an inductive type, a function space or a proposition translates to, by the closure of the Grothendieck
/// universe ( U ` K ) under pairs, singletons, unions, indexed unions and function spaces (gruop, grusn, gruun,
/// gruiun, grumap). A recursive type's stages are members by induction over ω (finds2): the empty stage, and each
/// next stage, the last one with the constructors' tuples over it.
/// </summary>
public sealed partial class Model
{
    private static readonly string[] Ordinals = ["(/)", "1o", "2o", "3o", "4o"];

    private static int OrdinalIndex(string k) => Array.IndexOf(Ordinals, k);

    /// <summary>( ph -> K e. _om ) for a concrete ordinal.</summary>
    private Proof OrdOm(string ph, string k) => _d.Lift(ph, pr.Apply(k switch
    {
        "(/)" => "peano1",
        "1o" => "1onn",
        "2o" => "2onn",
        "3o" => "3onn",
        "4o" => "4onn",
        _ => throw new Refused($"not a concrete level: {k}"),
    }, S()));

    /// <summary>( ph -> ( U ` K ) e. Univ ).</summary>
    private Proof LevelUniv(string ph, string k)
    {
        EnsureTowerLemmas();
        return _d.Syl(_d.Jca(Hyp(ph, UHyp) ?? throw new Refused("no universe hypothesis"), OrdOm(ph, k)), ApplyId("lean-tw-u", S(("U", "U"), ("K", k))));
    }

    /// <summary>
    /// In the lowered tower (docs/milestone4.md), the weak universe the stages of a recursive type without parameters or
    /// infinite fields are built in: ( R1 ` ( ( rank ` (/) ) +o _om ) ), a member of every level (lean-wu-r).
    /// </summary>
    private const string SmallWuni = "( R1 ` ( ( rank ` (/) ) +o _om ) )";

    /// <summary>
    /// The weak universe wunex3 builds around a set X, ( R1 ` ( ( rank ` X ) +o _om ) ): it contains X's members. A
    /// recursive type has its stages built in the one around its parameters and its infinite fields' types
    /// (<see cref="StageCore"/>); <see cref="SmallWuni"/> is the one around (/), for a type with neither.
    /// </summary>
    private static string Around(string x) => $"( R1 ` ( ( rank ` {x} ) +o _om ) )";

    /// <summary>X for G = ( R1 ` ( ( rank ` X ) +o _om ) ), or null.</summary>
    private static string? AroundOf(string g)
    {
        const string pre = "( R1 ` ( ( rank ` ", post = " ) +o _om ) )";
        return g.StartsWith(pre, StringComparison.Ordinal) && g.EndsWith(post, StringComparison.Ordinal) && g.Length > pre.Length + post.Length
            ? g[pre.Length..^post.Length] : null;
    }

    /// <summary>( ph -> ( G e. WUni /\ X C_ G ) ) for G the weak universe around X (wunex3).</summary>
    private Proof AroundBoth(string ph, string x)
    {
        string g = Around(x);
        Proof w = pr.Apply("wunex3", S(("A", x), ("U", g), ("V", "_V")), pr.Apply("eqid", S(("A", g))));
        return _d.Syl(Exists(ph, x), w);
    }

    /// <summary>( ph -> G e. WUni ) for G a level of the lowered tower, or a weak universe around a set (wunex3).</summary>
    private Proof LevelWU(string ph, string g)
    {
        if (g != SmallWuni && AroundOf(g) is string around)
        {
            return pr.Apply("simpld", S(("ph", ph), ("ps", $"{g} e. WUni"), ("ch", $"{around} C_ {g}")), AroundBoth(ph, around));
        }
        if (g == SmallWuni)
        {
            Proof w = pr.Apply("wunex3", S(("A", "(/)"), ("U", g), ("V", "_V")), pr.Apply("eqid", S(("A", g))));
            Proof both = pr.Apply("ax-mp", S(("ph", "(/) e. _V"), ("ps", $"( {g} e. WUni /\\ (/) C_ {g} )")), pr.Apply("0ex", S()), w);
            return _d.Lift(ph, pr.Apply("simpli", S(("ph", $"{g} e. WUni"), ("ps", $"(/) C_ {g}")), both));
        }
        string k = LevelOf(g) ?? throw new Refused($"not a weak universe of the lowered tower: {g}");
        EnsureTowerLemmas();
        return _d.Syl(LevelUniv(ph, k), ApplyId("lean-wu-w", S(("W", g))));
    }

    /// <summary>K for G = ( U ` K ) with K a concrete level, or null.</summary>
    private string? LevelOf(string g)
    {
        SyntaxTree? gn = pr.Parse("class", g.Split(' '));
        return gn is { Rule.Label: "cfv" } && pr.Render(gn.Children[1]) == "U" && OrdinalIndex(pr.Render(gn.Children[0])) >= 0
            ? pr.Render(gn.Children[0]) : null;
    }

    /// <summary>( ph -> Tr ( U ` K ) ) (grutr, or wuntr in the lowered tower).</summary>
    private Proof LevelTr(string ph, string k)
    {
        string g = $"( U ` {k} )";
        return lowered
            ? _d.Syl(LevelWU(ph, g), pr.Apply("wuntr", S(("U", g))))
            : _d.Syl(LevelUniv(ph, k), pr.Apply("grutr", S(("U", g))));
    }

    /// <summary>( ph -> B e. G ) from ( ph -> A e. G ) and ( ph -> B e. A ), G a weak universe (wunelss).</summary>
    private Proof WunEl(string ph, string g, string a, string b, Proof aIn, Proof bInA)
    {
        Proof ss = pr.Apply("wunelss", S(("ph", ph), ("U", g), ("A", a)), LevelWU(ph, g), aIn);
        return pr.Apply("sseldd", S(("ph", ph), ("A", a), ("B", g), ("C", b)), ss, bInA);
    }

    /// <summary>( ph -> ( U ` J ) e. ( U ` K ) ) for J below K.</summary>
    private Proof LevelIn(string ph, string j, string k)
    {
        int ji = OrdinalIndex(j), ki = OrdinalIndex(k);
        if (ji < 0 || ki <= ji)
        {
            throw new Refused($"( U ` {j} ) is not below ( U ` {k} )");
        }
        // ( U ` K' ) e. ( U ` suc K' ) for K' the level just below K, with suc K' written as K.
        string below = Ordinals[ki - 1];
        Proof s = _d.Syl(_d.Jca(Hyp(ph, UHyp)!.Value, OrdOm(ph, below)), ApplyId("lean-tw-s", S(("U", "U"), ("K", below))));
        Proof sucIs = _d.Lift(ph, pr.Apply("eqcomi", S(("A", k), ("B", $"suc {below}")), pr.Apply($"df-{k}", S())));
        Proof fv = pr.Apply("fveq2d", S(("ph", ph), ("A", $"suc {below}"), ("B", k), ("F", "U")), sucIs);
        Proof step = pr.Apply("eleqtrd", S(("ph", ph), ("A", $"( U ` {below} )"), ("B", $"( U ` suc {below} )"), ("C", $"( U ` {k} )")), s, fv);
        if (ki - 1 == ji)
        {
            return step;
        }
        Proof deeper = LevelIn(ph, j, below);
        return GruEl(ph, k, $"( U ` {below} )", $"( U ` {j} )", step, deeper);
    }

    /// <summary>( ph -> B e. G ) from ( ph -> A e. G ) and ( ph -> B e. A ), G = ( U ` K ) (gruel).</summary>
    private Proof GruEl(string ph, string k, string a, string b, Proof aIn, Proof bInA)
    {
        string g = $"( U ` {k} )";
        if (lowered)
        {
            return WunEl(ph, g, a, b, aIn, bInA);
        }
        return _d.Syl(pr.Apply("3jca", S(("ph", ph), ("ps", $"{g} e. Univ"), ("ch", $"{a} e. {g}"), ("th", $"{b} e. {a}")), LevelUniv(ph, k), aIn, bInA),
            pr.Apply("gruel", S(("U", g), ("A", a), ("B", b))));
    }

    /// <summary>( ph -> _om e. ( U ` K ) ).</summary>
    private Proof OmIn(string ph, string k)
    {
        EnsureTowerLemmas();
        Proof om0 = _d.Syl(Hyp(ph, UHyp)!.Value, ApplyId("lean-tw-om", S(("U", "U"))));
        return k == "(/)" ? om0 : GruEl(ph, k, "( U ` (/) )", "_om", LevelIn(ph, "(/)", k), om0);
    }

    /// <summary>( d.Ph -> X e. G ), G = ( U ` K ) or 2o.</summary>
    private Proof UnivMem(PCtx d, string x, string g) => lowered && g != "2o" ? Once(d, x, g, UnivMemCore) : UnivMemCore(d, x, g);

    private Proof UnivMemCore(PCtx d, string x, string g)
    {
        using var prof = Prof.Time("UnivMem");
        if (g == "2o")
        {
            return PropIn2o(d, x);
        }
        if (lowered && AroundOf(g) is not null)
        {
            return SmallMem(d, x, g);
        }
        SyntaxTree gn = pr.Parse("class", g.Split(' '))!;
        if (g == "U. ran U")
        {
            // The whole tower (a motive into Sort u at a universe-polymorphic constant, its value a type: List α as a
            // member of Sort u): in the first level that has it, and every level is inside the union.
            foreach (string lvl in Ordinals)
            {
                string gl = $"( U ` {lvl} )";
                Proof inLevel;
                try
                {
                    inLevel = UnivMem(d, x, gl);
                }
                catch (Refused)
                {
                    continue;
                }
                return pr.Apply("sseldd", S(("ph", d.Ph), ("A", gl), ("B", g), ("C", x)), SubOmega(d.Ph, gl), inLevel);
            }
        }
        if (gn.Rule.Label != "cfv" || pr.Render(gn.Children[1]) != "U" || OrdinalIndex(pr.Render(gn.Children[0])) < 0)
        {
            throw new Refused($"not a level of the tower: {g} (for {x}; context {d.Ph})");
        }
        string k = pr.Render(gn.Children[0]);
        if (TryHyp(d, $"{x} e. {g}") is Proof direct)
        {
            return direct;
        }
        SyntaxTree n = pr.Parse("class", x.Split(' ')) ?? throw new Refused($"does not parse: {x}");
        string C(int i) => pr.Render(n.Children[i]);
        if (lowered && LoweredMem(d, x, g, n) is Proof lp)
        {
            return lp;
        }
        Proof Univ() => LevelUniv(d.Ph, k);
        Proof Three(string label, Dictionary<string, string> sub, string a, string b) =>
            _d.Syl(pr.Apply("3jca", S(("ph", d.Ph), ("ps", $"{g} e. Univ"), ("ch", $"{a} e. {g}"), ("th", $"{b} e. {g}")), Univ(), UnivMem(d, a, g), UnivMem(d, b, g)),
                pr.Apply(label, sub));
        switch (n.Rule.Label)
        {
            case "com":
                return OmIn(d.Ph, k);
            case "c0":
                return GruEl(d.Ph, k, "_om", "(/)", OmIn(d.Ph, k), _d.Lift(d.Ph, pr.Apply("peano1", S())));
            case "c1o":
                return GruEl(d.Ph, k, "_om", "1o", OmIn(d.Ph, k), _d.Lift(d.Ph, pr.Apply("1onn", S())));
            case "c2o":
                return GruEl(d.Ph, k, "_om", "2o", OmIn(d.Ph, k), _d.Lift(d.Ph, pr.Apply("2onn", S())));
            case "csn":
                return _d.Syl(_d.Jca(Univ(), UnivMem(d, C(0), g)), pr.Apply("grusn", S(("U", g), ("A", C(0)))));
            case "cop":
                return Three("gruop", S(("U", g), ("A", C(0)), ("B", C(1))), C(0), C(1));
            case "cun":
                return Three("gruun", S(("U", g), ("A", C(0)), ("B", C(1))), C(0), C(1));
            case "co" when C(2) == "^m":
                return Three("grumap", S(("U", g), ("A", C(0)), ("B", C(1))), C(0), C(1));
            case "cif":
                return pr.Apply("ifcld", S(("ph", d.Ph), ("ps", C(0)), ("A", C(1)), ("B", C(2)), ("C", g)), UnivMem(d, C(1), g), UnivMem(d, C(2), g));
            case "cfv" when C(1) == "U" && OrdinalIndex(C(0)) >= 0:
                return LevelIn(d.Ph, C(0), k);
            case "cfv" when pr.Parse("class", C(1).Split(' ')) is { Rule.Label: "crdg" } rdg:
                return StageIn(d, x, rdg, C(0), g);
            case "ciun" or "cixp" when !lowered:
                {
                    string v = C(0), dom = C(1), body = C(2);
                    if (d.Ph.Split(' ').Contains(v))
                    {
                        // The hypotheses bind the same letter: rename it apart (cbviunv, cbvixpv).
                        string v2 = FreshFor(d.Ph, x, g);
                        string x2 = $"{(n.Rule.Label == "ciun" ? "U_" : "X_")} {v2} e. {dom} {SubstFree(body, v, v2)}";
                        return pr.Apply("eqeltrd", S(("ph", d.Ph), ("A", x), ("B", x2), ("C", g)), AlphaIn(d.Ph, x, x2), UnivMem(d, x2, g));
                    }
                    Proof domIn = UnivMem(d, dom, g);
                    PCtx e = EnterText(d, v, dom);
                    Proof bodyIn = UnivMem(e, body, g);
                    Proof all = pr.Apply("ralrimiva", S(("ph", d.Ph), ("ps", $"{body} e. {g}"), ("x", v), ("A", dom)), bodyIn);
                    return _d.Syl(pr.Apply("3jca", S(("ph", d.Ph), ("ps", $"{g} e. Univ"), ("ch", $"{dom} e. {g}"), ("th", $"A. {v} e. {dom} {body} e. {g}")), Univ(), domIn, all),
                        pr.Apply(n.Rule.Label == "ciun" ? "gruiun" : "gruixp", S(("U", g), ("x", v), ("A", dom), ("B", body))));
                }
        }
        // A constant (a type former) applied: its typing lemma, then each argument.
        if (ConstApp(x) is (Name head, List<string> cargs))
        {
            string label, cty;
            try
            {
                (label, cty) = ConstTyLemma(head);
            }
            catch (Unbounded) when (cargs.Count > 0)
            {
                // No lemma for every family (Families.cs): the type at these arguments, unfolded.
                if (ClosedMem(d, head, x, g) is Proof once)
                {
                    return once;
                }
                Proof value = UnboundedValue(d, head, cargs);
                return pr.Apply("eqeltrd", S(("ph", d.Ph), ("A", x), ("B", Rhs(value)), ("C", g)), value, UnivMem(d, Rhs(value), g));
            }
            Proof cur = CiteTy(d.Ph, label);
            (string f, List<string> rest) = HeadText(head, cargs);
            string ty = cty;
            foreach (string a in rest)
            {
                SyntaxTree tn = pr.Parse("class", ty.Split(' '))!;
                string dom = pr.Render(tn.Children[1]);
                Proof aIn = TryHyp(d, $"{a} e. {dom}") ?? HypAlpha(d, a, dom) ?? TextMem(d, a, dom);
                (cur, ty) = ApplyText(d.Ph, cur, f, ty, a, aIn);
                f = $"( {f} ` {a} )";
            }
            if (ty != g && ty != "2o" && !ty.StartsWith("( U ` ") && BetaHead(d, ty) is (Proof tyEq, string tyTo))
            {
                // The constant's type at these arguments is a motive applied, ( ( w e. D |-> ( U ` (/) ) ) ` s ): reduce it
                // to the level it stands for.
                cur = pr.Apply("eleqtrd", S(("ph", d.Ph), ("A", x), ("B", ty), ("C", tyTo)), cur, tyEq);
                ty = tyTo;
            }
            if (ty == g)
            {
                return cur;
            }
            Proof tyIn = ty == "2o" ? UnivMem(d, "2o", g) : LevelIn(d.Ph, pr.Render(pr.Parse("class", ty.Split(' '))!.Children[0]), k);
            return GruEl(d.Ph, k, ty, x, tyIn, cur);
        }
        // A value of a function variable, typed by its own hypothesis (a motive z e. X_ y e. D ( G ^m P ), applied):
        // down the application chain by ApplyText, and the last application into G at any argument, since a function's
        // value is in its range or (/) (fvrn0), both in G.
        if (n.Rule.Label == "cfv" && FnType(d, C(1)) is (Proof pf, string tyf)
            && pr.Parse("class", tyf.Split(' ')) is { Rule.Label: "co" } tyn && pr.Render(tyn.Children[2]) == "^m" && pr.Render(tyn.Children[0]) == g)
        {
            string fn = C(1), arg = C(0), fdom = pr.Render(tyn.Children[1]);
            Proof isF = _d.Syl(pf, pr.Apply("elmapi", S(("A", fn), ("B", g), ("C", fdom))));
            if ((TryHyp(d, $"{arg} e. {fdom}") ?? HypAlpha(d, arg, fdom)) is Proof ai)
            {
                return pr.Apply("ffvelcdmd", S(("ph", d.Ph), ("F", fn), ("A", fdom), ("B", g), ("C", arg)), isF, ai);
            }
            Proof ranIn = _d.Syl(isF, pr.Apply("frn", S(("F", fn), ("A", fdom), ("B", g))));
            Proof zeroIn = UnivMem(d, "(/)", g);
            Proof both = pr.Apply("unssd", S(("ph", d.Ph), ("A", $"ran {fn}"), ("B", "{ (/) }"), ("C", g)), ranIn,
                pr.Apply("snssd", S(("ph", d.Ph), ("A", "(/)"), ("B", g)), zeroIn));
            Proof inUn = _d.Lift(d.Ph, pr.Apply("fvrn0", S(("F", fn), ("X", arg))));
            return pr.Apply("sseldd", S(("ph", d.Ph), ("A", $"( ran {fn} u. {{ (/) }} )"), ("B", g), ("C", x)), both, inUn);
        }
        // A value of a function into G: F e. ( G ^m D ) and a e. D (elmapi, ffvelcdmd).
        if (n.Rule.Label == "cfv")
        {
            string fn = C(1), arg = C(0);
            foreach ((Proof p, string h) in Facts(d))
            {
                if (!h.StartsWith($"{fn} e. ( {g} ^m ", StringComparison.Ordinal))
                {
                    continue;
                }
                string map = h[(fn.Length + 4)..];
                string fdom = pr.Render(pr.Parse("class", map.Split(' '))!.Children[1]);
                Proof? aIn = TryHyp(d, $"{arg} e. {fdom}") ?? HypAlpha(d, arg, fdom) ?? HypDelta(d, arg, fdom);
                if (aIn is not Proof ai)
                {
                    continue;
                }
                Proof isF = _d.Syl(p, pr.Apply("elmapi", S(("A", fn), ("B", g), ("C", fdom))));
                return pr.Apply("ffvelcdmd", S(("ph", d.Ph), ("F", fn), ("A", fdom), ("B", g), ("C", arg)), isF, ai);
            }
        }
        // A value of a function variable whose type isn't maps into G (tasks2.md, item 3): a dependent product
        // X_ w e. D B (a family's member, y : (a : α) → β a), or maps into a lower level. At an argument in D its value
        // is in B at the argument (ApplyText: fvixp or ffvelcdm), which is in G, so the value is too (G is transitive).
        if (n.Rule.Label == "cfv" && FnType(d, C(1)) is (Proof pfd, string tyd))
        {
            string fn = C(1), arg = C(0);
            string fdom = pr.Render(pr.Parse("class", tyd.Split(' '))!.Children[1]);
            Proof? ai = TryHyp(d, $"{arg} e. {fdom}") ?? HypAlpha(d, arg, fdom) ?? HypDelta(d, arg, fdom);
            if (ai is null)
            {
                try
                {
                    ai = TextMem(d, arg, fdom);
                }
                catch (Refused)
                {
                }
            }
            if (ai is Proof aiv)
            {
                try
                {
                    (Proof cur, string ty) = ApplyText(d.Ph, pfd, fn, tyd, arg, aiv);
                    return ty == g ? cur : GruEl(d.Ph, k, ty, x, UnivMem(d, ty, g), cur);
                }
                catch (Refused ex) when (System.Environment.GetEnvironmentVariable("TENET_DEBUG") is not null)
                {
                    Console.Error.WriteLine($"[debug] UnivMem, a function variable's value: {ex.Message}");
                }
                catch (Refused)
                {
                }
            }
        }
        // A member of something that is itself in G (G is transitive).
        foreach ((Proof p, string h) in Facts(d))
        {
            if (h.StartsWith(x + " e. ", StringComparison.Ordinal))
            {
                string outer = h[(x.Length + 4)..];
                if (outer == g)
                {
                    return p;
                }
                try
                {
                    return GruEl(d.Ph, k, outer, x, UnivMem(d, outer, g), p);
                }
                catch (Refused)
                {
                }
            }
        }
        // A map applied to its arguments, ( ( ( r e. D |-> ( q e. P |-> T ) ) ` a ) ` b ): the kernel reduces it without
        // saying so (a matcher's motive at its discriminants), and what it reduces to is a type the cases above know.
        if (BetaHead(d, x) is (Proof beta, string reduced))
        {
            return pr.Apply("eqeltrd", S(("ph", d.Ph), ("A", x), ("B", reduced), ("C", g)), beta, UnivMem(d, reduced, g));
        }
        // A field of a local of a structure's type (a well-founded definition's packed arguments), a type itself.
        if (ProjOfVar(d, x) is (Proof fp, string fty) && fty == g)
        {
            return fp;
        }
        if (System.Environment.GetEnvironmentVariable("TENET_DEBUG") is not null)
        {
            Console.Error.WriteLine($"[debug] UnivMem: {x} in {g}; context {d.Ph}");
        }
        throw new Refused($"no proof yet that {x} is in the universe {g}");
    }

    /// <summary>( d.Ph -> ( ( lean.c ` U ) ` a1 ) … e. dom ), by c's typing lemma and each argument's membership.</summary>
    private Proof ConstAppMem(PCtx d, Name head, List<string> cargs, string dom)
    {
        string label, cty;
        try
        {
            (label, cty) = ConstTyLemma(head);
        }
        catch (Unbounded) when (cargs.Count > 0)
        {
            Proof value = UnboundedValue(d, head, cargs);
            string to = Rhs(value);
            return pr.Apply("eqeltrd", S(("ph", d.Ph), ("A", Lhs(value)), ("B", to), ("C", dom)), value, dom == "2o" ? PropIn2o(d, to) : TextMem(d, to, dom));
        }
        Proof cur = CiteTy(d.Ph, label);
        (string f, List<string> rest) = HeadText(head, cargs);
        string ty = cty;
        foreach (string a in rest)
        {
            SyntaxTree tn = pr.Parse("class", ty.Split(' '))!;
            for (int unfolds = 0; unfolds < 4 && tn.Rule.Label is not ("co" or "cixp"); unfolds++)
            {
                // A type that is a definition applied, DecidableEq Nat for instDecidableEqNat a b: unfolded to the
                // function type it abbreviates.
                if (ConstApp(ty) is not (Name th, List<string> targs) || env.Find(th) is not { Kind: ConstKind.Definition })
                {
                    break;
                }
                Define(th);
                string tyNow = ty;
                (Proof eqTy, _, _) = Unfold(d.Ph, Token(th)!, targs,
                    (i, dd) => TryHyp(d, $"{targs[i]} e. {dd}") ?? HypAlpha(d, targs[i], dd) ?? TextMem(d, targs[i], dd));
                cur = pr.Apply("eleqtrd", S(("ph", d.Ph), ("A", f), ("B", tyNow), ("C", Rhs(eqTy))), cur, eqTy);
                ty = Rhs(eqTy);
                tn = pr.Parse("class", ty.Split(' '))!;
            }
            if (tn.Rule.Label is not ("co" or "cixp"))
            {
                throw new Refused($"applying {head}, whose type {ty} isn't a function type");
            }
            string adom = pr.Render(tn.Children[1]);
            Proof aIn = TryHyp(d, $"{a} e. {adom}") ?? HypAlpha(d, a, adom) ?? TextMem(d, a, adom);
            (cur, ty) = ApplyText(d.Ph, cur, f, ty, a, aIn);
            f = $"( {f} ` {a} )";
        }
        return Retype(d, f, cur, ty, dom);
    }

    /// <summary>
    /// ( d.Ph -> a e. dom ) from ( d.Ph -> a e. ty ): the two equal as texts, up to bound names, or once a map applied
    /// to an argument at the head of ty is reduced (a recursor's value at a constant motive: ( ( v e. D |-> Nat ) ` q )
    /// is Nat).
    /// </summary>
    private Proof Retype(PCtx d, string a, Proof inTy, string ty, string dom, int depth = 0)
    {
        if (ty == dom)
        {
            return inTy;
        }
        try
        {
            return pr.Apply("eleqtrd", S(("ph", d.Ph), ("A", a), ("B", ty), ("C", dom)), inTy, AlphaIn(d.Ph, ty, dom));
        }
        catch (Refused) when (BetaHead(d, ty) is (Proof eq, string to))
        {
            return Retype(d, a, pr.Apply("eleqtrd", S(("ph", d.Ph), ("A", a), ("B", ty), ("C", to)), inTy, eq), to, dom, depth);
        }
        catch (Refused) when (depth < 4 && DeltaType(d.Ph, dom) is Proof eqDom)
        {
            // The type asked for is a definition, Lean.Omega.Coeffs for a List Int: a in what it unfolds to.
            string to = Rhs(eqDom);
            return pr.Apply("eleqtrrd", S(("ph", d.Ph), ("A", a), ("B", to), ("C", dom)), Retype(d, a, inTy, ty, to, depth + 1), eqDom);
        }
        catch (Refused) when (depth < 4 && DeltaType(d.Ph, ty) is Proof eqTy)
        {
            // a's type is a definition: unfolded, it is dom.
            string to = Rhs(eqTy);
            return Retype(d, a, pr.Apply("eleqtrd", S(("ph", d.Ph), ("A", a), ("B", ty), ("C", to)), inTy, eqTy), to, dom, depth + 1);
        }
        catch (Refused) when (TypeEq(d, ty, dom) is Proof same)
        {
            return pr.Apply("eleqtrd", S(("ph", d.Ph), ("A", a), ("B", ty), ("C", dom)), inTy, same);
        }
    }

    /// <summary>
    /// The lowered tower's closure steps (docs/milestone4.md), or null to fall through to the shared cases (levels,
    /// constants, members of members). A weak universe is closed under pairs, singletons, unions, products and function
    /// spaces (wunop, wunsn, wunun, wunxp, wunmap), but not under indexed unions in general: those are bounded instead
    /// (<see cref="BoundedIun"/>).
    /// </summary>
    private Proof? LoweredMem(PCtx d, string x, string g, SyntaxTree n)
    {
        string C(int i) => pr.Render(n.Children[i]);
        Proof Wu() => LevelWU(d.Ph, g);
        Proof Two(string label, string a, string b) =>
            pr.Apply(label, S(("ph", d.Ph), ("U", g), ("A", a), ("B", b)), Wu(), UnivMem(d, a, g), UnivMem(d, b, g));
        switch (n.Rule.Label)
        {
            case "c0":
                return pr.Apply("wun0", S(("ph", d.Ph), ("U", g)), Wu());
            case "c1o" or "c2o":
                {
                    string o = pr.Render(n);
                    Proof om = pr.Apply("wunom", S(("ph", d.Ph), ("U", g)), Wu());
                    return pr.Apply("sseldd", S(("ph", d.Ph), ("A", "_om"), ("B", g), ("C", o)), om, _d.Lift(d.Ph, pr.Apply(o == "1o" ? "1onn" : "2onn", S())));
                }
            case "csn":
                return pr.Apply("wunsn", S(("ph", d.Ph), ("U", g), ("A", C(0))), Wu(), UnivMem(d, C(0), g));
            case "cpw":
                return pr.Apply("wunpw", S(("ph", d.Ph), ("U", g), ("A", C(0))), Wu(), UnivMem(d, C(0), g));
            case "cop":
                return Two("wunop", C(0), C(1));
            case "cun":
                return Two("wunun", C(0), C(1));
            case "cxp":
                return Two("wunxp", C(0), C(1));
            case "co" when C(2) == "^m":
                return Two("wunmap", C(0), C(1));
            case "ciun":
                return BoundedIun(d, x, g, C(0), C(1), C(2));
            case "cixp":
                return BoundedIxp(d, x, g, C(0), C(1), C(2));
            case "cfv" when pr.Parse("class", C(1).Split(' ')) is { Rule.Label: "cmpt" } mpt:
                return BoundedMapValue(d, x, g, mpt, C(0));
        }
        return null;
    }

    /// <summary>
    /// ( d.Ph -> ( ( q e. dom |-> body ) ` a ) e. G ) in a weak universe, without β: every value of the map is in a set S
    /// that bounds its body (FamilyBound), so this one is too, even at an a outside dom (fvmptss), and S is in G. The
    /// β step would need a in dom, which for a proof of a proposition the lowered tower can't always show (mathlib's
    /// headline cone: Nat.modCore.go.eq_1, ( ( q e. ( v &lt; x ) |-> ( Nat ^m … ) ) ` (/) )). Null when there is no bound.
    /// </summary>
    private Proof? BoundedMapValue(PCtx d, string x, string g, SyntaxTree mpt, string arg)
    {
        string fn = pr.Render(mpt), q = pr.Render(mpt.Children[0]), dom = pr.Render(mpt.Children[1]), body = pr.Render(mpt.Children[2]);
        if (d.Ph.Split(' ').Contains(q))
        {
            // The hypotheses use the map's letter: rename it apart (cbvmptv, through AlphaIn) and bound the renamed value.
            string q2 = FreshFor(d.Ph, x, g);
            string fn2 = $"( {q2} e. {dom} |-> {SubstFree(body, q, q2)} )", x2 = $"( {fn2} ` {arg} )";
            if (BoundedMapValue(d, x2, g, pr.Parse("class", fn2.Split(' '))!, arg) is not Proof renamed)
            {
                return null;
            }
            return pr.Apply("eqeltrd", S(("ph", d.Ph), ("A", x), ("B", x2), ("C", g)), AlphaIn(d.Ph, x, x2), renamed);
        }
        try
        {
            PCtx e = EnterText(d, q, dom);
            (string s, Proof sub) = FamilyBound(e, body, q);
            if (s.Split(' ').Contains(q))
            {
                return null;
            }
            Proof all = pr.Apply("ralrimiva", S(("ph", d.Ph), ("ps", $"{body} C_ {s}"), ("x", q), ("A", dom)), sub);
            Proof valSub = _d.Syl(all, pr.Apply("fvmptss", S(("x", q), ("A", dom), ("B", body), ("C", s), ("F", fn), ("D", arg)),
                pr.Apply("eqid", S(("A", fn)))));
            return pr.Apply("wunss", S(("ph", d.Ph), ("U", g), ("A", s), ("B", x)), LevelWU(d.Ph, g), UnivMem(d, s, g), valSub);
        }
        catch (Refused ex)
        {
            Debug($"BoundedMapValue: {x}: {ex.Message}");
            return null;
        }
    }

    /// <summary>
    /// ( d.Ph -> X_ v e. dom body e. G ) in a weak universe G, which isn't closed under dependent products: the product is
    /// a subset of ( S ^m dom ) (ixpssmapg, mapss) for a set S, free of v, that holds every body (FamilyBound), and that
    /// set of maps is in G (wunmap), so the product is (wunss). The shape well-founded recursion leaves in mathlib's
    /// headline cone: Nat.modCore.go's X_ t e. Nat ( Nat ^m ( t < v ) ), a function on the proofs of a proposition.
    /// </summary>
    private Proof BoundedIxp(PCtx d, string x, string g, string v, string dom, string body)
    {
        if (d.Ph.Split(' ').Contains(v))
        {
            // As in BoundedIun: rename the product's variable apart first.
            string v2 = FreshFor(d.Ph, x, g);
            string body2 = SubstFree(body, v, v2), x2 = $"X_ {v2} e. {dom} {body2}";
            return pr.Apply("eqeltrd", S(("ph", d.Ph), ("A", x), ("B", x2), ("C", g)), AlphaIn(d.Ph, x, x2), BoundedIxp(d, x2, g, v2, dom, body2));
        }
        PCtx e = EnterText(d, v, dom);
        (string s, Proof sub) = FamilyBound(e, body, v);   // ( e.Ph -> body C_ s )
        if (s.Split(' ').Contains(v))
        {
            throw NoBound($"no bound for the product {x} free of {v}");
        }
        Proof sIn = UnivMem(d, s, g);
        Proof bodySet = pr.Apply("ssexd", S(("ph", e.Ph), ("A", body), ("B", s), ("C", g)), UnivMem(e, s, g), sub);
        Proof allSet = pr.Apply("ralrimiva", S(("ph", d.Ph), ("ps", $"{body} e. _V"), ("x", v), ("A", dom)), bodySet);
        string iun = $"U_ {v} e. {dom} {body}";
        Proof toMap = _d.Syl(allSet, pr.Apply("ixpssmapg", S(("x", v), ("A", dom), ("B", body), ("V", "_V"))));
        Proof iunSub = pr.Apply("iunssd", S(("ph", d.Ph), ("x", v), ("A", dom), ("B", body), ("C", s)), sub);
        Proof mapSub = _d.Syl(_d.Jca(sIn, iunSub), pr.Apply("mapss", S(("B", s), ("V", g), ("A", iun), ("C", dom))));
        string map = $"( {s} ^m {dom} )";
        Proof xSub = pr.Apply("sstrd", S(("ph", d.Ph), ("A", x), ("B", $"( {iun} ^m {dom} )"), ("C", map)), toMap, mapSub);
        Proof mapIn = pr.Apply("wunmap", S(("ph", d.Ph), ("U", g), ("A", s), ("B", dom)), LevelWU(d.Ph, g), sIn, UnivMem(d, dom, g));
        return pr.Apply("wunss", S(("ph", d.Ph), ("U", g), ("A", map), ("B", x)), LevelWU(d.Ph, g), mapIn, xSub);
    }

    /// <summary>
    /// A set S free of v with ( e.Ph -> body C_ S ): body itself when it doesn't mention v; for maps ( C ^m P ) from a
    /// proposition P of the model (a member of 2o, so a subset of it, onelss) into a C free of v, ~P ( 2o X. C )
    /// (mapsspw, xpss1, sspwd).
    /// </summary>
    private (string, Proof) FamilyBound(PCtx e, string body, string v)
    {
        if (!body.Split(' ').Contains(v))
        {
            return (body, pr.Apply("ssidd", S(("ph", e.Ph), ("A", body))));
        }
        SyntaxTree n = pr.Parse("class", body.Split(' '))!;
        if (n.Rule.Label == "co" && pr.Render(n.Children[2]) == "^m" && !pr.Render(n.Children[0]).Split(' ').Contains(v)
            && TryProp(e, pr.Render(n.Children[1])) is Proof pIn)
        {
            string c = pr.Render(n.Children[0]), p = pr.Render(n.Children[1]);
            Proof onel = pr.Apply("ax-mp", S(("ph", "2o e. On"), ("ps", $"( {p} e. 2o -> {p} C_ 2o )")), pr.Apply("2on", S()),
                pr.Apply("onelss", S(("A", "2o"), ("B", p))));
            Proof pSs = _d.Syl(pIn, onel);
            Proof xpSs = _d.Syl(pSs, pr.Apply("xpss1", S(("A", p), ("B", "2o"), ("C", c))));
            Proof pwSs = pr.Apply("sspwd", S(("ph", e.Ph), ("A", $"( {p} X. {c} )"), ("B", $"( 2o X. {c} )")), xpSs);
            Proof toPw = _d.Lift(e.Ph, pr.Apply("mapsspw", S(("A", c), ("B", p))));
            string bound = $"~P ( 2o X. {c} )";
            return (bound, pr.Apply("sstrd", S(("ph", e.Ph), ("A", body), ("B", $"~P ( {p} X. {c} )"), ("C", bound)), toPw, pwSs));
        }
        return SetBound(e, body, new HashSet<string> { v });   // Families.cs
    }

    private Proof? TryProp(PCtx e, string p)
    {
        try
        {
            return PropIn2o(e, p);
        }
        catch (Refused)
        {
            return null;
        }
    }

    /// <summary>
    /// ( d.Ph -> X e. G ), G the weak universe around a set (<see cref="Around"/>): the closure steps alone (no levels,
    /// constants or omega inside it), the members of that set (<see cref="StageCore"/>), and members of members.
    /// </summary>
    private Proof SmallMem(PCtx d, string x, string g)
    {
        if (TryHyp(d, $"{x} e. {g}") is Proof direct)
        {
            return direct;
        }
        if (AroundOf(g) is string core && CoreMem(d.Ph, x, core) is Proof inCore)
        {
            // x e. core C_ G (wunex3).
            Proof sub = pr.Apply("simprd", S(("ph", d.Ph), ("ps", $"{g} e. WUni"), ("ch", $"{core} C_ {g}")), AroundBoth(d.Ph, core));
            return pr.Apply("sseldd", S(("ph", d.Ph), ("A", core), ("B", g), ("C", x)), sub, inCore);
        }
        SyntaxTree n = pr.Parse("class", x.Split(' ')) ?? throw new Refused($"does not parse: {x}");
        if (n.Rule.Label == "cfv" && pr.Parse("class", pr.Render(n.Children[1]).Split(' ')) is { Rule.Label: "crdg" } rdg)
        {
            return StageIn(d, x, rdg, pr.Render(n.Children[0]), g);
        }
        if (n.Rule.Label == "cif")
        {
            return pr.Apply("ifcld", S(("ph", d.Ph), ("ps", pr.Render(n.Children[0])), ("A", pr.Render(n.Children[1])), ("B", pr.Render(n.Children[2])), ("C", g)),
                SmallMem(d, pr.Render(n.Children[1]), g), SmallMem(d, pr.Render(n.Children[2]), g));
        }
        if (LoweredMem(d, x, g, n) is Proof lp)
        {
            return lp;
        }
        // A member of something that is itself in G (a weak universe is transitive: wunelss).
        foreach ((Proof p, string h) in Facts(d))
        {
            if (h.StartsWith(x + " e. ", StringComparison.Ordinal) && h[(x.Length + 4)..] is string outer && outer != g)
            {
                try
                {
                    return WunEl(d.Ph, g, outer, x, SmallMem(d, outer, g), p);
                }
                catch (Refused)
                {
                }
            }
        }
        throw new Refused($"no proof yet that {x} is in the weak universe {g}");
    }

    /// <summary>
    /// The set the stages of a recursive type are built around, for <paramref name="d"/> the context with
    /// <paramref name="v"/> e. _om and <paramref name="stage"/> = ( rec ( F , (/) ) ` v ): the union of the singletons of
    /// - its parameters, the variables of the context that F mentions, other than the tower;
    /// - its fields' types that the weak universe around the parameters isn't shown to contain: an infinite type, as Int in
    ///   Lean.Grind.CommRing.Poly, isn't in the one around (/), whose members are all finite.
    /// It is (/) when there are none.
    /// </summary>
    private string StageCore(PCtx d, string f, string v, string stage)
    {
        var ctxVars = d.Ph.Split(' ').Where(tok => tok != v && pr.Database.FloatOf(tok) is not null).ToHashSet();
        var tower = Facts(d).Select(fh => fh.Item2).Where(h => h.EndsWith($" e. {Tower}", StringComparison.Ordinal))
            .Select(h => h[..^($" e. {Tower}".Length)]).ToHashSet();
        var parts = f.Split(' ').Where(tok => ctxVars.Contains(tok) && !tower.Contains(tok)).Distinct().ToList();
        string Core() => parts.Count == 0 ? "(/)" : parts.Skip(1).Aggregate($"{{ {parts[0]} }}", (acc, q) => $"( {acc} u. {{ {q} }} )");
        string around = Around(Core());
        var types = new List<string>();
        FieldTypes(pr.Parse("class", Rhs(ApplyStep(d.Ph, f, stage)).Split(' '))!, stage, new HashSet<string> { v }, types);
        foreach (string ty in types)
        {
            try
            {
                UnivMem(d, ty, around);
            }
            catch (Refused e) when (!e.Message.Contains("needs itself", StringComparison.Ordinal))
            {
                parts.Add(ty);
            }
        }
        return Core();
    }

    /// <summary>
    /// The sets the unions of an unfolded step range over (the types of the constructors' fields), without the ones that
    /// mention the stage (the recursive fields) or a variable in <paramref name="bound"/> (a type that depends on a field).
    /// </summary>
    private void FieldTypes(SyntaxTree n, string stage, HashSet<string> bound, List<string> found)
    {
        var inside = bound;
        if (n.Rule.Label == "ciun")
        {
            string dom = pr.Render(n.Children[1]);
            if (!found.Contains(dom) && !$" {dom} ".Contains($" {stage} ", StringComparison.Ordinal) && !Mentions(dom, bound))
            {
                found.Add(dom);
            }
            inside = new HashSet<string>(bound) { pr.Render(n.Children[0]) };
        }
        else if (pr.Render(n) == stage)
        {
            return;
        }
        foreach (SyntaxTree c in n.Children)
        {
            FieldTypes(c, stage, inside, found);
        }
    }

    /// <summary>( ph -> x e. core ) for a core made by <see cref="StageCore"/>, x one of its members; null if it isn't.</summary>
    private Proof? CoreMem(string ph, string x, string core)
    {
        if (core == $"{{ {x} }}")
        {
            return _d.Syl(Exists(ph, x), pr.Apply("snidg", S(("A", x), ("V", "_V"))));
        }
        if (pr.Parse("class", core.Split(' ')) is not { Rule.Label: "cun" } n)
        {
            return null;
        }
        string a = pr.Render(n.Children[0]), b = pr.Render(n.Children[1]);
        if (CoreMem(ph, x, b) is Proof right)
        {
            return _d.Syl(right, pr.Apply("elun2", S(("A", x), ("B", b), ("C", a))));
        }
        return CoreMem(ph, x, a) is Proof left ? _d.Syl(left, pr.Apply("elun1", S(("A", x), ("B", a), ("C", b)))) : null;
    }

    /// <summary>
    /// ( d.Ph -> U_ v e. dom body e. G ) in a weak universe G, which isn't closed under indexed unions. Two shapes, the
    /// ones the model's types are built from:
    /// - a union of singletons of tuples, nested: U_ z e. A U_ w e. B { <. c , <. z , w >. >. }. It is a subset of the
    ///   product of the components' sets, ( { c } X. ( A X. B ) ), a member of G (wunxp, wunsn), so a member (wunss);
    /// - the union of a recursive type's stages, U_ k e. _om ( rec ( F , (/) ) ` k ). Each stage is in the weak
    ///   universe around the type's parameters and its infinite fields' types (<see cref="StageCore"/>, by induction over
    ///   omega), so the union is a subset of it, and it is a member of each level that has them (lean-wu-r): the
    ///   reflection step.
    /// </summary>
    private Proof BoundedIun(PCtx d, string x, string g, string v, string dom, string body)
    {
        if (d.Ph.Split(' ').Contains(v))
        {
            // A hypothesis binds or mentions the same letter (mathlib's cone, docs/mathlib.md): rename the union's
            // variable apart (cbviunv, through AlphaIn) and bound the renamed union.
            string v2 = FreshFor(d.Ph, x, g);
            string body2 = SubstFree(body, v, v2), x2 = $"U_ {v2} e. {dom} {body2}";
            Proof renamed = BoundedIun(d, x2, g, v2, dom, body2);
            return pr.Apply("eqeltrd", S(("ph", d.Ph), ("A", x), ("B", x2), ("C", g)), AlphaIn(d.Ph, x, x2), renamed);
        }
        PCtx e = EnterText(d, v, dom);
        string bound;
        Proof sub;   // ( e.Ph -> body C_ bound )
        Proof boundIn;   // ( d.Ph -> bound e. G )
        SyntaxTree bn = pr.Parse("class", body.Split(' '))!;
        if (dom == "_om" && bn.Rule.Label == "cfv" && pr.Parse("class", pr.Render(bn.Children[1]).Split(' ')) is { Rule.Label: "crdg" } rdg
            && pr.Render(bn.Children[0]) == v)
        {
            // The reflection step: the stages are in the weak universe around the parameters and the fields' types that
            // need it, which is in G.
            string core = StageCore(e, pr.Render(rdg.Children[0]), v, body);
            bound = Around(core);
            Proof stage = StageIn(e, body, rdg, v, bound);
            sub = pr.Apply("wunelss", S(("ph", e.Ph), ("U", bound), ("A", body)), LevelWU(e.Ph, bound), stage);
            string k = LevelOf(g) ?? throw new Refused($"a recursive type's stages inside {g}");
            Proof coreIn = core == "(/)" ? pr.Apply("wun0", S(("ph", d.Ph), ("U", g)), LevelWU(d.Ph, g)) : UnivMem(d, core, g);
            boundIn = _d.Syl(_d.Jca(LevelUniv(d.Ph, k), coreIn), ApplyId("lean-wu-r", S(("W", g), ("X", core))));
        }
        else
        {
            (bound, sub) = SubsetBound(e, body);
            if (bound.Split(' ').Contains(v))
            {
                // A component ranging over a proposition that depends on v (a subtype's proof field, as in Fin n's
                // <. (/) , <. y , <. z , (/) >. >. >. with z e. ( y < n )): bounded by 1o instead.
                (bound, sub) = SubsetBound(e, body, props: true, new HashSet<string> { v });
            }
            if (bound.Split(' ').Contains(v))
            {
                throw NoBound($"no bound for the union {x} free of {v}");
            }
            boundIn = UnivMem(d, bound, g);
        }
        Proof iunSub = pr.Apply("iunssd", S(("ph", d.Ph), ("x", v), ("A", dom), ("B", body), ("C", bound)), sub);
        return pr.Apply("wunss", S(("ph", d.Ph), ("U", g), ("A", bound), ("B", x)), LevelWU(d.Ph, g), boundIn, iunSub);
    }

    /// <summary>A set S with ( d.Ph -> body C_ S ), for body a singleton of a tuple, or a union of such (nested).</summary>
    /// With <paramref name="props"/>, a component whose set is a proposition of the model is bounded by 1o (<see cref="ElemBound"/>).
    private (string, Proof) SubsetBound(PCtx d, string body, bool props = false, IReadOnlySet<string>? avoid = null)
    {
        SyntaxTree n = pr.Parse("class", body.Split(' '))!;
        if (n.Rule.Label == "csn")
        {
            string a = pr.Render(n.Children[0]);
            (string s, Proof aIn) = ElemBound(d, a, props, avoid);
            return (s, pr.Apply("snssd", S(("ph", d.Ph), ("A", a), ("B", s)), aIn));
        }
        if (n.Rule.Label == "ciun")
        {
            string v = pr.Render(n.Children[0]), dom = pr.Render(n.Children[1]), inner = pr.Render(n.Children[2]);
            if (d.Ph.Split(' ').Contains(v))
            {
                // As in BoundedIun: rename the union's variable apart, and bound the renamed union.
                string v2 = FreshFor(d.Ph, body);
                string body2 = $"U_ {v2} e. {dom} {SubstFree(inner, v, v2)}";
                (string s2, Proof sub2) = SubsetBound(d, body2, props, avoid);
                return (s2, pr.Apply("eqsstrd", S(("ph", d.Ph), ("A", body), ("B", body2), ("C", s2)), AlphaIn(d.Ph, body, body2), sub2));
            }
            PCtx e = EnterText(d, v, dom);
            var inside = new HashSet<string>(avoid ?? new HashSet<string>()) { v };
            (string s, Proof sub) = SubsetBound(e, inner, props, inside);
            if (!props && s.Split(' ').Contains(v))
            {
                (s, sub) = SubsetBound(e, inner, props: true, inside);
            }
            if (s.Split(' ').Contains(v))
            {
                throw NoBound($"no bound for {body} free of {v}");
            }
            return (s, pr.Apply("iunssd", S(("ph", d.Ph), ("x", v), ("A", dom), ("B", inner), ("C", s)), sub));
        }
        throw NoBound($"no bound yet for the union body {body} in a weak universe (milestone 4: an indexed union needs reflection)");
    }

    /// <summary>A set S with ( d.Ph -> a e. S ): a variable's domain, a product for a pair, a singleton for a closed term.</summary>
    /// With <paramref name="props"/>, a member of a proposition of the model whose text mentions a set variable (one
    /// that depends on a bound variable) is bounded by 1o: a proposition is (/) or 1o, so its member is (/) (lean-pf0).
    private (string, Proof) ElemBound(PCtx d, string a, bool props = false, IReadOnlySet<string>? avoid = null)
    {
        foreach ((Proof p, string h) in Facts(d))
        {
            if (h.StartsWith(a + " e. ", StringComparison.Ordinal))
            {
                string s = h[(a.Length + 4)..];
                if (props && s.Split(' ').Any(tok => pr.Database.FloatOf(tok) is { Expr.Type: "setvar" }))
                {
                    try
                    {
                        Proof isProp = PropIn2o(d, s);
                        EnsurePf0();
                        Proof is0 = _d.Syl(_d.Jca(isProp, p), pr.Apply("lean-pf0", S(("A", s), ("B", a))));
                        return ("1o", pr.Apply("eqeltrd", S(("ph", d.Ph), ("A", a), ("B", "(/)"), ("C", "1o")), is0, _d.Lift(d.Ph, pr.Apply("0lt1o", S()))));
                    }
                    catch (Refused)
                    {
                    }
                    if (avoid is not null && Mentions(s, avoid))
                    {
                        // A component's type that depends on an earlier one: a member of its bound (Families.cs).
                        (string wide, Proof inWide) = SetBound(d, s, avoid);
                        return (wide, pr.Apply("sseldd", S(("ph", d.Ph), ("A", s), ("B", wide), ("C", a)), inWide, p));
                    }
                }
                return (s, p);
            }
        }
        SyntaxTree n = pr.Parse("class", a.Split(' '))!;
        if (n.Rule.Label == "cop")
        {
            string l = pr.Render(n.Children[0]), r = pr.Render(n.Children[1]);
            (string sl, Proof pl) = ElemBound(d, l, props, avoid);
            (string sr, Proof pr2) = ElemBound(d, r, props, avoid);
            return ($"( {sl} X. {sr} )", pr.Apply("opelxpd", S(("ph", d.Ph), ("A", l), ("B", r), ("C", sl), ("D", sr)), pl, pr2));
        }
        if (a.Split(' ').All(tok => pr.Database.FloatOf(tok) is null || pr.Database.FloatOf(tok)!.Expr.Type != "setvar"))
        {
            return ($"{{ {a} }}", pr.Apply("snidg", S(("A", a), ("V", "_V"))) is var sn
                ? _d.Syl(Exists(d.Ph, a), sn) : default);
        }
        throw new Refused($"no set yet known to contain {a}");
    }

    /// <summary>A constant applied to arguments, ( ( lean.c ` U ) ` a1 ) …, as the constant and the arguments.</summary>
    private (Name, List<string>)? ConstApp(string x)
    {
        var args = new List<string>();
        SyntaxTree? n = pr.Parse("class", x.Split(' '));
        while (n is { Rule.Label: "cfv" })
        {
            string fn = pr.Render(n.Children[1]), a = pr.Render(n.Children[0]);
            if (a == "U" && _tokenNames.TryGetValue(fn, out Name? name))
            {
                args.Reverse();
                return (name, args);
            }
            args.Add(a);
            n = n.Children[1];
        }
        return null;
    }

    /// <summary>( d.Ph -> X e. 2o ) for a proposition of the model, if ( φ , 1o , (/) ), or one assumed.</summary>
    private Proof PropIn2o(PCtx d, string x) => lowered ? Once(d, x, "2o", (e, y, _) => PropIn2oCore(e, y)) : PropIn2oCore(d, x);

    private Proof PropIn2oCore(PCtx d, string x)
    {
        if (TryHyp(d, $"{x} e. 2o") is Proof direct)
        {
            return direct;
        }
        SyntaxTree n = pr.Parse("class", x.Split(' '))!;
        if (n.Rule.Label == "cif" && pr.Render(n.Children[1]) == "1o" && pr.Render(n.Children[2]) == "(/)")
        {
            Proof df = pr.Apply("df2o3", S());
            Proof one = pr.Apply("eleqtrri", S(("A", "1o"), ("B", "{ (/) , 1o }"), ("C", "2o")), pr.Apply("prid2", S(("A", "(/)"), ("B", "1o")), pr.Apply("1oex", S())), df);
            Proof zero = pr.Apply("eleqtrri", S(("A", "(/)"), ("B", "{ (/) , 1o }"), ("C", "2o")), pr.Apply("prid1", S(("A", "(/)"), ("B", "1o")), pr.Apply("0ex", S())), df);
            return _d.Lift(d.Ph, pr.Apply("ifcli", S(("ph", pr.Render(n.Children[0])), ("A", "1o"), ("B", "(/)"), ("C", "2o")), one, zero));
        }
        if (x == "(/)")
        {
            Proof df = pr.Apply("df2o3", S());
            return _d.Lift(d.Ph, pr.Apply("eleqtrri", S(("A", "(/)"), ("B", "{ (/) , 1o }"), ("C", "2o")), pr.Apply("prid1", S(("A", "(/)"), ("B", "1o")), pr.Apply("0ex", S())), df));
        }
        if (ConstApp(x) is (Name head, List<string> cargs))
        {
            // A proposition former applied (Bool.Reflects b p): through its typing lemma, argument by argument.
            return ConstAppMem(d, head, cargs, "2o");
        }
        // A relation variable applied, r a b with r e. ( ( 2o ^m B ) ^m A ) (DecidableRel, in mathlib's headline cone
        // through Nat.instLinearOrder): down the application chain to its last map into 2o (elmapi, ffvelcdmd).
        if (n.Rule.Label == "cfv" && FnType(d, pr.Render(n.Children[1])) is (Proof pf, string tyf)
            && pr.Parse("class", tyf.Split(' ')) is { Rule.Label: "co" } tyn && pr.Render(tyn.Children[2]) == "^m" && pr.Render(tyn.Children[0]) == "2o")
        {
            string fn = pr.Render(n.Children[1]), arg = pr.Render(n.Children[0]), fdom = pr.Render(tyn.Children[1]);
            Proof argIn = TryHyp(d, $"{arg} e. {fdom}") ?? HypAlpha(d, arg, fdom) ?? TextMem(d, arg, fdom);
            Proof isF = _d.Syl(pf, pr.Apply("elmapi", S(("A", fn), ("B", "2o"), ("C", fdom))));
            return pr.Apply("ffvelcdmd", S(("ph", d.Ph), ("F", fn), ("A", fdom), ("B", "2o"), ("C", arg)), isF, argIn);
        }
        throw new Refused($"no proof yet that {x} is a proposition");
    }

    /// <summary>The value of a Nat literal's text, ( lean.Nat.-lit ` ( lean.Nat.-ofnum ` N ) ) with N a decimal, or null.</summary>
    private static System.Numerics.BigInteger? LitOfText(string x)
    {
        const string pre = "( lean.Nat.-lit ` ( lean.Nat.-ofnum ` ", post = " ) )";
        if (!x.StartsWith(pre, StringComparison.Ordinal) || !x.EndsWith(post, StringComparison.Ordinal))
        {
            return null;
        }
        // Decimal's inverse: a digit, or ; D d.
        var toks = x[pre.Length..^post.Length].Split(' ');
        int i = 0;
        System.Numerics.BigInteger? Num()
        {
            if (i >= toks.Length)
            {
                return null;
            }
            string tok = toks[i++];
            if (tok.Length == 1 && char.IsAsciiDigit(tok[0]))
            {
                return tok[0] - '0';
            }
            if (tok != ";" || Num() is not System.Numerics.BigInteger hi || i >= toks.Length || toks[i].Length != 1 || !char.IsAsciiDigit(toks[i][0]))
            {
                return null;
            }
            return hi * 10 + (toks[i++][0] - '0');
        }
        return Num() is System.Numerics.BigInteger v && i == toks.Length ? v : null;
    }

    /// <summary>( d.Ph -> x e. dom ) by the texts alone: a level of the tower, or a map into one (fmpt, mptelixpg).</summary>
    private Proof TextMem(PCtx d, string x, string dom)
    {
        SyntaxTree dn = pr.Parse("class", dom.Split(' '))!;
        SyntaxTree xn = pr.Parse("class", x.Split(' '))!;
        if (BetaHead(d, dom) is (Proof whole, string reduced))
        {
            // The expected type is a map applied to an argument (a constant motive at its index): reduce it first.
            return pr.Apply("eleqtrrd", S(("ph", d.Ph), ("A", x), ("B", reduced), ("C", dom)), TextMem(d, x, reduced), whole);
        }
        if (xn.Rule.Label != "cmpt" || dn.Rule.Label is not ("co" or "cixp"))
        {
            bool level = dom == "2o" || dn.Rule.Label == "cfv" && pr.Render(dn.Children[1]) == "U" && OrdinalIndex(pr.Render(dn.Children[0])) >= 0;
            if (!level && LitOfText(x) is System.Numerics.BigInteger lv)
            {
                // A Nat literal, ( lean.Nat.-lit ` ( lean.Nat.-ofnum ` N ) ), as an argument (OfNat.ofNat Nat 2 _):
                // in Nat by its constructor form, as the literal itself is.
                Typed lm = LitMem(d, (NatLit)t.Nat(lv));
                return lm.Ty == dom ? lm.P : pr.Apply("eleqtrd", S(("ph", d.Ph), ("A", x), ("B", lm.Ty), ("C", dom)), lm.P, AlphaIn(d.Ph, lm.Ty, dom));
            }
            if (!level && xn.Rule.Label == "cfv" && FnType(d, pr.Render(xn.Children[1])) is (Proof pf, string tyf))
            {
                // A function variable's value (z e. ( ( lean.Nat ` U ) ^m D ), applied), by its own hypothesis.
                string fv = pr.Render(xn.Children[1]), arg = pr.Render(xn.Children[0]);
                SyntaxTree tyn = pr.Parse("class", tyf.Split(' '))!;
                string fdom = pr.Render(tyn.Children[1]);
                Proof? aIn = TryHyp(d, $"{arg} e. {fdom}") ?? HypAlpha(d, arg, fdom) ?? HypDelta(d, arg, fdom);
                if (aIn is null)
                {
                    // An argument that isn't a hypothesis's variable: a constant ( f false true, Nat.bitwise's
                    // f : Bool → Bool → Bool at the two booleans), typed as any term of that domain.
                    try
                    {
                        aIn = TextMem(d, arg, fdom);
                    }
                    catch (Refused)
                    {
                    }
                }
                if (aIn is Proof ai)
                {
                    (Proof cur, string ty) = ApplyText(d.Ph, pf, fv, tyf, arg, ai);
                    if (ty == dom)
                    {
                        return cur;
                    }
                    try
                    {
                        return Retype(d, x, cur, ty, dom);   // its type may be a map applied, ( ( y e. Nat |-> Nat ) ` z )
                    }
                    catch (Refused)
                    {
                    }
                }
            }
            if (!level && xn.Rule.Label == "cfv" && xn.Children[1].Rule.Label == "cmpt" && BetaHead(d, x) is (Proof xeq, string xred))
            {
                // A map applied, ( ( w e. Nat |-> w ) ` X ) (well-founded recursion's InvImage id, in Nat.sqrt_isSqrt of
                // mathlib's headline cone): β first, then the reduced term.
                return pr.Apply("eqeltrd", S(("ph", d.Ph), ("A", x), ("B", xred), ("C", dom)), xeq, TextMem(d, xred, dom));
            }
            if (!level && ConstApp(x) is (Name head, List<string> cargs))
            {
                // Not a type in a universe but a term of an ordinary type (an instance, instLTNat : LT Nat): typed
                // through its constant's typing lemma, argument by argument.
                return ConstAppMem(d, head, cargs, dom);
            }
            // A variable of an ordinary type (o e. ( lean.Nat ` U )): by its own hypothesis, as it stands, up to bound
            // names, or once the hypothesis's type is reduced.
            if (!level && (TryHyp(d, $"{x} e. {dom}") ?? HypAlpha(d, x, dom) ?? HypBeta(d, x, dom) ?? HypDelta(d, x, dom) ?? HypTypeEq(d, x, dom)) is Proof hb)
            {
                return hb;
            }
            if (!level && x == "(/)" && ProofFromMember(d, dom) is Proof held)
            {
                return held;
            }
            if (!level && ProjOfVar(d, x) is (Proof fp, string fty))
            {
                // A field of a local, or a closed field (a List.rec value's, Lean.Omega.Coeffs.gcd at a literal list):
                // by the structure's projection lemma.
                try
                {
                    return Retype(d, x, fp, fty, dom);
                }
                catch (Refused)
                {
                }
            }
            return UnivMem(d, x, dom);
        }
        string v = pr.Render(xn.Children[0]), vd = pr.Render(xn.Children[1]), body = pr.Render(xn.Children[2]);
        if (d.Ph.Split(' ').Contains(v) || dom.Split(' ').Contains(v))
        {
            string y = FreshFor(d.Ph, x, dom);
            string x2 = $"( {y} e. {vd} |-> {SubstFree(body, v, y)} )";
            return pr.Apply("eqeltrd", S(("ph", d.Ph), ("A", x), ("B", x2), ("C", dom)), AlphaIn(d.Ph, x, x2), TextMem(d, x2, dom));
        }
        bool dep = dn.Rule.Label == "cixp";
        string ddom = pr.Render(dn.Children[1]);
        string cod = dep ? SubstFree(pr.Render(dn.Children[2]), pr.Render(dn.Children[0]), v) : pr.Render(dn.Children[0]);
        if (ddom != vd && BetaHead(d, ddom) is (Proof deq, string dred))
        {
            // The expected domain is such an application, ( ( n e. Nat |-> Nat ) ` p ) for Nat: the same map is in the
            // type over the reduced domain, and the two types are equal (ixpeq1d, oveq2d).
            string dom2 = dep ? $"X_ {pr.Render(dn.Children[0])} e. {dred} {pr.Render(dn.Children[2])}" : $"( {pr.Render(dn.Children[0])} ^m {dred} )";
            Proof same = dep
                ? pr.Apply("ixpeq1d", S(("ph", d.Ph), ("x", pr.Render(dn.Children[0])), ("A", ddom), ("B", dred), ("C", pr.Render(dn.Children[2]))), deq)
                : pr.Apply("oveq2d", S(("ph", d.Ph), ("A", ddom), ("B", dred), ("C", pr.Render(dn.Children[0])), ("F", "^m")), deq);
            return pr.Apply("eleqtrrd", S(("ph", d.Ph), ("A", x), ("B", dom2), ("C", dom)), TextMem(d, x, dom2), same);
        }
        if (ddom != vd)
        {
            // The same domain up to bound names (PSigma Nat ( r e. Nat |-> Nat ) against … ( q e. Nat |-> Nat ), a
            // well-founded definition's packed arguments): the type over the map's own domain is the same type.
            // Or one domain is a definition of the other (Nat.Internal.Linear.Poly, an abbrev for List (Nat × Var),
            // in Poly.cancel's binder where its type says List): unfolded by its df- statement (DeltaType).
            Proof deqA = DomainEq(d.Ph, ddom, vd) ?? TypeEq(d, ddom, vd) ?? throw new Refused($"a map over {vd} where {ddom} is expected");
            string dom2 = dep ? $"X_ {pr.Render(dn.Children[0])} e. {vd} {pr.Render(dn.Children[2])}" : $"( {pr.Render(dn.Children[0])} ^m {vd} )";
            Proof same = dep
                ? pr.Apply("ixpeq1d", S(("ph", d.Ph), ("x", pr.Render(dn.Children[0])), ("A", ddom), ("B", vd), ("C", pr.Render(dn.Children[2]))), deqA)
                : pr.Apply("oveq2d", S(("ph", d.Ph), ("A", ddom), ("B", vd), ("C", pr.Render(dn.Children[0])), ("F", "^m")), deqA);
            return pr.Apply("eleqtrrd", S(("ph", d.Ph), ("A", x), ("B", dom2), ("C", dom)), TextMem(d, x, dom2), same);
        }
        PCtx e = EnterText(d, v, vd);
        Proof q = TextMem(e, body, cod);
        Proof ral = pr.Apply("ralrimiva", S(("ph", d.Ph), ("ps", $"{body} e. {cod}"), ("x", v), ("A", vd)), q);
        if (dep)
        {
            string tyX = $"X_ {v} e. {vd} {cod}";
            Proof bi = _d.Syl(Exists(d.Ph, vd), pr.Apply("mptelixpg", S(("x", v), ("I", vd), ("J", body), ("K", cod), ("V", "_V"))));
            Proof inX = pr.Apply("mpbird", S(("ph", d.Ph), ("ps", $"{x} e. {tyX}"), ("ch", $"A. {v} e. {vd} {body} e. {cod}")), ral, bi);
            return tyX == dom ? inX : pr.Apply("eleqtrd", S(("ph", d.Ph), ("A", x), ("B", tyX), ("C", dom)), inX, AlphaIn(d.Ph, tyX, dom));
        }
        Proof fmap = pr.Apply("fmpt", S(("x", v), ("A", vd), ("C", body), ("B", cod), ("F", x)), pr.Apply("eqid", S(("A", x))));
        Proof fn = pr.Apply("sylib", S(("ph", d.Ph), ("ps", $"A. {v} e. {vd} {body} e. {cod}"), ("ch", $"{x} : {vd} --> {cod}")), ral, fmap);
        Proof bi2 = pr.Apply("elmapd", S(("ph", d.Ph), ("A", cod), ("B", vd), ("C", x), ("V", "_V"), ("W", "_V")), Exists(d.Ph, cod), Exists(d.Ph, vd));
        return pr.Apply("mpbird", S(("ph", d.Ph), ("ps", $"{x} e. {dom}"), ("ch", $"{x} : {vd} --> {cod}")), fn, bi2);
    }

    /// <summary>
    /// ( d.Ph -> t = t' ) for t a map applied to an argument, ( ( w e. D |-> B ) ` a ), with a shown in D: t' is B at a.
    /// Lean's kernel reduces such a type silently (a recursor's motive at its index); the model's texts keep it until
    /// someone asks. Null when t isn't one, or the argument can't be shown in the map's domain.
    /// </summary>
    private (Proof Eq, string To)? BetaHead(PCtx d, string t)
    {
        SyntaxTree n = pr.Parse("class", t.Split(' '))!;
        if (n.Rule.Label == "cfv" && n.Children[1].Rule.Label == "cfv" && BetaHead(d, pr.Render(n.Children[1])) is (Proof inner, string f2))
        {
            // The function is itself such an application (a map of several arguments): reduce it, then go on.
            string a0 = pr.Render(n.Children[0]), applied = $"( {f2} ` {a0} )";
            Proof e1 = pr.Apply("fveq1d", S(("ph", d.Ph), ("A", a0), ("F", pr.Render(n.Children[1])), ("G", f2)), inner);
            return BetaHead(d, applied) is (Proof e2, string to2) ? (_d.Trans(e1, e2), to2) : (e1, applied);
        }
        if (n.Rule.Label != "cfv" || n.Children[1].Rule.Label != "cmpt")
        {
            return null;
        }
        SyntaxTree fn = n.Children[1];
        string w = pr.Render(fn.Children[0]), wd = pr.Render(fn.Children[1]), body = pr.Render(fn.Children[2]);
        string arg = pr.Render(n.Children[0]), f = pr.Render(fn);
        Proof? argIn = wd == "_V" ? Exists(d.Ph, arg) : TryHyp(d, $"{arg} e. {wd}") ?? HypAlpha(d, arg, wd);
        if (argIn is null)
        {
            try
            {
                argIn = TextMem(d, arg, wd);
            }
            catch (Refused e)
            {
                if (System.Environment.GetEnvironmentVariable("TENET_DEBUG") is not null) Console.Error.WriteLine($"[debug] BetaHead: {arg} not in {wd}: {e.Message}");
                return null;
            }
        }
        Proof eq = BetaShadowed(d.Ph, pr.Apply("eqid", S(("A", f))), w, wd, body, arg, argIn.Value, f);
        return (eq, Rhs(eq));
    }

    /// <summary>
    /// ( d.Ph -> (/) e. P ) for a proposition P that some variable of the context is in (a proof bound by a class
    /// term, y e. P): a proposition with a member holds (lean-pf). A context entered for a Lean binder records this
    /// itself; one entered for a text's binder (EnterText) doesn't.
    /// </summary>
    private Proof? ProofFromMember(PCtx d, string prop)
    {
        foreach ((Proof p, string h) in Facts(d))
        {
            int at = h.IndexOf(" e. ", StringComparison.Ordinal);
            if (at <= 0 || h[(at + 4)..] != prop || h[..at].Contains(' '))
            {
                continue;
            }
            try
            {
                Proof isProp = UnivMem(d, prop, "2o");
                EnsurePf();
                return _d.Syl(_d.Jca(isProp, p), ApplyId("lean-pf", S(("A", prop), ("B", h[..at]))));
            }
            catch (Refused)
            {
            }
        }
        return null;
    }

    /// <summary>( d.Ph -> a e. dom ) from a fact a e. T whose type is a map applied to an argument that reduces to dom.</summary>
    private Proof? HypBeta(PCtx d, string a, string dom)
    {
        foreach ((Proof p, string h) in Facts(d))
        {
            if (!h.StartsWith(a + " e. ( ( ", StringComparison.Ordinal))
            {
                continue;
            }
            string have = h[(a.Length + 4)..];
            if (BetaHead(d, have) is not (Proof eq, string to))
            {
                continue;
            }
            Proof red = pr.Apply("eleqtrd", S(("ph", d.Ph), ("A", a), ("B", have), ("C", to)), p, eq);
            if (to == dom)
            {
                return red;
            }
            try
            {
                return pr.Apply("eleqtrd", S(("ph", d.Ph), ("A", a), ("B", to), ("C", dom)), red, AlphaIn(d.Ph, to, dom));
            }
            catch (Refused)
            {
            }
        }
        return null;
    }

    /// <summary>
    /// ( d.Ph -> a e. dom ) where dom, or the type of a's hypothesis, is a definition at the universe that unfolds to
    /// the other: a list variable bound as List Int where Lean.Omega.IntList.gcd asks for an IntList (an abbreviation of
    /// List Int), in the induction of Lean.Omega.IntList.gcd_dvd under mathlib's headline. Up to bound names, and
    /// through a few definitions in a row.
    /// </summary>
    private Proof? HypDelta(PCtx d, string a, string dom, int depth = 0)
    {
        if (depth > 3)
        {
            return null;
        }
        if (DeltaType(d.Ph, dom) is Proof eq)
        {
            // The type asked for is a definition: a in what it unfolds to.
            string to = Rhs(eq);
            if ((TryHyp(d, $"{a} e. {to}") ?? HypAlpha(d, a, to) ?? HypDelta(d, a, to, depth + 1)) is Proof inTo)
            {
                return pr.Apply("eleqtrrd", S(("ph", d.Ph), ("A", a), ("B", to), ("C", dom)), inTo, eq);
            }
        }
        foreach ((Proof p, string h) in Facts(d))
        {
            // a's hypothesis has a definition for its type: unfolded, it is dom.
            if (!h.StartsWith(a + " e. ", StringComparison.Ordinal) || DeltaType(d.Ph, h[(a.Length + 4)..]) is not Proof heq)
            {
                continue;
            }
            string have = h[(a.Length + 4)..], to = Rhs(heq);
            Proof red = pr.Apply("eleqtrd", S(("ph", d.Ph), ("A", a), ("B", have), ("C", to)), p, heq);
            if (to == dom)
            {
                return red;
            }
            try
            {
                return pr.Apply("eleqtrd", S(("ph", d.Ph), ("A", a), ("B", to), ("C", dom)), red, AlphaIn(d.Ph, to, dom));
            }
            catch (Refused)
            {
            }
        }
        return null;
    }

    private Proof? DomainEq(string ph, string a, string b, int depth = 0)
    {
        // ( ph -> a = b ): equal up to bound names, after unfolding definitions on either side (at most four).
        try
        {
            return AlphaIn(ph, a, b);
        }
        catch (Refused)
        {
        }
        if (depth > 3)
        {
            return null;
        }
        if (DeltaType(ph, b) is Proof eb && DomainEq(ph, a, Rhs(eb), depth + 1) is Proof ab)
        {
            return _d.Trans(ab, _d.Symm(eb));
        }
        if (DeltaType(ph, a) is Proof ea && DomainEq(ph, Rhs(ea), b, depth + 1) is Proof a2b)
        {
            return _d.Trans(ea, a2b);
        }
        return null;
    }

    /// <summary>
    /// ( d.Ph -> a = b ) for two types equal once the maps applied to arguments inside them are reduced, under binders
    /// too, or null: X_ y e. A ( ( ( s e. A |-> Nat ) ` y ) ^m P ) and X_ y e. A ( Nat ^m P ), the type of the recursive
    /// call in Nat.gcd's equation as the motive gives it and as Lean's kernel shows it. Lowered only: there a type family
    /// is substituted where it is used (Families.cs), which leaves such applications inside types.
    /// </summary>
    private Proof? TypeEq(PCtx d, string a, string b, int depth = 0)
    {
        if (!lowered || depth > 24)
        {
            return null;
        }
        try
        {
            return AlphaIn(d.Ph, a, b);
        }
        catch (Refused)
        {
        }
        if (BetaHead(d, a) is (Proof ea, string a2))
        {
            return TypeEq(d, a2, b, depth + 1) is Proof rest ? _d.Trans(ea, rest) : null;
        }
        if (BetaHead(d, b) is (Proof eb, string b2))
        {
            return TypeEq(d, a, b2, depth + 1) is Proof rest ? _d.Trans(rest, _d.Symm(eb)) : null;
        }
        SyntaxTree na = pr.Parse("class", a.Split(' '))!, nb = pr.Parse("class", b.Split(' '))!;
        string A(int i) => pr.Render(na.Children[i]);
        string B(int i) => pr.Render(nb.Children[i]);
        bool mapA = na.Rule.Label == "co" && A(2) == "^m", mapB = nb.Rule.Label == "co" && B(2) == "^m";
        if (mapA && mapB)
        {
            return TypeEq(d, A(0), B(0), depth + 1) is Proof cod && TypeEq(d, A(1), B(1), depth + 1) is Proof dom
                ? pr.Apply("oveq12d", S(("ph", d.Ph), ("A", A(0)), ("B", B(0)), ("C", A(1)), ("D", B(1)), ("F", "^m")), cod, dom) : null;
        }
        if (na.Rule.Label == "cfv" && nb.Rule.Label == "cfv")
        {
            return TypeEq(d, A(1), B(1), depth + 1) is Proof fn && TypeEq(d, A(0), B(0), depth + 1) is Proof arg
                ? pr.Apply("fveq12d", S(("ph", d.Ph), ("F", A(1)), ("G", B(1)), ("A", A(0)), ("B", B(0))), fn, arg) : null;
        }
        bool pa = na.Rule.Label == "cixp", pb = nb.Rule.Label == "cixp";
        if (!(pa && pb || pa && mapB || mapA && pb))
        {
            return null;
        }
        if (mapA)
        {
            return TypeEq(d, b, a, depth + 1) is Proof turned ? _d.Symm(turned) : null;
        }
        // A product against a product, or against ( C ^m D ), which is X_ v e. D C (ixpconstg).
        string da = A(1), db = B(1), v = FreshFor(d.Ph, a, b, string.Join(' ', d.Binders));
        string ba = SubstFree(A(2), A(0), v), bb = pb ? SubstFree(B(2), B(0), v) : B(0);
        if (TypeEq(d, da, db, depth + 1) is not Proof doms || TypeEq(EnterText(d, v, da), ba, bb, depth + 1) is not Proof bodies)
        {
            return null;
        }
        string over = $"X_ {v} e. {da} {ba}";
        Proof eq = _d.Trans(AlphaIn(d.Ph, a, over), pr.Apply("ixpeq2dva", S(("ph", d.Ph), ("x", v), ("A", da), ("B", ba), ("C", bb)), bodies));
        if (pb)
        {
            string end = $"X_ {v} e. {db} {bb}";
            eq = _d.Trans(eq, pr.Apply("ixpeq1d", S(("ph", d.Ph), ("x", v), ("A", da), ("B", db), ("C", bb)), doms));
            return _d.Trans(eq, AlphaIn(d.Ph, end, b));
        }
        eq = _d.Trans(eq, _d.Syl(_d.Jca(Exists(d.Ph, da), Exists(d.Ph, bb)),
            pr.Apply("ixpconstg", S(("x", v), ("A", da), ("B", bb), ("V", "_V"), ("W", "_V")))));
        return _d.Trans(eq, pr.Apply("oveq2d", S(("ph", d.Ph), ("A", da), ("B", db), ("C", bb), ("F", "^m")), doms));
    }

    /// <summary>( d.Ph -> a e. dom ) from a fact a e. D' with D' equal to dom once both are reduced (TypeEq).</summary>
    private Proof? HypTypeEq(PCtx d, string a, string dom)
    {
        foreach ((Proof p, string h) in lowered ? Facts(d) : [])
        {
            if (h.StartsWith(a + " e. ", StringComparison.Ordinal) && h[(a.Length + 4)..] is string have && TypeEq(d, have, dom) is Proof eq)
            {
                return pr.Apply("eleqtrd", S(("ph", d.Ph), ("A", a), ("B", have), ("C", dom)), p, eq);
            }
        }
        return null;
    }

    /// <summary>( ph -> ( lean.c ` U ) = c's value ) for a type that is a constant at the universe with a definition; null otherwise.</summary>
    private Proof? DeltaType(string ph, string ty)
    {
        SyntaxTree? n = pr.Parse("class", ty.Split(' '));
        if (n is not { Rule.Label: "cfv" } || pr.Render(n.Children[0]) != "U")
        {
            return null;
        }
        string tok = pr.Render(n.Children[1]);
        if (!_values.ContainsKey(tok) || _choiceDependent.Contains(tok) || !pr.Database.Statements.ContainsKey("df-" + LabelPart(tok)))
        {
            return null;
        }
        try
        {
            return DeltaEq(ph, tok);
        }
        catch (Refused)
        {
            return null;
        }
    }

    /// <summary>( d.Ph -> a e. dom ) from a fact a e. D' with D' equal to dom up to bound names.</summary>
    private Proof? HypAlpha(PCtx d, string a, string dom)
    {
        foreach ((Proof p, string h) in Facts(d))
        {
            if (!h.StartsWith(a + " e. ", StringComparison.Ordinal))
            {
                continue;
            }
            string have = h[(a.Length + 4)..];
            try
            {
                return pr.Apply("eleqtrd", S(("ph", d.Ph), ("A", a), ("B", have), ("C", dom)), p, AlphaIn(d.Ph, have, dom));
            }
            catch (Refused)
            {
            }
        }
        return null;
    }

    private Proof? TryHyp(PCtx d, string h)
    {
        try
        {
            return HypIn(d, h);
        }
        catch (Refused)
        {
            return null;
        }
    }

    /// <summary>Every fact the context has: its conjuncts and its locals' memberships.</summary>
    /// <summary>
    /// ( d.Ph -> f e. T ) with T a map type (X_ or ^m), for a function variable with such a hypothesis or an application
    /// chain of one (each argument in its domain); null otherwise.
    /// </summary>
    /// <summary>
    /// ( d.Ph -> f e. T ) for f a field of a local of a structure's type, ( 1st ` ( 2nd ` p ) ) for p.1 (a well-founded
    /// definition's packed arguments, PSigma, whose first is a function m : Type → Type): by the structure's
    /// projection lemma at the local. Null when f isn't one.
    /// </summary>
    private (Proof P, string Ty)? ProjOfVar(PCtx d, string f)
    {
        try
        {
            if (ProjTerm(d, f) is not Proj pe)
            {
                return null;
            }
            Typed m = ProjMem(d, pe);
            string have = _d.Split(m.P.Proves).X;
            if (have == $"{f} e. {m.Ty}")
            {
                return (m.P, m.Ty);
            }
            // A closed field's own text may name its bound variables differently from the one asked about.
            SyntaxTree hn = pr.Parse("wff", have.Split(' '))!;
            string elem = pr.Render(hn.Children[0]), ty = pr.Render(hn.Children[1]);
            return pe.HasFVar ? null
                : (pr.Apply("eqeltrd", S(("ph", d.Ph), ("A", f), ("B", elem), ("C", ty)), AlphaIn(d.Ph, f, elem), m.P), ty);
        }
        catch (Refused)
        {
            return null;
        }
    }

    /// <summary>The Lean term a text of fields of a local stands for: p for a local, s.i for ( 1st ` ( 2nd ` … s ) ).</summary>
    private Expr? ProjTerm(PCtx d, string f)
    {
        const string first = "( 1st ` ", second = "( 2nd ` ";
        if (_closedProjs.TryGetValue(f, out Proj? closed))
        {
            return closed;
        }
        if (!f.Contains(' '))
        {
            foreach ((ulong id, string name) in d.Vars)
            {
                if (name == f && d.Types.ContainsKey(id))
                {
                    return t.FVar(id);
                }
            }
            return null;
        }
        if (!f.StartsWith(first, StringComparison.Ordinal) || !f.EndsWith(" )", StringComparison.Ordinal))
        {
            return null;
        }
        string inner = f[first.Length..^2];
        int idx = -1;
        while (inner.StartsWith(second, StringComparison.Ordinal) && inner.EndsWith(" )", StringComparison.Ordinal))
        {
            // The innermost ( 2nd ` may be the structure's own text ( a field of a field ): try the longest chain that
            // is a structure with that many fields.
            inner = inner[second.Length..^2];
            idx++;
            if (idx >= 0 && ProjTerm(d, inner) is Expr s
                && Ops.Spine(_typing.Whnf(InferIn(d, s)), out _) is Const sc
                && env.Find(sc.Name) is { Kind: ConstKind.Inductive, Ctors.Length: 1 } ind
                && !IsProposition(ind) && idx < env.Find(ind.Ctors[0])!.NumFields)
            {
                return t.Proj(ind.Name, idx, s);
            }
        }
        return null;
    }

    private (Proof P, string Ty)? FnType(PCtx d, string f)
    {
        foreach ((Proof p, string h) in Facts(d))
        {
            if (h.StartsWith($"{f} e. ", StringComparison.Ordinal)
                && pr.Parse("class", h[(f.Length + 4)..].Split(' ')) is { } tn
                && (tn.Rule.Label == "cixp" || tn.Rule.Label == "co" && pr.Render(tn.Children[2]) == "^m"))
            {
                return (p, h[(f.Length + 4)..]);
            }
        }
        if (ProjOfVar(d, f) is (Proof pp, string pty)
            && pr.Parse("class", pty.Split(' ')) is { } ptn
            && (ptn.Rule.Label == "cixp" || ptn.Rule.Label == "co" && pr.Render(ptn.Children[2]) == "^m"))
        {
            return (pp, pty);
        }
        SyntaxTree? n = pr.Parse("class", f.Split(' '));
        if (n is not { Rule.Label: "cfv" })
        {
            return null;
        }
        string g = pr.Render(n.Children[1]), a = pr.Render(n.Children[0]);
        if (FnType(d, g) is not (Proof pg, string tyg))
        {
            return null;
        }
        SyntaxTree tg = pr.Parse("class", tyg.Split(' '))!;
        string dom = pr.Render(tg.Children[1]);
        Proof? aIn = TryHyp(d, $"{a} e. {dom}") ?? HypAlpha(d, a, dom) ?? HypDelta(d, a, dom);
        if (aIn is null)
        {
            try
            {
                aIn = TextMem(d, a, dom);
            }
            catch (Refused)
            {
                return null;
            }
        }
        (Proof cur, string ty) = ApplyText(d.Ph, pg, g, tyg, a, aIn.Value);
        SyntaxTree tn2 = pr.Parse("class", ty.Split(' '))!;
        return tn2.Rule.Label == "cixp" || tn2.Rule.Label == "co" && pr.Render(tn2.Children[2]) == "^m" ? (cur, ty) : null;
    }

    private IEnumerable<(Proof, string)> Facts(PCtx d)
    {
        foreach (string h in Conjuncts(d.Ph))
        {
            yield return (Hyp(d.Ph, h)!.Value, h);
        }
        foreach (var m in d.Mems.Values)
        {
            yield return (m.P, _d.Split(m.P.Proves).X);
        }
    }

    /// <summary>The context extended by a set variable bound by a class term (not a Lean local), with hypothesis x e. dom.</summary>
    private PCtx EnterText(PCtx c, string x, string dom)
    {
        var d = c.Clone();
        string hyp = $"{x} e. {dom}";
        d.Ph = $"( {c.Ph} /\\ {hyp} )";
        foreach (var kv in c.Mems)
        {
            d.Mems[kv.Key] = (Weaken(kv.Value.P, hyp), kv.Value.Ty);
        }
        d.Binders.Add(x);
        return d;
    }

    /// <summary>
    /// ( d.Ph -> ( rec ( F , (/) ) ` k ) e. G ), where d.Ph = ( ta /\ k e. _om ): finds2 over k. The empty stage is
    /// (/) (rdg0); the next stage is F at the last one (rdgsuc), which unfolds to the last stage with the
    /// constructors' tuples over it, a member of G by closure, given the last stage is.
    /// </summary>
    private Proof StageIn(PCtx d, string x, SyntaxTree rdg, string kv, string g)
    {
        string f = pr.Render(rdg.Children[0]), init = pr.Render(rdg.Children[1]);
        if (init != "(/)")
        {
            throw new Refused($"a recursion from {init}, not (/)");
        }
        SyntaxTree ph = pr.Parse("wff", d.Ph.Split(' '))!;
        if (ph.Rule.Label != "wa" || pr.Render(ph.Children[1]) != $"{kv} e. _om")
        {
            throw new Refused($"a stage at {kv} outside a union over _om");
        }
        string ta = pr.Render(ph.Children[0]);
        string y = FreshFor(d.Ph, x, g, f);
        string Phi(string at) => $"( rec ( {f} , (/) ) ` {at} ) e. {g}";
        Proof Sub(string to) => _d.Congruence("wff", Phi("Z"), "Z", pr.Apply("id", S(("ph", $"{kv} = {to}"))));
        // The base: ( rec ( F , (/) ) ` (/) ) = (/), a member of G.
        PCtx baseCtx = d.Clone();
        baseCtx.Ph = ta;
        foreach (var key in baseCtx.Mems.Keys.ToList())
        {
            baseCtx.Mems.Remove(key);
        }
        Proof r0 = _d.Lift(ta, pr.Apply("rdg0", S(("F", f), ("A", "(/)")), pr.Apply("0ex", S())));
        Proof baseP = pr.Apply("eqeltrd", S(("ph", ta), ("A", $"( rec ( {f} , (/) ) ` (/) )"), ("B", "(/)"), ("C", g)), r0, UnivMem(baseCtx, "(/)", g));
        // The step, under ( ( ta /\ y e. _om ) /\ stage y e. G ).
        string stageY = $"( rec ( {f} , (/) ) ` {y} )";
        var stepCtx = new PCtx { Ph = $"( ( {ta} /\\ {y} e. _om ) /\\ {stageY} e. {g} )" };
        Proof yOm = Hyp(stepCtx.Ph, $"{y} e. _om")!.Value;
        Proof suc = _d.Syl(_d.Syl(yOm, pr.Apply("nnon", S(("A", y)))), pr.Apply("rdgsuc", S(("B", y), ("F", f), ("A", "(/)"))));
        Proof app = ApplyStep(stepCtx.Ph, f, stageY);
        Proof eq = _d.Trans(suc, app);
        Proof stepIn = pr.Apply("eqeltrd", S(("ph", stepCtx.Ph), ("A", $"( rec ( {f} , (/) ) ` suc {y} )"), ("B", Rhs(eq)), ("C", g)), eq, UnivMem(stepCtx, Rhs(eq), g));
        Proof ex1 = pr.Apply("ex", S(("ph", $"( {ta} /\\ {y} e. _om )"), ("ps", Phi(y)), ("ch", Phi($"suc {y}"))), stepIn);
        Proof ex2 = pr.Apply("ex", S(("ph", ta), ("ps", $"{y} e. _om"), ("ch", $"( {Phi(y)} -> {Phi($"suc {y}")} )")), ex1);
        Proof stepP = pr.Apply("com12", S(("ph", ta), ("ps", $"{y} e. _om"), ("ch", $"( {Phi(y)} -> {Phi($"suc {y}")} )")), ex2);
        Proof all = pr.Apply("finds2", S(("x", kv), ("y", y), ("ph", Phi(kv)), ("ps", Phi("(/)")), ("ch", Phi(y)), ("th", Phi($"suc {y}")), ("ta", ta)),
            Sub("(/)"), Sub(y), Sub($"suc {y}"), baseP, stepP);
        return pr.Apply("impcom", S(("ph", $"{kv} e. _om"), ("ps", ta), ("ch", Phi(kv))), all);
    }

    /// <summary>( ph -> ( F ` S ) = S' ), F a stage function ( X e. _V |-> ( step ` <. P , X >. ) ), S' the unfolded step.</summary>
    private Proof ApplyStep(string ph, string f, string s)
    {
        SyntaxTree m = pr.Parse("class", f.Split(' '))!;
        if (m.Rule.Label != "cmpt")
        {
            throw new Refused($"a stage function that isn't a map: {f}");
        }
        string x = pr.Render(m.Children[0]), body = pr.Render(m.Children[2]);
        Proof e1 = Beta(ph, pr.Apply("eqid", S(("A", f))), x, "_V", body, s, Exists(ph, s), f);
        string arg = Rhs(e1);   // ( step ` <. P , S >. )
        SyntaxTree a = pr.Parse("class", arg.Split(' '))!;
        string tok = pr.Render(a.Children[1]), packed = pr.Render(a.Children[0]);
        Proof e2 = _d.Trans(e1, UnfoldRaw(ph, tok, packed));
        return Simp(ph, Rhs(e2)) is Proof sp ? _d.Trans(e2, sp) : e2;
    }
}
