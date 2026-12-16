using TenetZfc.Metamath;
using Proof = (System.Collections.Generic.List<string> Proof, TenetZfc.Metamath.Expr Proves);

namespace TenetZfc;

/// <summary>
/// List's structural recursions by their equations, as NatEquations.cs does for Nat's arithmetic. List.foldr, List.map,
/// List.zipWith and List.zipWithAll are compiled through List.brecOn, so unfolding one step of them in a conversion
/// drags List.below and PProd through hundreds of conversions: omega's proofs evaluate their coefficient lists this
/// way (Lean.Omega.IntList.dot is a foldr of a zipWith, IntList.add a zipWithAll), and Nat.sqrt.iter_sq_le's second
/// omega goal spent most of the headline's 5.4 hours there (run 49710062465: List.foldr's brecOn motive in 13,000 of
/// the log's 29,000 conversions). Instead, the list the function recurses on is brought to List.nil or List.cons H T,
/// and the matching equation, foldr f b ( a :: l ) = f a ( foldr f b l ) and the like, is cited: a lemma over class
/// variables at the call's type arguments, proved once by the ordinary conversion (so trust is unchanged) under the
/// universe hypothesis and its arguments' membership in their types. Anything that doesn't fit (a type argument with
/// a local variable, a list that doesn't reduce to a constructor, an equation the conversion can't prove) falls back
/// to the ordinary step. TENET_LIST_EQ_OFF turns it off.
/// </summary>
public sealed partial class Model
{
    private static readonly bool ListEqOff = System.Environment.GetEnvironmentVariable("TENET_LIST_EQ_OFF") is not null;

    /// <summary>Equations whose proof was refused once: not tried again in this run.</summary>
    private readonly HashSet<string> _listEqFailed = new();

    /// <summary>The functions covered: how many type arguments each takes, and the positions of the lists it recurses on.</summary>
    private static (int Types, int[] Recs)? ListEqShape(string f) => f switch
    {
        "List.foldr" => (2, new[] { 4 }),
        "List.map" => (2, new[] { 3 }),
        "List.zipWith" or "List.zipWithAll" => (3, new[] { 4, 5 }),
        _ => null,
    };

    /// <summary>One step of f args by f's recursion equation, with ( ph -> ⟦f args⟧ = ⟦next⟧ ), or null.</summary>
    private (Expr, Proof)? ListEqStep(PCtx c, Const k, List<Expr> args)
    {
        if (ListEqOff || k.Levels.Length != 0)
        {
            return null;
        }
        string f = BaseName(k.Name);
        if (ListEqShape(f) is not { } sh || args.Count != sh.Recs[^1] + 1)
        {
            return null;
        }
        (int nTypes, int[] recs) = sh;
        for (int i = 0; i < nTypes; i++)
        {
            if (args[i].HasFVar)
            {
                return null;
            }
        }
        try
        {
            var shaped = new List<Expr>(args);
            Proof cur = _d.Refl(c.Ph, TrIn(c, t.MkApp(k, args)));
            var parts = new List<(Expr H, Expr T)?>();
            foreach (int i in recs)
            {
                if (ToListCtor(c, shaped[i]) is not (Expr ctor, Proof pc, var ht))
                {
                    return null;
                }
                if (!ReferenceEquals(ctor, shaped[i]))
                {
                    cur = _d.Trans(cur, ArgCong(c, k, shaped, i, pc));
                    shaped[i] = ctor;
                }
                parts.Add(ht);
            }
            string shape = string.Join("_", parts.Select(p => p is null ? "nil" : "cons"));
            if (f == "List.zipWithAll" && shape != "cons_cons")
            {
                return null;   // its other equations map a λ over the rest: left to the ordinary step, once per list
            }
            Expr[] tys = shaped.Take(nTypes).ToArray();
            if (ListEqTypes(k, shaped, nTypes, recs, parts) is not (Expr[] varTypes, Expr result))
            {
                return null;
            }
            var vars = new List<Expr>();
            for (int i = nTypes; i < recs[0]; i++)
            {
                vars.Add(shaped[i]);
            }
            foreach (var p in parts)
            {
                if (p is { } q)
                {
                    vars.Add(q.H);
                    vars.Add(q.T);
                }
            }
            if (ListEqLemma(k, f, shape, tys, varTypes, result) is not string label)
            {
                return null;
            }
            Expr next = ListEqSide(k, f, shape, tys, varTypes, result, vars.ToArray(), rhs: true);
            Proof inst = CiteListEq(c, label, vars, varTypes);
            if (Lhs(inst) != Rhs(cur))
            {
                inst = _d.Trans(AlphaTo(c, Rhs(cur), Lhs(inst)), inst);
            }
            Debug($"ListEqStep {f} {shape}");
            return (next, Reconcile(c, _d.Trans(cur, inst), next));
        }
        catch (Refused e)
        {
            Debug($"ListEqStep {f}: {e.Message}");
            return null;
        }
    }

    /// <summary>x in constructor form: ( ph -> ⟦x⟧ = ⟦List.nil A⟧ ) or ( ph -> ⟦x⟧ = ⟦List.cons A H T⟧ ), or null.</summary>
    private (Expr Ctor, Proof P, (Expr H, Expr T)? Parts)? ToListCtor(PCtx c, Expr x)
    {
        (Expr w, Proof pw) = WhnfFull(c, x);
        if (Ops.Spine(w, out List<Expr> a) is not Const { Levels.Length: 0 } hk)
        {
            return null;
        }
        return (BaseName(hk.Name), a.Count) switch
        {
            ("List.nil", 1) => (w, pw, null),
            ("List.cons", 3) => (w, pw, (a[1], a[2])),
            _ => null,
        };
    }

    /// <summary>
    /// The types of the equation's variables, in order (the arguments between the type arguments and the first list,
    /// then the head and tail of each list that is a cons), and f's result type, all at the call's type arguments.
    /// Null when one of them isn't closed.
    /// </summary>
    private (Expr[] VarTypes, Expr Result)? ListEqTypes(Const k, List<Expr> args, int nTypes, int[] recs, List<(Expr H, Expr T)?> parts)
    {
        if (env.Find(k.Name) is not ConstInfo ci)
        {
            return null;
        }
        Expr ty = ci.Type;
        var doms = new Expr[args.Count];
        for (int i = 0; i < args.Count; i++)
        {
            if (ty is not Binder { IsPi: true } b)
            {
                return null;
            }
            doms[i] = b.Domain;
            ty = _ops.Instantiate(b.Body, [args[i]]);
        }
        var types = new List<Expr>();
        for (int i = nTypes; i < recs[0]; i++)
        {
            types.Add(doms[i]);
        }
        for (int j = 0; j < recs.Length; j++)
        {
            if (parts[j] is null)
            {
                continue;
            }
            Expr listTy = doms[recs[j]];
            if (Ops.Spine(listTy, out List<Expr> la) is not Const { Levels.Length: 0 } lk || BaseName(lk.Name) != "List" || la.Count != 1)
            {
                return null;
            }
            types.Add(la[0]);
            types.Add(listTy);
        }
        if (types.Any(x => x.HasFVar || x.LooseBVarRange != 0) || ty.HasFVar || ty.LooseBVarRange != 0)
        {
            return null;
        }
        return (types.ToArray(), ty);
    }

    /// <summary>The instance of a constructor of List or Option at the level its type T (List X or Option X) is at.</summary>
    private Expr CtorAt(Expr type, string ctor)
    {
        if (Ops.Spine(type, out _) is not Const { Levels.Length: 0 } tk)
        {
            throw new Refused($"{ctor}: not an instance of its type: {type}");
        }
        return tk.Name is StrName { Value: ['{', ..] } inst ? t.Const(t.Str(t.Of(ctor), inst.Value), []) : t.Const(t.Of(ctor), []);
    }

    /// <summary>One side of f's equation for this shape, at these type arguments and variables.</summary>
    private Expr ListEqSide(Const k, string f, string shape, Expr[] tys, Expr[] varTypes, Expr result, Expr[] v, bool rhs)
    {
        Expr Elem(Expr listTy) => Ops.Spine(listTy, out List<Expr> a) is Const && a.Count == 1 ? a[0] : throw new Refused($"not a List: {listTy}");
        Expr Nil(Expr listTy) => t.App(CtorAt(listTy, "List.nil"), Elem(listTy));
        Expr Cons(Expr listTy, Expr h, Expr tl) => t.MkApp(CtorAt(listTy, "List.cons"), [Elem(listTy), h, tl]);
        switch (f)
        {
            case "List.foldr":
                {
                    // foldr α β F b l: variables F b, then a l at a cons.
                    Expr F = v[0], b = v[1];
                    if (shape == "nil")
                    {
                        return rhs ? b : t.MkApp(k, [tys[0], tys[1], F, b, Nil(ListTypeOf(k, tys))]);
                    }
                    Expr a = v[2], l = v[3];
                    return rhs ? t.MkApp(F, [a, t.MkApp(k, [tys[0], tys[1], F, b, l])])
                        : t.MkApp(k, [tys[0], tys[1], F, b, Cons(varTypes[3], a, l)]);
                }
            case "List.map":
                {
                    Expr F = v[0];
                    if (shape == "nil")
                    {
                        return rhs ? Nil(result) : t.MkApp(k, [tys[0], tys[1], F, Nil(ListTypeOf(k, tys))]);
                    }
                    Expr a = v[1], l = v[2];
                    return rhs ? Cons(result, t.App(F, a), t.MkApp(k, [tys[0], tys[1], F, l]))
                        : t.MkApp(k, [tys[0], tys[1], F, Cons(varTypes[2], a, l)]);
                }
            case "List.zipWith" or "List.zipWithAll":
                {
                    // zipWith α β γ F xs ys: variables F, then a as at a cons xs, then b bs at a cons ys.
                    Expr F = v[0];
                    int i = 1;
                    bool consX = shape.StartsWith("cons", StringComparison.Ordinal), consY = shape.EndsWith("cons", StringComparison.Ordinal);
                    // Each list that is a cons: its head, its tail and the tail's type.
                    (Expr H, Expr T, Expr Ty)? x = null, y = null;
                    if (consX)
                    {
                        x = (v[i], v[i + 1], varTypes[i + 1]);
                        i += 2;
                    }
                    if (consY)
                    {
                        y = (v[i], v[i + 1], varTypes[i + 1]);
                    }
                    if (!rhs)
                    {
                        (Expr xsTy, Expr ysTy) = ListTypesOf2(k, tys);
                        Expr xs = x is { } x0 ? Cons(x0.Ty, x0.H, x0.T) : Nil(xsTy);
                        Expr ys = y is { } y0 ? Cons(y0.Ty, y0.H, y0.T) : Nil(ysTy);
                        return t.MkApp(k, [tys[0], tys[1], tys[2], F, xs, ys]);
                    }
                    if (x is not { } xc || y is not { } yc)
                    {
                        if (f == "List.zipWithAll")
                        {
                            throw new Refused($"no equation for {f} at {shape}");
                        }
                        return Nil(result);
                    }
                    Expr head = f == "List.zipWith" ? t.MkApp(F, [xc.H, yc.H])
                        : t.MkApp(F, [t.MkApp(CtorAt(OptionTypeOf(k, tys, 0), "Option.some"), [tys[0], xc.H]),
                            t.MkApp(CtorAt(OptionTypeOf(k, tys, 1), "Option.some"), [tys[1], yc.H])]);
                    return Cons(result, head, t.MkApp(k, [tys[0], tys[1], tys[2], F, xc.T, yc.T]));
                }
            default:
                throw new Refused($"no equation for {f} at {shape}");
        }
    }

    /// <summary>The Pi domains of k's type at the type arguments, the value arguments left as they are (none depend on them).</summary>
    private Expr[] DomainsAt(Const k, Expr[] tys)
    {
        Expr ty = (env.Find(k.Name) ?? throw new Refused($"no {k.Name}")).Type;
        var doms = new List<Expr>();
        int i = 0;
        while (ty is Binder { IsPi: true } b)
        {
            doms.Add(b.Domain);
            // Past the type arguments, the bound variables are values no later domain mentions: any closed term will do.
            ty = _ops.Instantiate(b.Body, [i < tys.Length ? tys[i] : b.Domain]);
            i++;
        }
        return doms.ToArray();
    }

    /// <summary>The type of the list foldr and map recurse on, List α.</summary>
    private Expr ListTypeOf(Const k, Expr[] tys) => DomainsAt(k, tys)[^1];

    private (Expr, Expr) ListTypesOf2(Const k, Expr[] tys)
    {
        Expr[] d = DomainsAt(k, tys);
        return (d[^2], d[^1]);
    }

    /// <summary>zipWithAll's Option α (which 0) or Option β (1): the domains of its function argument.</summary>
    private Expr OptionTypeOf(Const k, Expr[] tys, int which)
    {
        Expr fTy = DomainsAt(k, tys)[3];
        if (fTy is not Binder { IsPi: true } p1 || p1.Body is not Binder { IsPi: true } p2)
        {
            throw new Refused($"not a function of two arguments: {fTy}");
        }
        return which == 0 ? p1.Domain : p2.Domain;
    }

    /// <summary>A short stable name for the type arguments' text, for the lemma's label.</summary>
    private static string ListEqKey(string text)
    {
        byte[] h = System.Security.Cryptography.SHA256.HashData(System.Text.Encoding.UTF8.GetBytes(text));
        return Convert.ToHexString(h, 0, 5).ToLowerInvariant();
    }

    /// <summary>The text of a closed type as the equation's lemma states its hypotheses: in a fresh context.</summary>
    private string ListEqTypeText(Expr type) => TrIn(new PCtx { Ph = UHyp }, type);

    /// <summary>
    /// The lemma for f's equation at this shape and these type arguments,
    /// |- ( ( ( U e. … /\ A e. T1 ) /\ B e. T2 ) … -> L = R ), proved by the ordinary conversion the first time it is
    /// asked for. Null while it is being proved, or when its proof was refused (the ordinary path then runs).
    /// </summary>
    private string? ListEqLemma(Const k, string f, string shape, Expr[] tys, Expr[] varTypes, Expr result)
    {
        string key = string.Join(" ; ", tys.Select(ListEqTypeText));
        string label = $"lean-eqn-{f}-{shape}-{ListEqKey(key)}";
        if (pr.Database.Statements.ContainsKey(label))
        {
            return label;
        }
        if (_listEqFailed.Contains(label) || !_natEqInProgress.Add(label))
        {
            return null;
        }
        try
        {
            var c0 = new PCtx { Ph = UHyp };
            int n = varTypes.Length;
            var vars = new Expr[n];
            var texts = new string[n];
            for (int i = 0; i < n; i++)
            {
                ulong id = ulong.MaxValue - 64 - (ulong)i;
                texts[i] = TrIn(c0, varTypes[i]);
                c0.Ph = $"( {c0.Ph} /\\ {ClassVars[i]} e. {texts[i]} )";
                vars[i] = t.FVar(id);
                c0.Vars[id] = ClassVars[i];
                c0.Types[id] = varTypes[i];
            }
            for (int i = 0; i < n; i++)
            {
                ulong id = ulong.MaxValue - 64 - (ulong)i;
                c0.Mems[id] = (Hyp(c0.Ph, $"{ClassVars[i]} e. {texts[i]}") ?? throw new Refused("no membership"), texts[i]);
            }
            Expr lhs = ListEqSide(k, f, shape, tys, varTypes, result, vars, rhs: false);
            Expr rhs = ListEqSide(k, f, shape, tys, varTypes, result, vars, rhs: true);
            Proof p = Conv(c0, lhs, rhs);
            EmitLemma(label, $"{f}'s recursion equation ({shape}) at the type arguments {string.Join(", ", tys.Select(x => $"{x}"))}, proved once by the ordinary conversion and cited where the conversion unfolds {f}.", p);
            return label;
        }
        catch (Refused e)
        {
            Debug($"ListEqLemma {label}: {e.Message}");
            _listEqFailed.Add(label);
            return null;
        }
        finally
        {
            _natEqInProgress.Remove(label);
        }
    }

    /// <summary>( ph -> L = R ) at these arguments: the lemma instantiated, its hypotheses discharged.</summary>
    private Proof CiteListEq(PCtx c, string label, List<Expr> vars, Expr[] varTypes)
    {
        var sub = new Dictionary<string, string> { ["U"] = "U" };
        Proof hyps = Hyp(c.Ph, UHyp) ?? throw new Refused($"no {UHyp}");
        for (int i = 0; i < vars.Count; i++)
        {
            sub[ClassVars[i]] = TrIn(c, vars[i]);
            hyps = _d.Jca(hyps, Check(c, vars[i], varTypes[i], ListEqTypeText(varTypes[i])));
        }
        return _d.Syl(hyps, pr.Apply(label, sub));
    }
}
