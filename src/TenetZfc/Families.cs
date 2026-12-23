using TenetZfc.Metamath;
using Proof = (System.Collections.Generic.List<string> Proof, TenetZfc.Metamath.Expr Proves);

namespace TenetZfc;

/// <summary>
/// Type families in the lowered tower (docs/milestone4.md, "Where reflection is needed", case 2). A constant that takes
/// a family of types y : α → Type and forms ( X_ s e. x ( y ` s ) ), as funext, PSigma and WellFounded.Nat.fix do, has no
/// typing lemma there: for an arbitrary family that product is in no level, and the lemma would be false. Its uses are
/// at particular families, whose products are bounded (<see cref="FamilyBound"/>). So such a constant is typed where it is
/// applied: its value with the arguments substituted, instead of a lemma for all of them. A constant whose own statement
/// is for every family stays refused.
/// </summary>
public sealed partial class Model
{
    /// <summary>A constant with no typing lemma in the lowered tower, because one of its products or unions has no bound.</summary>
    private sealed class Unbounded(Name n, string why) : Refused($"{n} has no typing lemma in a weak universe: {why}");

    /// <summary>The number of times a bound was asked for and not found: a refusal after one more is put down to it.</summary>
    private int _noBounds;

    private readonly Dictionary<Name, string> _unbounded = new(ReferenceEqualityComparer.Instance);

    private Refused NoBound(string why)
    {
        _noBounds++;
        return new Refused(why);
    }

    /// <summary>
    /// ( c.Ph -> ⟦k args⟧ e. T ) for a constant without a typing lemma, by its value at these arguments: δ, then β on the
    /// Lean side, so that a family given as λ s, Nat leaves Nat in the types that follow.
    /// </summary>
    private Typed AtArguments(PCtx c, Expr e, Const k, List<Expr> args)
    {
        ConstInfo ci = env.Find(k.Name)!;
        Debug($"typing {k.Name} at its {args.Count} arguments");
        if (BaseName(k.Name) == "funext")
        {
            return FunextAt(c, ci, k, args);
        }
        if (ci.Kind is ConstKind.Definition or ConstKind.Theorem or ConstKind.Opaque && (ci.Value ?? ci.OpaqueValue) is Expr v)
        {
            Expr reduct = _ops.BetaAll(t.MkApp(_ops.InstantiateLevels(v, ci.LevelParams, k.Levels), args));
            Typed m = MemOf(c, reduct);
            string text = TrIn(c, e);
            if (text == "(/)")
            {
                return m;   // a proof: its value's text is (/) too
            }
            string rt = pr.Render(pr.Parse("wff", _d.Split(m.P.Proves).X.Split(' '))!.Children[0]);
            Proof eq = Conv(c, e, reduct);
            eq = _d.Trans(AlphaTo(c, text, Lhs(eq)), _d.Trans(eq, AlphaTo(c, Rhs(eq), rt)));
            return m with { P = pr.Apply("eqeltrd", S(("ph", c.Ph), ("A", text), ("B", rt), ("C", m.Ty)), eq, m.P) };
        }
        if (ci.Kind == ConstKind.Inductive && args.Count == ci.NumParams + ci.NumIndices)
        {
            return SortMem(c, e);   // the type itself: UnivMem unfolds it at its arguments (UnboundedValue)
        }
        throw new Refused($"{_unbounded.GetValueOrDefault(k.Name, "no bound")} (a {ci.Kind.ToString().ToLowerInvariant()}, {k.Name}, at {args.Count} arguments)");
    }

    /// <summary>funext at a particular family and two particular functions: ( ∀ x, f x = g x ) → f = g holds in the model.</summary>
    private Typed FunextAt(PCtx c, ConstInfo ci, Const k, List<Expr> args)
    {
        if (args.Count < 4)
        {
            throw new Refused($"{k.Name} at {args.Count} arguments, in a weak universe");
        }
        Expr ty = _ops.InstantiateLevels(ci.Type, ci.LevelParams, k.Levels);
        foreach (Expr a in args.Take(4))
        {
            ty = _ops.Instantiate(((Binder)ty).Body, [a]);
        }
        ty = _ops.BetaAll(ty);   // a family λ s, Nat applied: the two functions' type is ( Nat ^m Nat ), as it is elsewhere
        Proof p = IntroPiProp(c, ty, FunextHolds);
        var m = new Typed(p, TrIn(c, ty), ty);
        Expr f = t.MkApp(k, args.Take(4).ToList());
        foreach (Expr a in args.Skip(4))
        {
            m = ApplyArg(c, m, f, a);
            f = t.App(f, a);
        }
        return m;
    }

    /// <summary>( d.Ph -> x = its constant's value at the arguments ), for a text x = ( ( lean.c ` U ) ` a1 ) … .</summary>
    private Proof UnboundedValue(PCtx d, Name head, List<string> cargs)
    {
        Define(head);
        (Proof eq, _, _) = Unfold(d.Ph, Token(head)!, cargs, (i, dom) =>
            TryHyp(d, $"{cargs[i]} e. {dom}") ?? HypAlpha(d, cargs[i], dom) ?? TextMem(d, cargs[i], dom));
        return eq;
    }

    private readonly Dictionary<(string Ph, string X, string G), (Proof? P, Refused? Why, bool NoBound)> _memOnce = new();

    /// <summary>
    /// ( d.Ph -> x e. g ) by prove, asked once for each context and statement, refusals too. Without a typing lemma a type is
    /// unfolded wherever it is met, and bounding its components asks for the same memberships again inside each unfolding:
    /// Nat.land's termination proof (PSigma Nat (λ _, Nat) in every hypothesis) didn't end.
    /// </summary>
    private Proof Once(PCtx d, string x, string g, Func<PCtx, string, string, Proof> prove)
    {
        var key = (d.Ph, x, g);
        if (_memOnce.TryGetValue(key, out var known))
        {
            if (known.P is Proof p)
            {
                return p;
            }
            if (known.NoBound)
            {
                _noBounds++;
            }
            throw known.Why!;
        }
        if (_memOnce.Count > 100_000)
        {
            _memOnce.Clear();
        }
        int noBounds = _noBounds;
        try
        {
            Proof p = prove(d, x, g);
            _memOnce[key] = (p, null, false);
            return p;
        }
        catch (Refused e) when (!e.Message.Contains("needs itself", StringComparison.Ordinal))
        {
            _memOnce[key] = (null, e, _noBounds > noBounds);
            throw;
        }
    }

    private readonly HashSet<string> _closedBusy = [];

    /// <summary>
    /// ( d.Ph -> x e. g ) for a type x = ( ( lean.c ` U ) ` a1 ) … whose constant has no lemma for every family, when x has no
    /// variable but U and the ones it binds: a lemma of its own (lean-ty-at-…), proved once and cited. Null if it can't be.
    /// </summary>
    private Proof? ClosedMem(PCtx d, Name head, string x, string g)
    {
        string[] toks = x.Split(' ');
        for (int i = 0; i < toks.Length; i++)
        {
            if (toks[i] != "U" && pr.Database.FloatOf(toks[i]) is { } f
                && (f.Expr.Type != "setvar" || !x.Contains($" {toks[i]} e. ", StringComparison.Ordinal)))
            {
                return null;
            }
        }
        // Named by its text, so that a library's lemma and a run's own are the same one or have different labels.
        string hash = Convert.ToHexString(System.Security.Cryptography.SHA256.HashData(System.Text.Encoding.UTF8.GetBytes($"{x} e. {g}")))[..12].ToLowerInvariant();
        string label = $"lean-ty-at-{LabelPart($"{head}")}-{hash}";
        if (!pr.Database.Statements.ContainsKey(label))
        {
            if (d.Ph == UHyp || !_closedBusy.Add(label))
            {
                return null;   // this is the proof of the lemma
            }
            try
            {
                EmitLemma(label, $"{head} at particular arguments is in this level of the tower.", UnivMem(new PCtx { Ph = UHyp }, x, g));
            }
            catch (Refused e)
            {
                Debug($"ClosedMem {label}: {e.Message}");
                return null;
            }
            finally
            {
                _closedBusy.Remove(label);
            }
        }
        return _d.Syl(Hyp(d.Ph, UHyp) ?? throw new Refused($"no {UHyp}"), Cite(label));
    }

    private static bool Mentions(string text, IReadOnlySet<string> vars) => text.Split(' ').Any(vars.Contains);

    /// <summary>
    /// A set S free of the variables <paramref name="avoid"/> with ( e.Ph -> body C_ S ), by the shape of body: a map or
    /// product by the pairs it is made of, ~P ( D X. C ), each part bounded in turn; a proposition by 2o; a union of
    /// tuples by the product of its components' sets; a type applied to arguments by what it unfolds to.
    /// </summary>
    private (string, Proof) SetBound(PCtx e, string body, IReadOnlySet<string> avoid, int depth = 0)
    {
        if (!Mentions(body, avoid))
        {
            return (body, pr.Apply("ssidd", S(("ph", e.Ph), ("A", body))));
        }
        if (depth > 24)
        {
            throw NoBound($"no bound yet for {body}: too deep");
        }
        SyntaxTree n = pr.Parse("class", body.Split(' '))!;
        (string, Proof) Equal(Proof eq)
        {
            (string s, Proof sub) = SetBound(e, Rhs(eq), avoid, depth + 1);
            return (s, pr.Apply("eqsstrd", S(("ph", e.Ph), ("A", body), ("B", Rhs(eq)), ("C", s)), eq, sub));
        }
        // ( body C_ ~P ( D X. C ) ) with D C_ sd and C C_ sc, to ( body C_ ~P ( sd X. sc ) ).
        (string, Proof) Pairs(string dom, string cod, string sc, Proof codSub, Proof inPairs)
        {
            (string sd, Proof domSub) = SetBound(e, dom, avoid, depth + 1);
            Proof prod = _d.Syl(_d.Jca(domSub, codSub), pr.Apply("xpss12", S(("A", dom), ("B", sd), ("C", cod), ("D", sc))));
            Proof pw = pr.Apply("sspwd", S(("ph", e.Ph), ("A", $"( {dom} X. {cod} )"), ("B", $"( {sd} X. {sc} )")), prod);
            string bound = $"~P ( {sd} X. {sc} )";
            return (bound, pr.Apply("sstrd", S(("ph", e.Ph), ("A", body), ("B", $"~P ( {dom} X. {cod} )"), ("C", bound)), inPairs, pw));
        }
        if (n.Rule.Label == "cif" || ConstApp(body) is not null || n.Rule.Label == "cfv" && FnType(e, pr.Render(n.Children[1])) is not null)
        {
            try
            {
                Proof onel = pr.Apply("ax-mp", S(("ph", "2o e. On"), ("ps", $"( {body} e. 2o -> {body} C_ 2o )")), pr.Apply("2on", S()),
                    pr.Apply("onelss", S(("A", "2o"), ("B", body))));
                return ("2o", _d.Syl(PropIn2o(e, body), onel));
            }
            catch (Refused)
            {
            }
        }
        switch (n.Rule.Label)
        {
            case "co" when pr.Render(n.Children[2]) == "^m":
                {
                    string cod = pr.Render(n.Children[0]), dom = pr.Render(n.Children[1]);
                    (string sc, Proof codSub) = SetBound(e, cod, avoid, depth + 1);
                    return Pairs(dom, cod, sc, codSub, _d.Lift(e.Ph, pr.Apply("mapsspw", S(("A", cod), ("B", dom)))));
                }
            case "cixp":
                {
                    string w = pr.Render(n.Children[0]), dom = pr.Render(n.Children[1]), inner = pr.Render(n.Children[2]);
                    if (e.Ph.Split(' ').Contains(w))
                    {
                        string w2 = FreshFor(e.Ph, body, string.Join(' ', avoid));
                        return Equal(AlphaIn(e.Ph, body, $"X_ {w2} e. {dom} {SubstFree(inner, w, w2)}"));
                    }
                    PCtx f = EnterText(e, w, dom);
                    (string sc, Proof sub) = SetBound(f, inner, new HashSet<string>(avoid) { w }, depth + 1);
                    Proof isSet = pr.Apply("ssexd", S(("ph", f.Ph), ("A", inner), ("B", sc), ("C", "_V")), Exists(f.Ph, sc), sub);
                    Proof all = pr.Apply("ralrimiva", S(("ph", e.Ph), ("ps", $"{inner} e. _V"), ("x", w), ("A", dom)), isSet);
                    string iun = $"U_ {w} e. {dom} {inner}", map = $"( {sc} ^m {dom} )";
                    Proof toMap = _d.Syl(all, pr.Apply("ixpssmapg", S(("x", w), ("A", dom), ("B", inner), ("V", "_V"))));
                    Proof iunSub = pr.Apply("iunssd", S(("ph", e.Ph), ("x", w), ("A", dom), ("B", inner), ("C", sc)), sub);
                    Proof mapSub = _d.Syl(_d.Jca(Exists(e.Ph, sc), iunSub), pr.Apply("mapss", S(("B", sc), ("V", "_V"), ("A", iun), ("C", dom))));
                    Proof inMap = pr.Apply("sstrd", S(("ph", e.Ph), ("A", body), ("B", $"( {iun} ^m {dom} )"), ("C", map)), toMap, mapSub);
                    Proof inPairs = pr.Apply("sstrd", S(("ph", e.Ph), ("A", body), ("B", map), ("C", $"~P ( {dom} X. {sc} )")), inMap,
                        _d.Lift(e.Ph, pr.Apply("mapsspw", S(("A", sc), ("B", dom)))));
                    return Pairs(dom, sc, sc, pr.Apply("ssidd", S(("ph", e.Ph), ("A", sc))), inPairs);
                }
            case "cun":
                {
                    string a = pr.Render(n.Children[0]), b = pr.Render(n.Children[1]);
                    (string sa, Proof pa) = SetBound(e, a, avoid, depth + 1);
                    (string sb, Proof pb) = SetBound(e, b, avoid, depth + 1);
                    return ($"( {sa} u. {sb} )", _d.Syl(_d.Jca(pa, pb), pr.Apply("unss12", S(("A", a), ("B", sa), ("C", b), ("D", sb)))));
                }
            case "csn" or "ciun":
                {
                    (string s, Proof sub) = SubsetBound(e, body, props: true, avoid);
                    return !Mentions(s, avoid) ? (s, sub) : throw NoBound($"no bound for {body} free of {string.Join(", ", avoid)}");
                }
        }
        if (BetaHead(e, body) is (Proof beta, _))
        {
            return Equal(beta);
        }
        if (ConstApp(body) is (Name head, List<string> cargs) && cargs.Count > 0 && env.Find(head) is { Kind: ConstKind.Definition or ConstKind.Inductive })
        {
            return Equal(UnboundedValue(e, head, cargs));
        }
        throw NoBound($"no bound yet for the union body {body} in a weak universe (milestone 4: an indexed union needs reflection)");
    }
}
