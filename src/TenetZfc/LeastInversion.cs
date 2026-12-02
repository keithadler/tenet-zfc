using TenetZfc.Metamath;
using Proof = (System.Collections.Generic.List<string> Proof, TenetZfc.Metamath.Expr Proves);

namespace TenetZfc;

/// <summary>
/// #48 step 2: the least set L = ( lean.I.-least ` P ) is a fixed point of its step. The step at a set is the set and
/// what the constructors add over it, ( lean.I.-step ` &lt;. P , s &gt;. ) = ( s u. parts ( s ) ) (StepAt), so "closed"
/// means parts ( s ) C_ s. Three facts, each by the texts' shapes:
/// - monotone: a C_ b gives parts ( a ) C_ parts ( b ) (MonoParts): the set occurs only positively, in the premises
///   that are proof fields' domains;
/// - L is closed: for each closed y, parts ( L ) C_ parts ( y ) C_ y, so parts ( L ) is in the intersection (ssintab);
/// - the inversion, L C_ parts ( L ): parts ( L ) is closed (by monotonicity from parts ( L ) C_ L), and L is in every
///   closed set (LeastIn). Every member of L was added by a constructor whose premises hold over L.
/// </summary>
public sealed partial class Model
{
    /// <summary>
    /// lean-least-inv-I: |- ( ( U e. … /\ A e. _V ) -> ( lean.I.-least ` A ) C_ parts ( ( lean.I.-least ` A ) ) ), the
    /// least set's inversion, for the inductive whose step token is steptok. Emitted once.
    /// </summary>
    public string LeastInversionLemma(Name ind)
    {
        string tok = Token(ind) ?? throw new Refused($"{ind}: no token");
        string label = $"lean-least-inv-{LabelOf(ind)}";
        if (Has(label))
        {
            return label;
        }
        Define(ind);
        EnsureTowerLemmas();   // lean-prop, which the premises' carrying cites
        string steptok = tok + ".-step", ltok = tok + ".-least";
        if (!_values.ContainsKey(steptok) || !_values.ContainsKey(ltok))
        {
            throw new Refused($"{ind} isn't a least fixed point in the model (no {steptok})");
        }
        const string p = "A";
        string ph = $"( {UHyp} /\\ {p} e. _V )";
        string least = $"( {ltok} ` {p} )";
        Proof leastSet = LeastIsSet(ph, ltok, p);
        // Sethood the step's projections need (1st of <. P , set >. wants the set to be a set): recorded for Exists.
        _known[(ph, least)] = leastSet;

        // L is closed: parts ( L ) C_ L.
        (Proof eqL, string partsL) = StepAt(ph, steptok, p, least, "");
        Proof partsLSubL = PartsOfLeastIn(ph, steptok, ltok, p, least, partsL, leastSet);
        _known[(ph, partsL)] = pr.Apply("ssexd", S(("ph", ph), ("A", partsL), ("B", least), ("C", "_V")), leastSet, partsLSubL);
        // parts ( L ) is closed: parts ( parts ( L ) ) C_ parts ( L ), from parts ( L ) C_ L.
        (Proof eqPP, string partsPP) = StepAt(ph, steptok, p, partsL, least);
        Proof mono = MonoParts(ph, partsPP, partsL, partsL, least, partsLSubL);   // parts ( parts L ) C_ parts ( L )
        Proof un = pr.Apply("unssd", S(("ph", ph), ("A", partsL), ("B", partsPP), ("C", partsL)), pr.Apply("ssidd", S(("ph", ph), ("A", partsL))), mono);
        Proof closedPP = pr.Apply("eqsstrd", S(("ph", ph), ("A", Lhs(eqPP)), ("B", Rhs(eqPP)), ("C", partsL)), eqPP, un);
        Proof inv = LeastIn(ph, ltok, p, partsL, closedPP);
        EmitLemma(label, $"The least set of {ind} is contained in what its constructors add over it (#48 step 2: the inversion).", inv);
        return label;
    }

    /// <summary>( ph -> ( lean.I.-least ` P ) e. _V ): its intersection is a set (LeastInterIsSet).</summary>
    private Proof LeastIsSet(string ph, string ltok, string p)
    {
        var (eq, _, _, ab) = LeastAsInter(ph, ltok, p);
        Proof interSet = LeastInterIsSet(ph, $"|^| {ab}") ?? throw new Refused($"{ltok}: no closed set");
        return pr.Apply("eqeltrd", S(("ph", ph), ("A", Lhs(eq)), ("B", Rhs(eq)), ("C", "_V")), eq, interSet);
    }

    /// <summary>
    /// ( ph -> parts ( L ) C_ L ): for every closed y, L C_ y (intss1), so parts ( L ) C_ parts ( y ) (MonoParts), which
    /// is in the step at y (ssun2), which is in y; so parts ( L ) is in the intersection (ssintab), which is L.
    /// </summary>
    private Proof PartsOfLeastIn(string ph, string steptok, string ltok, string p, string least, string partsL, Proof leastSet)
    {
        var (eqL, y, closed, abY) = LeastAsInter(ph, ltok, p, partsL);
        string ctx = $"( {ph} /\\ {closed} )";
        Proof closedH = Hyp(ctx, closed)!.Value;
        Proof yIn = _d.Syl(closedH, Bi2(pr.Apply("abid", S(("x", y), ("ph", closed)))));
        Proof interSub = _d.Syl(yIn, pr.Apply("intss1", S(("A", y), ("B", abY))));
        Proof leastSub = pr.Apply("eqsstrd", S(("ph", ctx), ("A", least), ("B", $"|^| {abY}"), ("C", y)), Weaken(eqL, closed), interSub);
        (Proof eqY, string partsY) = StepAt(ctx, steptok, p, y, partsL);
        Proof mono = MonoParts(ctx, partsL, partsY, least, y, leastSub);
        Proof inStep = _d.Lift(ctx, pr.Apply("ssun2", S(("A", partsY), ("B", y))));
        Proof partsYInStep = pr.Apply("sseqtrrd", S(("ph", ctx), ("A", partsY), ("B", Rhs(eqY)), ("C", Lhs(eqY))), inStep, eqY);
        Proof partsYInY = pr.Apply("sstrd", S(("ph", ctx), ("A", partsY), ("B", Lhs(eqY)), ("C", y)), partsYInStep, closedH);
        Proof each = pr.Apply("sstrd", S(("ph", ctx), ("A", partsL), ("B", partsY), ("C", y)), mono, partsYInY);
        Proof imp = pr.Apply("ex", S(("ph", ph), ("ps", closed), ("ch", $"{partsL} C_ {y}")), each);
        Proof all = pr.Apply("alrimiv", S(("ph", ph), ("ps", $"( {closed} -> {partsL} C_ {y} )"), ("x", y)), imp);
        Proof inInter = pr.Apply("sylibr", S(("ph", ph), ("ps", $"A. {y} ( {closed} -> {partsL} C_ {y} )"), ("ch", $"{partsL} C_ |^| {abY}")), all,
            pr.Apply("ssintab", S(("A", partsL), ("x", y), ("ph", closed))));
        return pr.Apply("sseqtrrd", S(("ph", ph), ("A", partsL), ("B", $"|^| {abY}"), ("C", least)), inInter, eqL);
    }

    /// <summary>
    /// ( ctx -> pa C_ pb ), pa and pb the step's parts at sets sa and sb (same shape), given ( ctx -> sa C_ sb ): union by
    /// union (unss12), indexed union by indexed union (ss2iun for the bodies, iunss1 for the domains), and at the leaves
    /// the same tuple. A data field's domain is the same on both sides; a proof field's is a premise over the set, in 2o,
    /// carried from sa to sb (OverSets) and so contained (PropSub).
    /// </summary>
    private Proof MonoParts(string ctx, string pa, string pb, string sa, string sb, Proof sub)
    {
        if (pa == pb)
        {
            return pr.Apply("ssidd", S(("ph", ctx), ("A", pa)));
        }
        SyntaxTree an = pr.Parse("class", pa.Split(' '))!, bn = pr.Parse("class", pb.Split(' '))!;
        if (an.Rule.Label != bn.Rule.Label)
        {
            throw new Refused($"the step's parts differ in shape at two sets: {pa}  and  {pb}");
        }
        string A(int i) => pr.Render(an.Children[i]);
        string B(int i) => pr.Render(bn.Children[i]);
        switch (an.Rule.Label)
        {
            case "cun":
                {
                    Proof l = MonoParts(ctx, A(0), B(0), sa, sb, sub), r = MonoParts(ctx, A(1), B(1), sa, sb, sub);
                    return _d.Syl(_d.Jca(l, r), pr.Apply("unss12", S(("A", A(0)), ("B", B(0)), ("C", A(1)), ("D", B(1)))));
                }
            case "ciun":
                {
                    string v = A(0), da = A(1), db = B(1), ba = A(2), bb = B(2);
                    if (B(0) != v || ctx.Split(' ').Contains(v))
                    {
                        // Same letter on both sides, out of the context: rename both apart (cbviunv, through AlphaIn).
                        string v2 = FreshFor(ctx, pa, pb, sa, sb);
                        string pa2 = $"U_ {v2} e. {da} {SubstFree(ba, v, v2)}", pb2 = $"U_ {v2} e. {db} {SubstFree(bb, B(0), v2)}";
                        Proof mid = MonoParts(ctx, pa2, pb2, sa, sb, sub);
                        return pr.Apply("sstrd", S(("ph", ctx), ("A", pa), ("B", pb2), ("C", pb)),
                            pr.Apply("eqsstrd", S(("ph", ctx), ("A", pa), ("B", pa2), ("C", pb2)), AlphaIn(ctx, pa, pa2), mid), Eq2Sub(ctx, pb2, pb, AlphaIn(ctx, pb2, pb)));
                    }
                    // The bodies, over da: ss2iun.
                    string ctx2 = $"( {ctx} /\\ {v} e. {da} )";
                    Proof bodies = MonoParts(ctx2, ba, SubstFree(bb, v, v), sa, sb, Weaken(sub, $"{v} e. {da}"));
                    Proof allB = pr.Apply("ralrimiva", S(("ph", ctx), ("ps", $"{ba} C_ {bb}"), ("x", v), ("A", da)), bodies);
                    Proof step1 = _d.Syl(allB, pr.Apply("ss2iun", S(("x", v), ("A", da), ("B", ba), ("C", bb))));
                    // The domains: iunss1.
                    Proof doms = da == db ? pr.Apply("ssidd", S(("ph", ctx), ("A", da))) : PropSub(ctx, da, db, sa, sb, sub);
                    Proof step2 = _d.Syl(doms, pr.Apply("iunss1", S(("A", da), ("B", db), ("x", v), ("C", bb))));
                    return pr.Apply("sstrd", S(("ph", ctx), ("A", pa), ("B", $"U_ {v} e. {da} {bb}"), ("C", pb)), step1, step2);
                }
            case "csn":
                if (A(0) == B(0))
                {
                    return pr.Apply("ssidd", S(("ph", ctx), ("A", pa)));
                }
                return Eq2Sub(ctx, pa, pb, AlphaIn(ctx, pa, pb));
        }
        return Eq2Sub(ctx, pa, pb, AlphaIn(ctx, pa, pb));
    }

    /// <summary>( ctx -> a C_ b ) from ( ctx -> a = b ).</summary>
    private Proof Eq2Sub(string ctx, string a, string b, Proof eq) =>
        pr.Apply("eqsstrd", S(("ph", ctx), ("A", a), ("B", b), ("C", b)), eq, pr.Apply("ssidd", S(("ph", ctx), ("A", b))));

    /// <summary>
    /// ( ctx -> pa C_ pb ) for two propositions of the model (members of 2o), the same premise over sets sa C_ sb: from
    /// ( (/) e. pa -> (/) e. pb ) (OverSets), since a member of a proposition is (/) (lean-pf0).
    /// </summary>
    private Proof PropSub(string ctx, string pa, string pb, string sa, string sb, Proof sub)
    {
        EnsurePf0();
        var c = new PCtx { Ph = ctx };
        Proof paIn2o = PropIn2o(c, pa);
        Proof imp = OverSets(ctx, pa, pb, sa, sb, sub);   // ( ctx -> ( (/) e. pa -> (/) e. pb ) )
        string z = FreshFor(ctx, pa, pb, sa, sb);
        string ctx2 = $"( {ctx} /\\ {z} e. {pa} )";
        Proof zIn = Hyp(ctx2, $"{z} e. {pa}")!.Value;
        Proof zIs0 = _d.Syl(_d.Jca(Weaken(paIn2o, $"{z} e. {pa}"), zIn), pr.Apply("lean-pf0", S(("A", pa), ("B", z))));
        Proof zeroIn = pr.Apply("eqeltrrd", S(("ph", ctx2), ("A", z), ("B", "(/)"), ("C", pa)), zIs0, zIn);
        Proof zeroInB = pr.Apply("mpd", S(("ph", ctx2), ("ps", $"(/) e. {pa}"), ("ch", $"(/) e. {pb}")), zeroIn, Weaken(imp, $"{z} e. {pa}"));
        Proof zInB = pr.Apply("mpbird", S(("ph", ctx2), ("ps", $"{z} e. {pb}"), ("ch", $"(/) e. {pb}")), zeroInB,
            pr.Apply("eleq1d", S(("ph", ctx2), ("A", z), ("B", "(/)"), ("C", pb)), zIs0));
        Proof each = pr.Apply("ex", S(("ph", ctx), ("ps", $"{z} e. {pa}"), ("ch", $"{z} e. {pb}")), zInB);
        return pr.Apply("ssrdv", S(("ph", ctx), ("x", z), ("A", pa), ("B", pb)), each);
    }

    /// <summary>
    /// ( ctx -> ( (/) e. a -> (/) e. b ) ), a a premise over the set sa and b the same over sb (both through the step's
    /// family ( w e. _V |-> if ( &lt;. w , … &gt;. e. s , 1o , (/) ) )), given ( ctx -> sa C_ sb ). As OverClosed, with
    /// the family on both sides.
    /// </summary>
    private Proof OverSets(string ctx, string a, string b, string sa, string sb, Proof sub)
    {
        if (a == b)
        {
            return pr.Apply("idd", S(("ph", ctx), ("ps", $"(/) e. {a}")));
        }
        // The step reads its parameters and the set through its packed argument: evaluate those projections, anywhere
        // in the text (binders' domains included), on both sides first.
        if ((Simp(ctx, a) ?? Projections(ctx, a)) is Proof ea && Rhs(ea) != a)
        {
            return Then(ctx, Holds(ctx, ea), OverSets(ctx, Rhs(ea), b, sa, sb, sub));
        }
        if ((Simp(ctx, b) ?? Projections(ctx, b)) is Proof eb && Rhs(eb) != b)
        {
            return Then(ctx, OverSets(ctx, a, Rhs(eb), sa, sb, sub), Holds(ctx, _d.Symm(eb)));
        }
        SyntaxTree an = pr.Parse("class", a.Split(' '))!, bn = pr.Parse("class", b.Split(' '))!;
        if (an.Rule.Label == "cif" && bn.Rule.Label == "cif" && an.Children[0].Rule.Label == "wral" && bn.Children[0].Rule.Label == "wral")
        {
            SyntaxTree ra = an.Children[0], rb = bn.Children[0];
            string x = pr.Render(ra.Children[1]), dom = pr.Render(ra.Children[2]), pa = pr.Render(ra.Children[0]), pb = pr.Render(rb.Children[0]);
            string xb = pr.Render(rb.Children[1]);
            if (ctx.Split(' ').Contains(x) || xb != x)
            {
                string x2 = FreshFor(ctx, a, b, sa, sb);
                string a2 = $"if ( A. {x2} e. {SubstFree(dom, x, x2)} {SubstFree(pa, x, x2)} , 1o , (/) )";
                string b2 = $"if ( A. {x2} e. {SubstFree(pr.Render(rb.Children[2]), xb, x2)} {SubstFree(pb, xb, x2)} , 1o , (/) )";
                Proof mid = OverSets(ctx, a2, b2, sa, sb, sub);
                return Then(ctx, Then(ctx, Holds(ctx, AlphaIn(ctx, a, a2)), mid), Holds(ctx, AlphaIn(ctx, b2, b)));
            }
            if (pr.Render(rb.Children[2]) != dom || !pa.StartsWith("(/) e. ", StringComparison.Ordinal) || !pb.StartsWith("(/) e. ", StringComparison.Ordinal))
            {
                throw new Refused($"a premise's binders differ over two sets: {a}  and  {b}");
            }
            string ctx2 = $"( {ctx} /\\ {x} e. {dom} )";
            Proof inner = OverSets(ctx2, pa[7..], pb[7..], sa, sb, Weaken(sub, $"{x} e. {dom}"));
            Proof ral = pr.Apply("ralimdva", S(("ph", ctx), ("x", x), ("A", dom), ("ps", pa), ("ch", pb)), inner);
            string alla = pr.Render(ra), allb = pr.Render(rb);
            return pr.Apply("3imtr4g", S(("ph", ctx), ("ps", alla), ("ch", allb), ("th", $"(/) e. {a}"), ("ta", $"(/) e. {b}")), ral,
                ApplyId("lean-prop", S(("ph", alla))), ApplyId("lean-prop", S(("ph", allb))));
        }
        // The leaf: the family at an index over sa against the same over sb.
        if (LeafIf(ctx, a) is (Proof eqA, string ifA) && LeafIf(ctx, b) is (Proof eqB, string ifB))
        {
            SyntaxTree ln = pr.Parse("class", ifA.Split(' '))!, yn = pr.Parse("class", ifB.Split(' '))!;
            if (ln.Rule.Label != "cif" || yn.Rule.Label != "cif")
            {
                throw new Refused($"a premise's leaf doesn't unfold to a proposition: {ifA}  and  {ifB}");
            }
            string inA = pr.Render(ln.Children[0]), inB = pr.Render(yn.Children[0]);
            SyntaxTree ia = pr.Parse("wff", inA.Split(' '))!, ib = pr.Parse("wff", inB.Split(' '))!;
            if (ia.Rule.Label != "wcel" || ib.Rule.Label != "wcel" || pr.Render(ia.Children[0]) != pr.Render(ib.Children[0]))
            {
                throw new Refused($"a premise's leaf reads {inA} over one set and {inB} over the other");
            }
            string idx = pr.Render(ia.Children[0]), setA = pr.Render(ia.Children[1]), setB = pr.Render(ib.Children[1]);
            // The sets the leaves read, up to the names of their bound variables (the step renames them apart).
            Proof subAB = sub;
            if (setA != sa)
            {
                subAB = pr.Apply("eqsstrd", S(("ph", ctx), ("A", setA), ("B", sa), ("C", sb)), AlphaIn(ctx, setA, sa), subAB);
            }
            if (setB != sb)
            {
                subAB = pr.Apply("sstrd", S(("ph", ctx), ("A", setA), ("B", sb), ("C", setB)), subAB, Eq2Sub(ctx, sb, setB, AlphaIn(ctx, sb, setB)));
            }
            Proof inc = pr.Apply("sseld", S(("ph", ctx), ("A", setA), ("B", setB), ("C", idx)), subAB);
            Proof biA = pr.Apply("bitrdi", S(("ph", ctx), ("ps", $"(/) e. {a}"), ("ch", $"(/) e. {ifA}"), ("th", inA)),
                pr.Apply("eleq2d", S(("ph", ctx), ("A", a), ("B", ifA), ("C", "(/)")), eqA), ApplyId("lean-prop", S(("ph", inA))));
            Proof biB = pr.Apply("bitrdi", S(("ph", ctx), ("ps", $"(/) e. {b}"), ("ch", $"(/) e. {ifB}"), ("th", inB)),
                pr.Apply("eleq2d", S(("ph", ctx), ("A", b), ("B", ifB), ("C", "(/)")), eqB), ApplyId("lean-prop", S(("ph", inB))));
            return pr.Apply("3imtr4d", S(("ph", ctx), ("ps", inA), ("ch", inB), ("th", $"(/) e. {a}"), ("ta", $"(/) e. {b}")), inc, biA, biB);
        }
        throw new Refused($"can't carry a premise from one set to a larger one: {a}  to  {b}");
    }

    /// <summary>
    /// ( ctx -> x = if ( idx e. S , 1o , (/) ) ) for a premise's leaf: the step's family at an index (BetaHead), or the
    /// proposition itself applied, ⟦I params idx⟧, unfolded. Null when x is neither.
    /// </summary>
    private (Proof Eq, string To)? LeafIf(string ctx, string x)
    {
        var cx = new PCtx { Ph = ctx };
        if (BetaHead(cx, x) is (Proof eq, string to))
        {
            return (eq, to);
        }
        if (ConstApp(x) is (Name head, List<string> cargs) && Token(head) is string tok && _values.ContainsKey(tok + ".-least"))
        {
            (Proof eqA, _, _) = Unfold(ctx, tok, cargs, (i, dm) => TryHyp(cx, $"{cargs[i]} e. {dm}") ?? HypAlpha(cx, cargs[i], dm) ?? TextMem(cx, cargs[i], dm));
            return (eqA, Rhs(eqA));
        }
        return null;
    }
}
