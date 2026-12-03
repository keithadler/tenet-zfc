using TenetZfc.Metamath;
using Proof = (System.Collections.Generic.List<string> Proof, TenetZfc.Metamath.Expr Proves);

namespace TenetZfc;

/// <summary>
/// Theorems about a least fixed point taken as an intersection (Model.Least.cs: Acc, and any proposition with a
/// premise that is a function into it): ⟦I params indices⟧ = if ( &lt;. indices &gt;. e. L , 1o , (/) ) with
/// L = ( lean.I.-least ` P ) = |^| { y | ( lean.I.-step ` &lt;. P , y &gt;. ) C_ y }.
///
/// A constructor holds because its index tuple is in every closed set y: the premises, which hold over L, hold
/// over y (L C_ y, and L occurs only positively in them), so the tuple is in the step at y, which is in y.
/// </summary>
public sealed partial class Model
{
    /// <summary>For the condition tuple e. ( lean.I.-least ` P ): the tuple, the least set's token and P.</summary>
    private (string Member, string LeastTok, string P)? IntLeastCond(string cond)
    {
        SyntaxTree c = pr.Parse("wff", cond.Split(' '))!;
        if (c.Rule.Label != "wcel" || c.Children[1].Rule.Label != "cfv")
        {
            return null;
        }
        string tok = pr.Render(c.Children[1].Children[1]);
        return tok.EndsWith(".-least", StringComparison.Ordinal) ? (pr.Render(c.Children[0]), tok, pr.Render(c.Children[1].Children[0])) : null;
    }

    /// <summary>
    /// ( ph -> ( lean.I.-step ` &lt;. P , set &gt;. ) = ( set u. parts ) ): the step at a set, its packed argument's
    /// projections evaluated. Returns the equation and the parts the step adds.
    /// </summary>
    /// <param name="renameFromAvoid">Also rename the step's binders apart from avoid's letters (not only new letters
    /// chosen outside them): for a context that mentions texts with binders of their own (#48 step 3's R).</param>
    private (Proof Eq, string Parts) StepAt(string ph, string steptok, string p, string set, string avoid, bool renameFromAvoid = false)
    {
        Proof eqStep = UnfoldRaw(ph, steptok, $"<. {p} , {set} >.");
        var free = Conjuncts(ph).Select(c => c.Split(' ')[0]).Where(v => SetVarSet.Contains(v)).ToHashSet();
        free.UnionWith(set.Split(' ').Where(v => SetVarSet.Contains(v)));
        if (renameFromAvoid)
        {
            free.UnionWith(avoid.Split(' ').Where(v => SetVarSet.Contains(v)));
        }
        string r0 = Rhs(eqStep), r1 = RenameApart(r0, free, ph, avoid);
        if (r1 != r0)
        {
            eqStep = _d.Trans(eqStep, AlphaIn(ph, r0, r1));
            // The set's copies inside <. P , set >. may have had their bound variables renamed too: what is known of the
            // set's sethood holds of them (the step's projections need it; #48 step 2, the step at parts ( L )).
            if (_known.TryGetValue((ph, set), out Proof setIn))
            {
                foreach (string copy in PairSeconds(pr.Parse("class", r1.Split(' '))!, p).Where(c => c != set).Distinct().ToList())
                {
                    try
                    {
                        _known[(ph, copy)] = pr.Apply("eqeltrd", S(("ph", ph), ("A", copy), ("B", set), ("C", "_V")), AlphaIn(ph, copy, set), setIn);
                    }
                    catch (Refused)
                    {
                    }
                }
            }
        }
        // The packed argument's projections, ( 1st ` <. P , X >. ) and ( 2nd ` <. P , X >. ), everywhere in the text,
        // binders' domains included, wherever P and X are known to be sets (op1stg, op2ndg, by congruence).
        foreach (string x in PairSeconds(pr.Parse("class", Rhs(eqStep).Split(' '))!, p).Distinct().ToList())
        {
            Proof? pIn = Hyp(ph, $"{p} e. _V") ?? TryExists(ph, p);
            Proof? xIn = _known.TryGetValue((ph, x), out Proof kx) ? kx : TryExists(ph, x);
            if (pIn is not Proof pi || xIn is not Proof xi)
            {
                continue;
            }
            foreach ((string proj, string label, string value) in new[] { ("1st", "op1stg", p), ("2nd", "op2ndg", x) })
            {
                string term = $" ( {proj} ` <. {p} , {x} >. ) ";
                string text = $" {Rhs(eqStep)} ";
                if (!text.Contains(term, StringComparison.Ordinal))
                {
                    continue;
                }
                Proof e1 = _d.Syl(_d.Jca(pi, xi), pr.Apply(label, S(("A", p), ("B", x), ("V", "_V"), ("W", "_V"))));
                string ctxText = text.Replace(term, " Z ", StringComparison.Ordinal).Trim();
                eqStep = _d.Trans(eqStep, _d.Congruence("class", ctxText, "Z", e1));
            }
        }
        if (Simp(ph, Rhs(eqStep)) is Proof sp)
        {
            eqStep = _d.Trans(eqStep, sp);
        }
        SyntaxTree un = pr.Parse("class", Rhs(eqStep).Split(' '))!;
        if (un.Rule.Label != "cun")
        {
            throw new Refused($"{steptok} at {set} came out as {Rhs(eqStep)}");
        }
        string left = pr.Render(un.Children[0]), parts = pr.Render(un.Children[1]);
        if (left != set)
        {
            // The set was substituted with its bound variables renamed apart: the same set, up to those names.
            eqStep = _d.Trans(eqStep, pr.Apply("uneq1d", S(("ph", ph), ("A", left), ("B", set), ("C", parts)), AlphaIn(ph, left, set)));
        }
        return (eqStep, parts);
    }

    /// <summary>( ph -> x e. _V ), or null when the translator can't show it.</summary>
    private Proof? TryExists(string ph, string x)
    {
        try
        {
            return Exists(ph, x);
        }
        catch (Refused)
        {
            return null;
        }
    }

    /// <summary>The second components of every pair &lt;. p , X &gt;. in a class's syntax tree.</summary>
    private IEnumerable<string> PairSeconds(SyntaxTree n, string p)
    {
        if (n.Rule.Label == "cop" && pr.Render(n.Children[0]) == p)
        {
            yield return pr.Render(n.Children[1]);
        }
        foreach (SyntaxTree k in n.Children)
        {
            foreach (string s in PairSeconds(k, p))
            {
                yield return s;
            }
        }
    }

    /// <summary>
    /// ( ph -> |^| { r | ( lean.I.-step ` &lt;. P , r &gt;. ) C_ r } e. _V ), or null when x isn't such an intersection.
    /// A closed set exists: the step's parts with every union over a domain that reads r dropped, which is the set of
    /// all index tuples the constructors could make. The step adds nothing to it, so the class of closed sets is
    /// inhabited (elabg, ne0i) and its intersection is a set (intex).
    /// </summary>
    private Proof? LeastInterIsSet(string ph, string x)
    {
        SyntaxTree n = pr.Parse("class", x.Split(' '))!;
        if (n.Rule.Label != "cint" || n.Children[0].Rule.Label != "cab")
        {
            return null;
        }
        string abText = pr.Render(n.Children[0]);
        string r = Part(abText, "x"), closed = Part(abText, "ph");
        SyntaxTree cn = pr.Parse("wff", closed.Split(' '))!;
        if (cn.Rule.Label != "wss" || pr.Render(cn.Children[1]) != r || cn.Children[0].Rule.Label != "cfv")
        {
            return null;
        }
        string steptok = pr.Render(cn.Children[0].Children[1]);
        SyntaxTree arg = cn.Children[0].Children[0];
        if (!steptok.EndsWith(".-step", StringComparison.Ordinal) || arg.Rule.Label != "cop" || pr.Render(arg.Children[1]) != r)
        {
            return null;
        }
        string p = pr.Render(arg.Children[0]);
        if (ph.Split(' ').Contains(r) || p.Split(' ').Contains(r))
        {
            throw new Refused($"the least set's bound variable {r} occurs in its context");
        }
        // The parts at r, as a text: which unions read r.
        string partsR = StepAt(ph, steptok, p, r, x).Parts;
        var dropped = new List<bool>();
        string all = AllTuples(partsR, r, dropped);
        if (all.Split(' ').Contains(r))
        {
            throw new Refused($"a constructor's tuple depends on the set it is added to: {partsR}");
        }
        (Proof eqAll, string partsAll) = StepAt(ph, steptok, p, all, x);
        // The same set under the names the step's parts use at it: the parts, with the same unions dropped.
        string allHere = DropUnions(partsAll, new Queue<bool>(dropped));
        Proof partsSub = pr.Apply("sseqtrd", S(("ph", ph), ("A", partsAll), ("B", allHere), ("C", all)), PartsInAll(ph, partsAll, allHere), AlphaIn(ph, allHere, all));
        Proof un = pr.Apply("unssd", S(("ph", ph), ("A", all), ("B", partsAll), ("C", all)), pr.Apply("ssidd", S(("ph", ph), ("A", all))), partsSub);
        string stepAll = Lhs(eqAll), closedAll = $"{stepAll} C_ {all}";
        Proof isClosed = pr.Apply("eqsstrd", S(("ph", ph), ("A", stepAll), ("B", Rhs(eqAll)), ("C", all)), eqAll, un);
        Proof hyp = _d.Congruence("wff", Subst(closed, r, "Z"), "Z", pr.Apply("id", S(("ph", $"{r} = {all}"))));
        Proof bi = _d.Syl(Exists(ph, all), pr.Apply("elabg", S(("x", r), ("A", all), ("V", "_V"), ("ph", closed), ("ps", closedAll)), hyp));
        Proof inAb = pr.Apply("mpbird", S(("ph", ph), ("ps", $"{all} e. {abText}"), ("ch", closedAll)), isClosed, bi);
        Proof ne = _d.Syl(inAb, pr.Apply("ne0i", S(("A", abText), ("B", all))));
        return _d.Syl(ne, Bi1(pr.Apply("intex", S(("A", abText)))));
    }

    /// <summary>
    /// The step's parts with every union over a domain that reads r dropped: all the tuples the constructors could
    /// make. <paramref name="dropped"/> records, union by union in order, which were.
    /// </summary>
    private string AllTuples(string parts, string r, List<bool> dropped)
    {
        SyntaxTree n = pr.Parse("class", parts.Split(' '))!;
        switch (n.Rule.Label)
        {
            case "cun":
                {
                    string l = AllTuples(pr.Render(n.Children[0]), r, dropped);
                    return $"( {l} u. {AllTuples(pr.Render(n.Children[1]), r, dropped)} )";
                }
            case "ciun":
                {
                    string v = pr.Render(n.Children[0]), dom = pr.Render(n.Children[1]);
                    bool drop = dom.Split(' ').Contains(r);
                    dropped.Add(drop);
                    string body = AllTuples(pr.Render(n.Children[2]), r, dropped);
                    if (drop && body.Split(' ').Contains(v))
                    {
                        throw new Refused($"a constructor's tuple names a field whose type depends on the set it is added to: {parts}");
                    }
                    return drop ? body : $"U_ {v} e. {dom} {body}";
                }
            default:
                return parts;
        }
    }

    /// <summary>The parts with the unions <see cref="AllTuples"/> dropped, dropped again: same shape, these parts' own names.</summary>
    private string DropUnions(string parts, Queue<bool> dropped)
    {
        SyntaxTree n = pr.Parse("class", parts.Split(' '))!;
        switch (n.Rule.Label)
        {
            case "cun":
                {
                    string l = DropUnions(pr.Render(n.Children[0]), dropped);
                    return $"( {l} u. {DropUnions(pr.Render(n.Children[1]), dropped)} )";
                }
            case "ciun":
                {
                    bool drop = dropped.Dequeue();
                    string body = DropUnions(pr.Render(n.Children[2]), dropped);
                    return drop ? body : $"U_ {pr.Render(n.Children[0])} e. {pr.Render(n.Children[1])} {body}";
                }
            default:
                return parts;
        }
    }

    /// <summary>( ph -> parts C_ target ), parts the step's at the set of all tuples and target that set, level by level.</summary>
    private Proof PartsInAll(string ph, string parts, string target)
    {
        if (parts == target)
        {
            return pr.Apply("ssidd", S(("ph", ph), ("A", parts)));
        }
        SyntaxTree n = pr.Parse("class", parts.Split(' '))!, tn = pr.Parse("class", target.Split(' '))!;
        if (n.Rule.Label == "cun" && tn.Rule.Label == "cun")
        {
            Proof l = PartsInAll(ph, pr.Render(n.Children[0]), pr.Render(tn.Children[0])), rr = PartsInAll(ph, pr.Render(n.Children[1]), pr.Render(tn.Children[1]));
            return _d.Syl(_d.Jca(l, rr), pr.Apply("unss12", S(("A", pr.Render(n.Children[0])), ("B", pr.Render(tn.Children[0])), ("C", pr.Render(n.Children[1])), ("D", pr.Render(tn.Children[1])))));
        }
        if (n.Rule.Label != "ciun")
        {
            throw new Refused($"the step's part {parts} isn't in the set of all tuples as {target}");
        }
        string v = pr.Render(n.Children[0]), dom = pr.Render(n.Children[1]), body = pr.Render(n.Children[2]);
        if (ph.Split(' ').Contains(v))
        {
            // A hypothesis's domain binds the same letter (a recursor's arguments, #48 step 5): rename the union's
            // variable apart (cbviunv, through AlphaIn), here and in the target's matching union.
            string v2 = FreshFor(ph, parts, target);
            string parts2 = $"U_ {v2} e. {dom} {SubstFree(body, v, v2)}";
            string target2 = target;
            if (tn.Rule.Label == "ciun" && pr.Render(tn.Children[0]) == v && pr.Render(tn.Children[1]) == dom)
            {
                target2 = $"U_ {v2} e. {dom} {SubstFree(pr.Render(tn.Children[2]), v, v2)}";
            }
            Proof inner = PartsInAll(ph, parts2, target2);
            Proof left = pr.Apply("eqsstrd", S(("ph", ph), ("A", parts), ("B", parts2), ("C", target2)), AlphaIn(ph, parts, parts2), inner);
            return target2 == target ? left
                : pr.Apply("sseqtrd", S(("ph", ph), ("A", parts), ("B", target2), ("C", target)), left, AlphaIn(ph, target2, target));
        }
        string ph2 = $"( {ph} /\\ {v} e. {dom} )";
        if (tn.Rule.Label == "ciun" && pr.Render(tn.Children[0]) == v && pr.Render(tn.Children[1]) == dom)
        {
            // The same union on both sides: body by body (ss2iun).
            string tbody = pr.Render(tn.Children[2]);
            Proof each = pr.Apply("ralrimiva", S(("ph", ph), ("ps", $"{body} C_ {tbody}"), ("x", v), ("A", dom)), PartsInAll(ph2, body, tbody));
            return _d.Syl(each, pr.Apply("ss2iun", S(("x", v), ("A", dom), ("B", body), ("C", tbody))));
        }
        // A union the set of all tuples doesn't have (its domain read the set): every member's body is in the target.
        Proof every = pr.Apply("ralrimiva", S(("ph", ph), ("ps", $"{body} C_ {target}"), ("x", v), ("A", dom)), PartsInAll(ph2, body, target));
        return _d.Syl(every, Bi2(pr.Apply("iunss", S(("x", v), ("A", dom), ("B", body), ("C", target)))));
    }

    /// <summary>
    /// ( d.Ph -> member e. ( lean.I.-least ` P ) ) for constructor j of I, its proof fields' facts given: the tuple is
    /// in every closed set (elintabg).
    /// </summary>
    private Proof HoldsLeastCtor(PCtx d, ConstInfo ind, int j, string cond, List<Proof> proofFacts)
    {
        var (member, ltok, p) = IntLeastCond(cond)!.Value;
        string tok = Token(ind.Name)!, steptok = tok + ".-step";
        string least = $"( {ltok} ` {p} )";
        ConstInfo ctor = env.Find(ind.Ctors[j])!;
        var texts = d.Vars.Values.ToHashSet();
        var fieldTexts = d.Binders.TakeLast(ctor.NumFields).Select(v => texts.Contains(v) ? v : "(/)").ToList();
        EnsureTowerLemmas();

        // L = |^| { y | closed ( y ) }, with y a letter the context doesn't have.
        Proof eqL = UnfoldRaw(d.Ph, ltok, p);
        string inter0 = Rhs(eqL);
        SyntaxTree ab = pr.Parse("class", Part(inter0, "A").Split(' '))!;
        if (pr.Parse("class", inter0.Split(' '))!.Rule.Label != "cint" || ab.Rule.Label != "cab")
        {
            throw new Refused($"{ind.Name}'s least set came out as {inter0}");
        }
        string y0 = Part(Part(inter0, "A"), "x"), closed0 = Part(Part(inter0, "A"), "ph");
        string y = FirstVar(x => !(d.Ph + " " + member + " " + p + " " + closed0).Split(' ').Contains(x));
        string closed = Subst(closed0, y0, y), abY = $"{{ {y} | {closed} }}", inter = $"|^| {abY}";
        Proof renAb = pr.Apply("cbvabv", S(("x", y0), ("y", y), ("ph", closed0), ("ps", closed)),
            _d.Congruence("wff", Subst(closed0, y0, "Z"), "Z", pr.Apply("id", S(("ph", $"{y0} = {y}")))));
        Proof eqInter = pr.Apply("inteqi", S(("A", Part(inter0, "A")), ("B", abY)), renAb);
        Proof eqL2 = _d.Trans(eqL, _d.Lift(d.Ph, eqInter));   // ( d.Ph -> L = |^| { y | closed } )

        // Under the context and closed ( y ): the tuple is in the step at y, so in y.
        string ctx = $"( {d.Ph} /\\ {closed} )";
        Proof closedH = Hyp(ctx, closed)!.Value;
        Proof yIn = _d.Syl(closedH, Bi2(pr.Apply("abid", S(("x", y), ("ph", closed)))));
        Proof interSub = _d.Syl(yIn, pr.Apply("intss1", S(("A", y), ("B", abY))));
        Proof leastSub = pr.Apply("eqsstrd", S(("ph", ctx), ("A", least), ("B", inter), ("C", y)), Weaken(eqL2, closed), interSub);

        (Proof eqStep, string parts) = StepAt(ctx, steptok, p, y, member);
        string un = Rhs(eqStep);
        Proof Pick(int kk, string h)
        {
            if (Hyp(ctx, h) is Proof hp)
            {
                return hp;
            }
            if (h.StartsWith("(/) e. ", StringComparison.Ordinal))
            {
                // A proof field: its proposition holds over L by the context, so over y.
                foreach (Proof f in proofFacts)
                {
                    string have = _d.Split(f.Proves).X;
                    Proof here = _d.Syl(Restrict(ctx, d.Ph), f);
                    if (have == h)
                    {
                        return here;
                    }
                    try
                    {
                        Proof imp = OverClosed(ctx, have[7..], h[7..], tok, least, y, leastSub);
                        return pr.Apply("mpd", S(("ph", ctx), ("ps", have), ("ch", h)), here, imp);
                    }
                    catch (Refused e)
                    {
                        Debug($"HoldsLeastCtor: {e.Message}");
                    }
                }
            }
            return TextMem(new PCtx { Ph = ctx }, h.Split(" e. ", 2)[0], h.Split(" e. ", 2)[1]);
        }
        Proof inParts = MemberUnion(ctx, member, parts, ind.Ctors.Length, j, fieldTexts, Pick);
        Proof inUn = _d.Syl(inParts, pr.Apply("elun2", S(("A", member), ("B", parts), ("C", y))));
        Proof inStep = pr.Apply("eleqtrrd", S(("ph", ctx), ("A", member), ("B", un), ("C", Lhs(eqStep))), inUn, eqStep);
        Proof inY = pr.Apply("sseldd", S(("ph", ctx), ("A", Lhs(eqStep)), ("B", y), ("C", member)), closedH, inStep);

        // For every y: closed ( y ) -> tuple e. y; so the tuple is in the intersection, which is L.
        Proof imp1 = pr.Apply("ex", S(("ph", d.Ph), ("ps", closed), ("ch", $"{member} e. {y}")), inY);
        Proof all = pr.Apply("alrimiv", S(("ph", d.Ph), ("ps", $"( {closed} -> {member} e. {y} )"), ("x", y)), imp1);
        Proof bi = _d.Syl(Exists(d.Ph, member), pr.Apply("elintabg", S(("A", member), ("V", "_V"), ("x", y), ("ph", closed))));
        Proof inInter = pr.Apply("mpbird", S(("ph", d.Ph), ("ps", $"{member} e. {inter}"), ("ch", $"A. {y} ( {closed} -> {member} e. {y} )")), all, bi);
        return pr.Apply("eleqtrrd", S(("ph", d.Ph), ("A", member), ("B", inter), ("C", least)), inInter, eqL2);
    }

    /// <summary>
    /// ( ctx -> ( (/) e. a -> (/) e. b ) ), where a is a premise over the least set L (through ⟦I …⟧) and b the same
    /// premise over a closed set y (through the step's family ( w e. _V |-> if ( &lt;. w , … &gt;. e. y , 1o , (/) ) )),
    /// given ( ctx -> L C_ y ). L occurs only positively: under quantifiers over domains that don't mention it.
    /// </summary>
    private Proof OverClosed(string ctx, string a, string b, string tok, string least, string y, Proof leastSub)
    {
        if (a == b)
        {
            return pr.Apply("idd", S(("ph", ctx), ("ps", $"(/) e. {a}")));
        }
        // The step reads its parameters and the set through its packed argument: evaluate those projections first.
        if (Projections(ctx, b) is Proof evaluated)
        {
            Proof rest = OverClosed(ctx, a, Rhs(evaluated), tok, least, y, leastSub);
            return Then(ctx, rest, Holds(ctx, _d.Symm(evaluated)));
        }
        SyntaxTree an = pr.Parse("class", a.Split(' '))!, bn = pr.Parse("class", b.Split(' '))!;
        if (an.Rule.Label == "cif" && bn.Rule.Label == "cif" && an.Children[0].Rule.Label == "wral" && bn.Children[0].Rule.Label == "wral")
        {
            SyntaxTree ra = an.Children[0], rb = bn.Children[0];
            string x = pr.Render(ra.Children[1]), dom = pr.Render(ra.Children[2]), pa = pr.Render(ra.Children[0]), pb = pr.Render(rb.Children[0]);
            string xb = pr.Render(rb.Children[1]);
            if (ctx.Split(' ').Contains(x) || xb != x)
            {
                // ralimdva needs the bound variable out of the context (a hypothesis may bind the same letter), and the
                // same letter on both sides: rename both to a fresh one.
                string x2 = FreshFor(ctx, a, b, least, y);
                string a2 = $"if ( A. {x2} e. {SubstFree(dom, x, x2)} {SubstFree(pa, x, x2)} , 1o , (/) )";
                string b2 = $"if ( A. {x2} e. {SubstFree(pr.Render(rb.Children[2]), xb, x2)} {SubstFree(pb, xb, x2)} , 1o , (/) )";
                Proof mid = OverClosed(ctx, a2, b2, tok, least, y, leastSub);
                return Then(ctx, Then(ctx, Holds(ctx, AlphaIn(ctx, a, a2)), mid), Holds(ctx, AlphaIn(ctx, b2, b)));
            }
            if (pr.Render(rb.Children[2]) != dom || !pa.StartsWith("(/) e. ", StringComparison.Ordinal) || !pb.StartsWith("(/) e. ", StringComparison.Ordinal))
            {
                throw new Refused($"a premise's binders differ over the least set and a closed set: {a}  and  {b}");
            }
            string ctx2 = $"( {ctx} /\\ {x} e. {dom} )";
            Proof inner = OverClosed(ctx2, pa[7..], pb[7..], tok, least, y, Weaken(leastSub, $"{x} e. {dom}"));
            Proof ral = pr.Apply("ralimdva", S(("ph", ctx), ("x", x), ("A", dom), ("ps", pa), ("ch", pb)), inner);
            string alla = pr.Render(ra), allb = pr.Render(rb);
            return pr.Apply("3imtr4g", S(("ph", ctx), ("ps", alla), ("ch", allb), ("th", $"(/) e. {a}"), ("ta", $"(/) e. {b}")), ral,
                ApplyId("lean-prop", S(("ph", alla))), ApplyId("lean-prop", S(("ph", allb))));
        }
        // The leaf: ⟦I params idx⟧ against the family at idx.
        if (ConstApp(a) is (Name head, List<string> cargs) && Token(head) == tok && BetaHead(new PCtx { Ph = ctx }, b) is (Proof eqB, string ifY))
        {
            var cx = new PCtx { Ph = ctx };
            (Proof eqA, _, _) = Unfold(ctx, tok, cargs, (i, dm) => TryHyp(cx, $"{cargs[i]} e. {dm}") ?? HypAlpha(cx, cargs[i], dm) ?? TextMem(cx, cargs[i], dm));
            string ifL = Rhs(eqA);
            SyntaxTree ln = pr.Parse("class", ifL.Split(' '))!, yn = pr.Parse("class", ifY.Split(' '))!;
            if (ln.Rule.Label != "cif" || yn.Rule.Label != "cif")
            {
                throw new Refused($"a premise's leaf doesn't unfold to a proposition: {ifL}  and  {ifY}");
            }
            string inL = pr.Render(ln.Children[0]), inY = pr.Render(yn.Children[0]);
            if (IntLeastCond(inL) is not (string idx, _, _) || $"{idx} e. {least}" != inL || inY != $"{idx} e. {y}")
            {
                throw new Refused($"a premise's leaf reads {inL} over the least set and {inY} over a closed set");
            }
            Proof sub = pr.Apply("sseld", S(("ph", ctx), ("A", least), ("B", y), ("C", idx)), leastSub);
            Proof biA = pr.Apply("bitrdi", S(("ph", ctx), ("ps", $"(/) e. {a}"), ("ch", $"(/) e. {ifL}"), ("th", inL)),
                pr.Apply("eleq2d", S(("ph", ctx), ("A", a), ("B", ifL), ("C", "(/)")), eqA), ApplyId("lean-prop", S(("ph", inL))));
            Proof biB = pr.Apply("bitrdi", S(("ph", ctx), ("ps", $"(/) e. {b}"), ("ch", $"(/) e. {ifY}"), ("th", inY)),
                pr.Apply("eleq2d", S(("ph", ctx), ("A", b), ("B", ifY), ("C", "(/)")), eqB), ApplyId("lean-prop", S(("ph", inY))));
            return pr.Apply("3imtr4d", S(("ph", ctx), ("ps", inL), ("ch", inY), ("th", $"(/) e. {a}"), ("ta", $"(/) e. {b}")), sub, biA, biB);
        }
        throw new Refused($"can't carry a premise from the least set to a closed set: {a}  to  {b}");
    }

    /// <summary>
    /// ( ph -> ( lean.I.-step ` &lt;. P , set &gt;. ) C_ set ): the set is closed under the step, given a proof that every
    /// tuple the step adds over it is in it. <paramref name="tupleIn"/> gets the context extended by the binders of the
    /// part the tuple comes from (a data field's v e. D, a proof field's t e. ⟦premise over the set⟧) and the tuple.
    /// </summary>
    private Proof ClosedUnderStep(string ph, string steptok, string p, string set, string avoid, Func<PCtx, string, Proof> tupleIn)
    {
        (Proof eqStep, string parts) = StepAt(ph, steptok, p, set, avoid);
        string e = FreshFor(ph, parts, set, avoid, p);
        Proof each = MemberOfParts(ph, parts, set, e, tupleIn);
        Proof partsSub = pr.Apply("ssrdv", S(("ph", ph), ("x", e), ("A", parts), ("B", set)), each);
        Proof un = pr.Apply("unssd", S(("ph", ph), ("A", set), ("B", parts), ("C", set)), pr.Apply("ssidd", S(("ph", ph), ("A", set))), partsSub);
        return pr.Apply("eqsstrd", S(("ph", ph), ("A", Lhs(eqStep)), ("B", Rhs(eqStep)), ("C", set)), eqStep, un);
    }

    /// <summary>( ctx -> ( e e. parts -> e e. set ) ), union by union down to each constructor's tuple.</summary>
    private Proof MemberOfParts(string ctx, string parts, string set, string e, Func<PCtx, string, Proof> tupleIn)
    {
        SyntaxTree n = pr.Parse("class", parts.Split(' '))!;
        string goal = $"{e} e. {set}";
        switch (n.Rule.Label)
        {
            case "cun":
                {
                    string l = pr.Render(n.Children[0]), r = pr.Render(n.Children[1]);
                    Proof either = pr.Apply("jaod", S(("ph", ctx), ("ps", $"{e} e. {l}"), ("th", $"{e} e. {r}"), ("ch", goal)),
                        MemberOfParts(ctx, l, set, e, tupleIn), MemberOfParts(ctx, r, set, e, tupleIn));
                    return pr.Apply("biimtrid", S(("ph", $"{e} e. {parts}"), ("ps", $"( {e} e. {l} \\/ {e} e. {r} )"), ("ch", ctx), ("th", goal)),
                        pr.Apply("elun", S(("A", e), ("B", l), ("C", r))), either);
                }
            case "ciun":
                {
                    string v = pr.Render(n.Children[0]), dom = pr.Render(n.Children[1]), body = pr.Render(n.Children[2]);
                    if (ctx.Split(' ').Contains(v) || set.Split(' ').Contains(v) || v == e)
                    {
                        Debug($"MemberOfParts: {v} occurs in the context {ctx} or the set {set}");
                        throw new Refused($"the step's bound variable {v} occurs in its context or the set");
                    }
                    Proof inner = MemberOfParts($"( {ctx} /\\ {v} e. {dom} )", body, set, e, tupleIn);
                    Proof some = pr.Apply("rexlimdva", S(("ph", ctx), ("x", v), ("A", dom), ("ps", $"{e} e. {body}"), ("ch", goal)), inner);
                    return pr.Apply("biimtrid", S(("ph", $"{e} e. {parts}"), ("ps", $"E. {v} e. {dom} {e} e. {body}"), ("ch", ctx), ("th", goal)),
                        pr.Apply("eliun", S(("A", e), ("x", v), ("B", dom), ("C", body))), some);
                }
            case "csn":
                {
                    string tuple = pr.Render(n.Children[0]);
                    Proof tin = tupleIn(new PCtx { Ph = ctx }, tuple);
                    Proof eq = _d.Syl(tin, pr.Apply("eleq1a", S(("A", tuple), ("B", set), ("C", e))));
                    return pr.Apply("syl5", S(("ph", $"{e} e. {parts}"), ("ps", $"{e} = {tuple}"), ("ch", ctx), ("th", goal)),
                        pr.Apply("elsni", S(("A", e), ("B", tuple))), eq);
                }
        }
        throw new Refused($"the step's part isn't a union of tuples: {parts}");
    }

    /// <summary>
    /// The least set as an intersection, its bound variable a letter the given texts don't have:
    /// ( ph -> ( lean.I.-least ` P ) = |^| { y | closed } ), with y, closed and the class abstraction.
    /// </summary>
    private (Proof Eq, string Y, string Closed, string Ab) LeastAsInter(string ph, string ltok, string p, params string[] avoid)
    {
        Proof eqL = UnfoldRaw(ph, ltok, p);
        string inter0 = Rhs(eqL);
        if (pr.Parse("class", inter0.Split(' '))!.Rule.Label != "cint" || pr.Parse("class", Part(inter0, "A").Split(' '))!.Rule.Label != "cab")
        {
            throw new Refused($"{ltok} at {p} came out as {inter0}");
        }
        string y0 = Part(Part(inter0, "A"), "x"), closed0 = Part(Part(inter0, "A"), "ph");
        string y = FirstVar(x => !(ph + " " + p + " " + closed0 + " " + string.Join(' ', avoid)).Split(' ').Contains(x));
        string closed = Subst(closed0, y0, y), abY = $"{{ {y} | {closed} }}";
        Proof renAb = pr.Apply("cbvabv", S(("x", y0), ("y", y), ("ph", closed0), ("ps", closed)),
            _d.Congruence("wff", Subst(closed0, y0, "Z"), "Z", pr.Apply("id", S(("ph", $"{y0} = {y}")))));
        Proof eqInter = pr.Apply("inteqi", S(("A", Part(inter0, "A")), ("B", abY)), renAb);
        return (_d.Trans(eqL, _d.Lift(ph, eqInter)), y, closed, abY);
    }

    /// <summary>( ph -> ( lean.I.-least ` P ) C_ set ) from ( ph -> ( lean.I.-step ` &lt;. P , set &gt;. ) C_ set ): the least set is in every closed set.</summary>
    private Proof LeastIn(string ph, string ltok, string p, string set, Proof isClosed)
    {
        var (eqL, y, closed, abY) = LeastAsInter(ph, ltok, p, set);
        string closedSet = _d.Split(isClosed.Proves).X;
        Proof hyp = _d.Congruence("wff", Subst(closed, y, "Z"), "Z", pr.Apply("id", S(("ph", $"{y} = {set}"))));
        Proof bi = _d.Syl(Exists(ph, set), pr.Apply("elabg", S(("x", y), ("A", set), ("V", "_V"), ("ph", closed), ("ps", closedSet)), hyp));
        Proof inAb = pr.Apply("mpbird", S(("ph", ph), ("ps", $"{set} e. {abY}"), ("ch", closedSet)), isClosed, bi);
        Proof interSub = _d.Syl(inAb, pr.Apply("intss1", S(("A", set), ("B", abY))));
        return pr.Apply("eqsstrd", S(("ph", ph), ("A", $"( {ltok} ` {p} )"), ("B", $"|^| {abY}"), ("C", set)), eqL, interSub);
    }

    /// <summary>( ctx -> ( (/) e. A -> (/) e. B ) ) from ( ctx -> A = B ).</summary>
    private Proof Holds(string ctx, Proof eq) =>
        pr.Apply("biimpd", S(("ph", ctx), ("ps", $"(/) e. {Lhs(eq)}"), ("ch", $"(/) e. {Rhs(eq)}")),
            pr.Apply("eleq2d", S(("ph", ctx), ("A", Lhs(eq)), ("B", Rhs(eq)), ("C", "(/)")), eq));

    /// <summary>( ctx -> ( p -> r ) ) from ( ctx -> ( p -> q ) ) and ( ctx -> ( q -> r ) ).</summary>
    private Proof Then(string ctx, Proof pq, Proof qr)
    {
        SyntaxTree a = pr.Parse("wff", _d.Split(pq.Proves).X.Split(' '))!, b = pr.Parse("wff", _d.Split(qr.Proves).X.Split(' '))!;
        return pr.Apply("syld", S(("ph", ctx), ("ps", pr.Render(a.Children[0])), ("ch", pr.Render(a.Children[1])), ("th", pr.Render(b.Children[1]))), pq, qr);
    }

    /// <summary>
    /// ( ctx -> X = X' ) with every projection of an explicit pair in X evaluated, also under X's binders (the pairs
    /// are the step's packed argument, which no binder of X touches). Null when there is none.
    /// </summary>
    private Proof? Projections(string ctx, string x)
    {
        Proof? acc = null;
        string cur = x;
        for (int guard = 0; guard < 64; guard++)
        {
            (string Sub, Proof Eq)? found = null;
            void Walk(SyntaxTree n)
            {
                if (found is not null)
                {
                    return;
                }
                if (n.Rule.Label == "cfv" && pr.Render(n.Children[1]) is "1st" or "2nd")
                {
                    string sub = pr.Render(n);
                    if (!BoundIn(cur).Overlaps(ArgVars(sub)) && Simp(ctx, sub) is Proof e)
                    {
                        found = (sub, e);
                        return;
                    }
                }
                foreach (SyntaxTree c in n.Children)
                {
                    Walk(c);
                }
            }
            Walk(pr.Parse("class", cur.Split(' '))!);
            if (found is not (string sub0, Proof eq0))
            {
                break;
            }
            string holed = (" " + cur + " ").Replace(" " + sub0 + " ", " Z ").Trim();
            Proof step = _d.Congruence("class", holed, "Z", eq0);
            acc = acc is Proof done ? _d.Trans(done, step) : step;
            cur = Rhs(step);
        }
        return acc;
    }
}
