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

        string arg = $"<. {p} , {y} >.";
        Proof eqStep = UnfoldRaw(ctx, steptok, arg);
        var free = Conjuncts(ctx).Select(c => c.Split(' ')[0]).Where(v => SetVarSet.Contains(v)).ToHashSet();
        string r0 = Rhs(eqStep), r1 = RenameApart(r0, free, ctx, member);
        if (r1 != r0)
        {
            eqStep = _d.Trans(eqStep, AlphaIn(ctx, r0, r1));
        }
        if (Simp(ctx, Rhs(eqStep)) is Proof sp)
        {
            eqStep = _d.Trans(eqStep, sp);
        }
        string un = Rhs(eqStep);
        SyntaxTree unN = pr.Parse("class", un.Split(' '))!;
        if (unN.Rule.Label != "cun" || pr.Render(unN.Children[0]) != y)
        {
            throw new Refused($"{ind.Name}'s step came out as {un}");
        }
        string parts = pr.Render(unN.Children[1]);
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
        SyntaxTree an = pr.Parse("class", a.Split(' '))!, bn = pr.Parse("class", b.Split(' '))!;
        if (an.Rule.Label == "cif" && bn.Rule.Label == "cif" && an.Children[0].Rule.Label == "wral" && bn.Children[0].Rule.Label == "wral")
        {
            SyntaxTree ra = an.Children[0], rb = bn.Children[0];
            string x = pr.Render(ra.Children[1]), dom = pr.Render(ra.Children[2]), pa = pr.Render(ra.Children[0]), pb = pr.Render(rb.Children[0]);
            if (pr.Render(rb.Children[1]) != x || pr.Render(rb.Children[2]) != dom || ctx.Split(' ').Contains(x)
                || !pa.StartsWith("(/) e. ", StringComparison.Ordinal) || !pb.StartsWith("(/) e. ", StringComparison.Ordinal))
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
}
