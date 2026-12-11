using TenetZfc.Metamath;
using MmExpr = TenetZfc.Metamath.Expr;
using Proof = (System.Collections.Generic.List<string> Proof, TenetZfc.Metamath.Expr Proves);

namespace TenetZfc;

/// <summary>
/// Lean propositions about Nat in set.mm's words (tasks2.md, task D items 3 and 4). For a proposition P over variables
/// in the model's Nat, <see cref="PropIff"/> proves
///
///   ( hypotheses -> ( (/) e. ⟦P⟧ <-> W ) )
///
/// with W a formula of set.mm over NN0, built by recursion on P:
/// - l = r, l ≤ r, l &lt; r and l ∣ r on Nat: the bridges lean-nat-eq, lean-nat-le, lean-nat-lt and lean-nat-dvd, each
///   side computed through F (+, x., truncated -, numerals);
/// - ∧ and ∨: the model's And and Or are if ( E. z e. A E. w e. B T. , 1o , (/) ) and the like (lean-and-iff, lean-or-iff);
/// - ∀ x : Nat and ∃ x : Nat: A. and E. over the model's Nat, then over NN0 through the bijection F (cbvfo, cbvexfo);
/// - P → Q: a Π-proposition over a proposition, A. z e. ⟦P⟧ (/) e. ⟦Q⟧, which is ( (/) e. ⟦P⟧ -> (/) e. ⟦Q⟧ ) (lean-2o-ral);
/// - anything else is unfolded to its weak head normal form (Headline.Prime p to its ∧, a ∣ b to ∃ c, b = a * c),
///   with the conversion proved by the theorem translator's steps.
/// Every step is a proof; nothing is assumed.
/// </summary>
public sealed partial class NatBridge
{
    private ulong _placeholder = 1UL << 62;

    /// <summary>Numerals in F's values: ( 0 + 1 ) is 1, ( 1 + 1 ) is 2, …, while restating propositions.</summary>
    private bool _fold;

    private static readonly string[] Letters = "a b c d e f g h i j k l m n o p q r s t v w x y z".Split(' ');

    private Expr Placeholder(Terms t) => t.FVar(_placeholder++);

    /// <summary>A set variable named as the Lean binder when it can be, and in none of the given texts.</summary>
    private static string Fresh(string? preferred, params string[] texts)
    {
        var used = new HashSet<string>(texts.SelectMany(x => x.Split(' ')));
        if (preferred is { Length: 1 } && Letters.Contains(preferred) && !used.Contains(preferred))
        {
            return preferred;
        }
        return Enumerable.Reverse(Letters).First(l => !used.Contains(l));
    }

    private Proof Bi(params Proof[] chain)
    {
        Proof acc = chain[0];
        foreach (Proof next in chain.Skip(1))
        {
            acc = Use("bitrd", acc, next);
        }
        return acc;
    }

    private string Rhs(Proof p) => _k.Sides(_k.Split(ProofKit.Of(p)).X).R;

    // ================================================================ propositions are (/) or 1o

    /// <summary>The lemmas about 2o the recursion uses, and the model's And, Or and Exists in set.mm's words.</summary>
    public void PropLemmas(TheoremTranslator tt)
    {
        if (Db.Statements.ContainsKey("lean-ex-iff"))
        {
            return;
        }
        // ( A e. 2o -> ( A =/= (/) <-> (/) e. A ) )
        {
            const string h = "A e. 2o";
            string h2 = $"( {h} /\\ A =/= (/) )";
            Proof two = Lift(h2, Use("df2o3"));
            Proof disj = Imp(h2, "elpri", [Rw(Hyp(h2, h), two)]);
            Proof a1o = Use("mpd", Use("neneqd", Hyp(h2, "A =/= (/)")), Use("ord", disj));
            Proof fwd = Use("ex", Use("eleqtrrd", Lift(h2, Use("0lt1o")), a1o));
            Proof bwd = Lift(h, UseS("ne0i", [("B", "(/)"), ("A", "A")]));
            Thm("lean-2o-n0", "A proposition of the model is nonempty exactly when it holds.", Use("impbid", fwd, bwd));
        }
        // ( A e. 2o -> ( E. x e. A ph <-> ( (/) e. A /\ ph ) ) )
        {
            (string, string)[] s = [("x", "x"), ("A", "A"), ("ph", "ph")];
            Proof n0 = UseS("rexn0", s);
            Proof r9 = UseS("r19.9rzv", s);
            Proof ph = Use("pm2.43i", Use("syl", n0, Use("biimprd", r9)));
            Proof a = Use("impbii", Use("jca", n0, ph), Use("biimpa", r9));
            Proof l1 = UseS("anbi1d", [("th", "ph")], Ax("lean-2o-n0"));
            Thm("lean-2o-rex", "E. over a proposition of the model.", Use("bitrid", a, l1));
        }
        // ( A e. 2o -> ( A. x e. A ph <-> ( (/) e. A -> ph ) ) )
        {
            (string, string)[] s = [("x", "x"), ("A", "A"), ("ph", "ph")];
            Proof r3 = UseS("r19.3rzv", s);
            Proof fwd = Use("com12", Use("biimprd", r3));
            string h3 = "( ( A =/= (/) -> ph ) /\\ x e. A )";
            Proof ne = Imp(h3, "ne0i", [Hyp(h3, "x e. A")]);
            Proof bwd = Use("ralrimiva", Use("mpd", ne, Hyp(h3, "( A =/= (/) -> ph )")));
            Proof a = Use("impbii", fwd, bwd);
            Proof l1 = UseS("imbi1d", [("th", "ph")], Ax("lean-2o-n0"));
            Thm("lean-2o-ral", "A. over a proposition of the model: an implication.", Use("bitrid", a, l1));
        }
        // ( A e. 2o -> ( E. x e. A T. <-> (/) e. A ) )
        {
            const string h = "A e. 2o";
            Proof r = UseS("lean-2o-rex", [("A", "A"), ("x", "x"), ("ph", "T.")]);
            Proof t = UseS("biantrud", [("ch", "(/) e. A")], Lift(h, Use("tru")));
            Thm("lean-2o-rext", "A proposition of the model has a member exactly when it holds.", Use("bitr4d", r, t));
        }
        Terms tm = tt.Terms;
        var have = new List<string>();
        foreach (var (name, label) in new[] { ("And", "lean-And-eq"), ("Or", "lean-Or-eq"), ("Exists.{1}", "lean-Exists-eq") })
        {
            try
            {
                Name inst = name == "Exists.{1}" ? ((Const)tt.ConstAt("Exists", tm.Succ(tm.Zero))).Name : ((Const)tt.Const0(name)).Name;
                var (es, ep, _) = tt.Model.Equation(inst);
                Add(label, $"The definitional equation of {name}.", es, ep, Required(ep));
                have.Add(name);
            }
            catch (Model.Refused) when (name != "Exists.{1}")
            {
                // Not in the export: no proposition here uses it.
            }
        }
        // And and Or.
        foreach (string conn in have.Where(n => n is "And" or "Or"))
        {
            Proof eq = Ax($"lean-{conn}-eq");
            string h = _k.Split(ProofKit.Of(eq)).H;
            string cond = _pr.Render(ProofKit.Child(_k.Tree("class", Rhs(eq).Split(' ')), "ph"));
            Proof s1 = UseS("eleq2d", [("C", "(/)")], eq);
            Proof s2 = Lift(h, UseS("lean-prop", [("ph", cond)]));
            Proof ra = Hyp(h, "A e. 2o"), rb = Hyp(h, "B e. 2o");
            Proof body;
            if (conn == "And")
            {
                // E. z e. A E. w e. B T.
                Proof i1 = Imp(h, "lean-2o-rext", [rb], s: [("x", "w")]);
                Proof c1 = UseS("rexbidv", [("x", "z"), ("A", "A")], i1);
                Proof c2 = Imp(h, "lean-2o-rex", [ra], s: [("x", "z"), ("ph", "(/) e. B")]);
                body = Use("bitrd", c1, c2);
            }
            else
            {
                // ( E. z e. A T. \/ E. w e. B T. )
                body = Use("orbi12d", Imp(h, "lean-2o-rext", [ra], s: [("x", "z")]), Imp(h, "lean-2o-rext", [rb], s: [("x", "w")]));
            }
            Thm($"lean-{conn.ToLowerInvariant()}-iff", $"Lean's {conn} in the model is set.mm's {(conn == "And" ? "/\\" : "\\/")}.", Bi(s1, s2, body));
        }
        // Exists.{1}: ( (/) e. Exists A B <-> E. z e. A (/) e. ( B ` z ) ).
        {
            Proof eq = Ax("lean-Exists-eq");
            string h = _k.Split(ProofKit.Of(eq)).H;
            string cond = _pr.Render(ProofKit.Child(_k.Tree("class", Rhs(eq).Split(' ')), "ph"));
            Proof s1 = UseS("eleq2d", [("C", "(/)")], eq);
            Proof s2 = Lift(h, UseS("lean-prop", [("ph", cond)]));
            string h2 = $"( {h} /\\ z e. A )";
            Proof bz = Imp(h2, "ffvelcdm", [Imp(h2, "elmapi", [Hyp(h2, "B e. ( 2o ^m A )")]), Hyp(h2, "z e. A")]);
            Proof i = Imp(h2, "lean-2o-rext", [bz], s: [("x", "w")]);
            Thm("lean-ex-iff", "Lean's Exists over a type in the model is set.mm's E.", Bi(s1, s2, Use("rexbidva", i)));
        }
    }

    // ================================================================ divisibility in NN0

    /// <summary>( ( M e. NN0 /\ N e. NN0 ) -> ( M || N <-> E. k e. NN0 N = ( M x. k ) ) ): set.mm's || on NN0, with the witness in NN0.</summary>
    private void DvdsNn0()
    {
        if (Db.Statements.ContainsKey("lean-dvds-nn0"))
        {
            return;
        }
        const string h = "( M e. NN0 /\\ N e. NN0 )";
        Proof hm = Hyp(h, "M e. NN0"), hn = Hyp(h, "N e. NN0");
        Proof bwd;
        {
            string h2 = $"( {h} /\\ k e. NN0 )", h3 = $"( {h2} /\\ N = ( M x. k ) )";
            Proof d = Imp(h3, "dvdsmul1", [Imp(h3, "nn0z", [Hyp(h3, "M e. NN0")]), Imp(h3, "nn0z", [Hyp(h3, "k e. NN0")])]);
            Proof e = Use("breqtrrd", d, Hyp(h3, "N = ( M x. k )"));
            bwd = Use("rexlimdva", Use("ex", e));
        }
        Proof fwd;
        {
            Proof dv = Imp(h, "divides", [Imp(h, "nn0z", [hm]), Imp(h, "nn0z", [hn])], s: [("n", "n")]);
            string h4 = $"( ( {h} /\\ n e. ZZ ) /\\ ( n x. M ) = N )";
            Proof m4 = Hyp(h4, "M e. NN0"), n4 = Hyp(h4, "N e. NN0"), z4 = Hyp(h4, "n e. ZZ");
            Proof an = Imp(h4, "nn0abscl", [z4]);
            string absn = "( abs ` n )";
            Proof e1 = Symm(Imp(h4, "nn0absid", [n4]));
            Proof e2 = Ce("( abs ` Y )", Symm(Hyp(h4, "( n x. M ) = N")));
            Proof e3 = Imp(h4, "absmul", [Imp(h4, "zcn", [z4]), Imp(h4, "nn0cn", [m4])]);
            Proof e4 = Ce($"( {absn} x. Y )", Imp(h4, "nn0absid", [m4]));
            Proof e5 = Imp(h4, "mulcom", [Imp(h4, "nn0cn", [an]), Imp(h4, "nn0cn", [m4])]);
            Proof eq = Trans(e1, e2, e3, e4, e5);
            Proof ex = Imp(h4, "rspcev", [an, eq], closed: [SubBi("k", absn, "N = ( M x. k )")]);
            fwd = Use("sylbid", dv, Use("rexlimdva", Use("ex", ex)));
        }
        Thm("lean-dvds-nn0", "set.mm's || on NN0, with the witness in NN0 (divides, nn0abscl, absmul).", Use("impbid", fwd, bwd));
    }

    // ================================================================ the recursion

    private bool IsNat(TheoremTranslator tt, Expr e)
    {
        Expr natT = tt.Const0("Nat");
        return ReferenceEquals(e, natT) || $"{e}" == $"{natT}";
    }

    /// <summary>
    /// ( H -> ( (/) e. ⟦p⟧ <-> W ) ), H the hypotheses of the context of named variables (each in the model's Nat).
    /// <paramref name="avoid"/> lists set variables kept out of new binders (an enclosing binder's own name).
    /// </summary>
    private Proof PropIff(TheoremTranslator tt, List<(Expr Fv, string Name, Expr Type)> vars, Expr p)
    {
        Model m = tt.Model;
        Terms t = tt.Terms;
        var ops = new Ops(t);
        string h = m.ContextText(vars);
        string tm = m.Translate(vars, p);
        Proof hu = Hyp(h, $"U e. {D}");
        Expr natT = tt.Const0("Nat");
        Expr head = Ops.Spine(p, out List<Expr> a);
        string hn = head is Const k ? $"{k.Name}" : "";
        bool saved = _fold;
        _fold = true;
        try
        {
            switch (hn)
            {
                case var _ when hn.StartsWith("Eq.{", StringComparison.Ordinal) && a.Count == 3 && IsNat(tt, a[0]):
                    {
                        Proof dl = m.ProveDefEqIn(vars, a[1], Nf(tt, a[1])), dr = m.ProveDefEqIn(vars, a[2], Nf(tt, a[2]));
                        string nfl = Rhs(dl), nfr = Rhs(dr);
                        Proof lm = Use("eqeltrd", dl, Mem(h, nfl, hu)), rm = Use("eqeltrd", dr, Mem(h, nfr, hu));
                        Proof eqv = Imp(h, "lean-Eq.u1-eq", [Use("jca", Use("jca", Use("jca", hu, Imp(h, "lean-ty-Nat", [hu])), lm), rm)]);
                        string cond = _pr.Render(ProofKit.Child(_k.Tree("class", Rhs(eqv).Split(' ')), "ph"));
                        Proof s1 = UseS("eleq2d", [("C", "(/)")], eqv);
                        Proof s2 = Lift(h, UseS("lean-prop", [("ph", cond)]));
                        Proof s3 = Use("eqeq12d", dr, dl);
                        Proof s4 = Imp(h, "lean-nat-eq", [hu, Use("jca", Mem(h, nfr, hu), Mem(h, nfl, hu))]);
                        Proof fr = FVal(h, nfr, hu), fl = FVal(h, nfl, hu);
                        Proof s5 = Use("eqeq12d", fr, fl);
                        Proof s6 = Lift(h, UseS("eqcom", [("A", Rhs(fr)), ("B", Rhs(fl))]));
                        return Bi(s1, s2, s3, s4, s5, s6);
                    }
                case "LE.le.{0}" or "LT.lt.{0}" or "Dvd.dvd.{0}" when a.Count == 4 && IsNat(tt, a[0])
                    && (hn != "Dvd.dvd.{0}" || Db.Statements.ContainsKey("lean-nat-dvd")):
                    {
                        string bridge = hn switch { "LE.le.{0}" => "lean-nat-le", "LT.lt.{0}" => "lean-nat-lt", _ => "lean-nat-dvd" };
                        string rel = hn switch { "LE.le.{0}" => "<_", "LT.lt.{0}" => "<", _ => "||" };
                        Proof dl = m.ProveDefEqIn(vars, a[2], Nf(tt, a[2])), dr = m.ProveDefEqIn(vars, a[3], Nf(tt, a[3]));
                        string nfl = Rhs(dl), nfr = Rhs(dr);
                        SyntaxTree n = _k.Tree("class", tm.Split(' '));
                        string relText = _pr.Render(n.Children[1].Children[1]);   // ( ( REL ` l ) ` r )
                        Proof eq = Use("fveq12d", UseS("fveq2d", [("F", relText)], dl), dr);
                        Proof s1 = UseS("eleq2d", [("C", "(/)")], eq);
                        Proof s2 = Imp(h, bridge, [hu, Use("jca", Mem(h, nfl, hu), Mem(h, nfr, hu))]);
                        Proof s3 = UseS("breq12d", [("R", rel)], FVal(h, nfl, hu), FVal(h, nfr, hu));
                        return Bi(s1, s2, s3);
                    }
                case "And" or "Or" when a.Count == 2:
                    {
                        Proof i1 = m.ProveIsPropIn(vars, a[0]), i2 = m.ProveIsPropIn(vars, a[1]);
                        Proof lem = Imp(h, hn == "And" ? "lean-and-iff" : "lean-or-iff", [Use("jca", Use("jca", hu, i1), i2)]);
                        Proof r1 = PropIff(tt, vars, a[0]), r2 = PropIff(tt, vars, a[1]);
                        return Use("bitrd", lem, Use(hn == "And" ? "anbi12d" : "orbi12d", r1, r2));
                    }
                case var _ when hn.StartsWith("Exists.{", StringComparison.Ordinal) && a.Count == 2 && IsNat(tt, a[0]) && a[1] is Binder { IsPi: false } lam:
                    {
                        // ⟦p⟧ = Exists N ( y e. N |-> BODY ): rename the map's variable to f, so that the lemma's z can be y.
                        SyntaxTree n = _k.Tree("class", tm.Split(' '));
                        SyntaxTree mpt = n.Children[0];
                        string mptY = _pr.Render(mpt), y = _pr.Render(mpt.Children[0]), body = _pr.Render(mpt.Children[2]);
                        string f = Fresh(null, tm, h);
                        string bodyF = ProofKit.Replace(body, y, f), mptF = $"( {f} e. {Nat} |-> {bodyF} )";
                        Proof cbv = UseS("cbvmptv", [("x", y), ("y", f), ("A", Nat), ("B", body), ("C", bodyF)], SubEq(y, f, body));
                        Proof eqM = Ce(ProofKit.Replace(tm, mptY, "Y"), Lift(h, cbv));
                        Expr fv = Placeholder(t);
                        var inner = vars.Append((fv, y, natT)).ToList();
                        Expr b = ops.Instantiate(lam.Body, [fv]);
                        Proof isB = m.ProveIsPropIn(inner, b);
                        string hy = _k.Split(ProofKit.Of(isB)).H;
                        Proof fm = Use("fmpttd", isB);
                        Proof elm = UseS("elmapd", [("C", mptY)], Lift(h, Use("2oex")), Lift(h, Fvex("lean.Nat", "U")));
                        Proof inMap = Rw(Use("mpbird", fm, elm), Lift(h, cbv));
                        Proof exIff = Imp(h, "lean-ex-iff", [Use("jca", Use("jca", hu, Imp(h, "lean-ty-Nat", [hu])), inMap)], s: [("z", y)]);
                        Proof fvB = UseS("fvmptd3", [("F", mptF)], UseS("eqid", [("A", mptF)]), SubEq(f, y, bodyF),
                            Hyp(hy, $"{y} e. {Nat}"), Use("elexd", isB));
                        Proof r = PropIff(tt, inner, b);
                        Proof step = Use("bitrd", UseS("eleq2d", [("C", "(/)")], fvB), r);
                        Proof s3 = Use("rexbidva", step);
                        string w = Rhs(r);
                        string mv = Fresh(lam.BinderName.ToString(), w, h, tm, y);
                        Proof s4 = Imp(h, "cbvexfo", [Imp(h, "f1ofo", [Imp(h, "lean-nat-f1o", [hu])])],
                            closed: [_k.Cong("wff", ProofKit.Replace(w, Fv(y), "Y"), "Y", Id($"{Fv(y)} = {mv}"))]);
                        return Bi(UseS("eleq2d", [("C", "(/)")], eqM), exIff, s3, s4);
                    }
                case "" when p is Binder { IsPi: true } pb && IsNat(tt, pb.Domain):
                    {
                        // ∀ y : Nat: ⟦p⟧ is if ( A. y e. N (/) e. BODY , 1o , (/) ).
                        string cond = _pr.Render(ProofKit.Child(_k.Tree("class", tm.Split(' ')), "ph"));
                        string y = _pr.Render(ProofKit.Child(_k.Wff(cond), "x"));
                        Expr fv = Placeholder(t);
                        var inner = vars.Append((fv, y, natT)).ToList();
                        Proof r = PropIff(tt, inner, ops.Instantiate(pb.Body, [fv]));
                        Proof s1 = Lift(h, UseS("lean-prop", [("ph", cond)]));
                        Proof s2 = Use("ralbidva", r);
                        string w = Rhs(r);
                        string mv = Fresh(pb.BinderName.ToString(), w, h, tm, y);
                        Proof s3 = Imp(h, "cbvfo", [Imp(h, "f1ofo", [Imp(h, "lean-nat-f1o", [hu])])],
                            closed: [_k.Cong("wff", ProofKit.Replace(w, Fv(y), "Y"), "Y", Id($"{Fv(y)} = {mv}"))]);
                        return Bi(s1, s2, s3);
                    }
                case "" when p is Binder { IsPi: true } pi:
                    {
                        // P → Q, Q not depending on the proof: ⟦p⟧ is if ( A. z e. ⟦P⟧ (/) e. ⟦Q⟧ , 1o , (/) ).
                        Expr q1 = ops.Instantiate(pi.Body, [Placeholder(t)]), q2 = ops.Instantiate(pi.Body, [Placeholder(t)]);
                        if (!ReferenceEquals(q1, q2) && $"{q1}" != $"{q2}")
                        {
                            throw new Model.Refused($"restating: a Π-proposition whose body depends on its proof: {p}");
                        }
                        string cond = _pr.Render(ProofKit.Child(_k.Tree("class", tm.Split(' ')), "ph"));
                        SyntaxTree c = _k.Wff(cond);
                        string z = _pr.Render(ProofKit.Child(c, "x")), body = _pr.Render(ProofKit.Child(c, "ph"));
                        Proof i1 = m.ProveIsPropIn(vars, pi.Domain);
                        Proof s1 = Lift(h, UseS("lean-prop", [("ph", cond)]));
                        Proof s2 = Imp(h, "lean-2o-ral", [i1], s: [("x", z), ("ph", body)]);
                        Proof s3 = Use("imbi12d", PropIff(tt, vars, pi.Domain), PropIff(tt, vars, q1));
                        return Bi(s1, s2, s3);
                    }
            }
            Expr w2 = m.WhnfLean(p);
            for (int i = 0; i < 8 && Ops.Spine(w2, out List<Expr> pa) is Proj { Struct: Const sc } pj && tt.ValueOf(sc.Name) is Expr sv; i++)
            {
                // A projection out of an instance (Nat.instDvd.1 a b): unfold the instance, then reduce again.
                w2 = m.WhnfLean(t.MkApp(t.Proj(pj.StructName, pj.Idx, sv), pa));
            }
            for (int i = 0; i < 8 && Ops.Spine(w2, out List<Expr> pa) is Proj pj && Ops.Spine(pj.Struct, out List<Expr> ca) is Const ctor
                && tt.CtorParams(ctor.Name) is int np && np >= 0 && np + pj.Idx < ca.Count; i++)
            {
                // A projection out of a constructor: its field, applied, then reduced again (beta).
                w2 = m.WhnfLean(t.MkApp(ca[np + pj.Idx], pa));
            }
            if (ReferenceEquals(w2, p) || $"{w2}" == $"{p}")
            {
                throw new Model.Refused($"restating: no rule for the proposition {p}");
            }
            Proof d = m.ProveDefEqIn(vars, p, w2);
            return Use("bitrd", UseS("eleq2d", [("C", "(/)")], d), PropIff(tt, vars, w2));
        }
        finally
        {
            _fold = saved;
        }
    }

    // ================================================================ divisibility (task D item 3)

    /// <summary>
    /// lean-nat-dvd: ( ( U e. lean.-tower /\ ( A e. N /\ B e. N ) ) -> ( (/) e. ⟦A ∣ B⟧ <-> ( F ` A ) || ( F ` B ) ) ).
    /// Lean's a ∣ b on Nat is ∃ c, b = a * c (Nat.instDvd); through the model and F that is E. c e. NN0 ( F b = ( F a x. c ) ),
    /// which is set.mm's || on NN0 (lean-dvds-nn0). Needs NatMulRules first.
    /// </summary>
    public void NatDvdBridge(TheoremTranslator tt)
    {
        PropLemmas(tt);
        EnsureEq(tt);
        DvdsNn0();
        Terms t = tt.Terms;
        Expr natT = tt.Const0("Nat");
        Expr fa = Placeholder(t), fb = Placeholder(t);
        var vars = new List<(Expr, string, Expr)> { (fa, "A", natT), (fb, "B", natT) };
        Expr dvd = t.MkApp(tt.Const0("Dvd.dvd"), [natT, tt.Const0("Nat.instDvd"), fa, fb]);
        Proof r = PropIff(tt, vars, dvd);                     // ( H2 -> ( (/) e. ⟦A ∣ B⟧ <-> E. c e. NN0 ( F B ) = ( ( F A ) x. c ) ) )
        string h2 = tt.Model.ContextText(vars);
        SyntaxTree ex = _k.Wff(Rhs(r));
        string c = _pr.Render(ProofKit.Child(ex, "x"));
        Proof f = Imp(h2, "f1of", [Imp(h2, "lean-nat-f1o", [Hyp(h2, $"U e. {D}")])]);
        Proof an = Imp(h2, "ffvelcdm", [f, Hyp(h2, $"A e. {Nat}")]), bn = Imp(h2, "ffvelcdm", [f, Hyp(h2, $"B e. {Nat}")]);
        Proof lem = Imp(h2, "lean-dvds-nn0", [an, bn], s: [("k", c)]);
        Proof both = Use("bitr4d", r, lem);
        // In the order bridge's hypotheses: ( U e. D /\ ( A e. N /\ B e. N ) ).
        string h0 = $"( U e. {D} /\\ ( A e. {Nat} /\\ B e. {Nat} ) )";
        Proof ctx = Use("jca", Use("jca", Hyp(h0, $"U e. {D}"), Hyp(h0, $"A e. {Nat}")), Hyp(h0, $"B e. {Nat}"));
        Thm("lean-nat-dvd", "Bridge: Lean's ∣ on Nat is set.mm's || through F. Lean's a ∣ b says b = a * c for some natural c, so 0 divides 0 and nothing else. set.mm's || is defined on ZZ with an integer witness; on NN0 a natural witness is enough (Nat.instDvd's ∃ c, b = a * c, then lean-dvds-nn0).",
            Use("syl", ctx, both));
    }

    /// <summary>
    /// A Lean proposition over Nat variables restated in set.mm's words: the theorem lean-nat-prop-{tag},
    /// ( hypotheses -> ( (/) e. ⟦p⟧ <-> W ) ), over class variables A, B, … in the model's Nat.
    /// </summary>
    public void PropTheorem(TheoremTranslator tt, string label, string comment, int arity, Func<IReadOnlyList<Expr>, Expr> p)
    {
        PropLemmas(tt);
        EnsureEq(tt);
        Terms t = tt.Terms;
        Expr natT = tt.Const0("Nat");
        var fvs = Enumerable.Range(0, arity).Select(_ => Placeholder(t)).ToList();
        var vars = fvs.Select((fv, i) => (fv, ((char)('A' + i)).ToString(), natT)).ToList();
        Thm(label, comment, PropIff(tt, vars, p(fvs)));
    }

    /// <summary>
    /// Cross-check: Lean's Nat.dvd_mul_right, restated through the bridges (lean-nn0-Nat.dvd_mul_right), is proved again
    /// from set.mm's own dvdsmul1: two independent proofs of one statement.
    /// </summary>
    public void CrossCheckDvdMulRight()
    {
        string h = $"( ( U e. {D} /\\ A e. NN0 ) /\\ B e. NN0 )";
        Proof p = Imp(h, "dvdsmul1", [Imp(h, "nn0z", [Hyp(h, "A e. NN0")]), Imp(h, "nn0z", [Hyp(h, "B e. NN0")])]);
        string want = Db.Statements.TryGetValue("lean-nn0-Nat.dvd_mul_right", out Statement? s) ? string.Join(' ', s.Expr.Symbols) : "";
        if (want != ProofKit.Of(p))
        {
            throw new InvalidOperationException($"the cross-check proves {ProofKit.Of(p)}, not lean-nn0-Nat.dvd_mul_right's {want}");
        }
        Thm("lean-nn0-Nat.dvd_mul_right-setmm", "The statement of lean-nn0-Nat.dvd_mul_right, from set.mm's own dvdsmul1: a second, independent proof.", p);
    }
}
