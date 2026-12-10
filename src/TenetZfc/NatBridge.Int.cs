using TenetZfc.Metamath;
using MmExpr = TenetZfc.Metamath.Expr;
using Proof = (System.Collections.Generic.List<string> Proof, TenetZfc.Metamath.Expr Proves);

namespace TenetZfc;

/// <summary>
/// The model's Int is set.mm's ZZ (tasks2.md, task D item 5). The model's Int at U is
///
///   ( U_ x e. N { <. (/) , <. x , (/) >. >. } u. U_ y e. N { <. 1o , <. (/) , <. y , (/) >. >. >. } )
///
/// (ofNat n and negSucc n), and the bridge is G = ( x e. Int |-> if ( ( 1st ` x ) = (/) , F n , -u ( F n + 1 ) ) ), n read
/// off the tuple as the model's Int.rec reads it. G takes values in ZZ (lean-int-gcl), is one-to-one (lean-int-ginj) and
/// onto, with an explicit preimage D(A) = if ( 0 <_ A , ofNat F⁻¹ A , negSucc F⁻¹ ( -u A - 1 ) ) (lean-int-dinv). Through G,
/// Lean's Int.neg is -u, Int.add is +, Int.mul is x., and ≤ and &lt; are <_ and &lt;: each by the computation rules at the
/// constructors (proved from the definitions, as Lean proves them by rfl), the Nat bridge, and for subNatNat Lean's own
/// Int.subNatNat_of_le and Int.subNatNat_of_lt proved through the model.
/// </summary>
public sealed partial class NatBridge
{
    public const string IntT = "( lean.Int ` U )";
    public static string OfN(string t) => $"( ( lean.Int.ofNat ` U ) ` {t} )";
    public static string NegS(string t) => $"( ( lean.Int.negSucc ` U ) ` {t} )";
    private static string Tup0(string t) => $"<. (/) , <. {t} , (/) >. >.";
    private static string Tup1(string t) => $"<. 1o , <. (/) , <. {t} , (/) >. >. >.";
    private static string P1(string x) => $"( 1st ` ( 2nd ` {x} ) )";
    private static string P2(string x) => $"( 1st ` ( 2nd ` ( 2nd ` {x} ) ) )";
    private static string GBody(string x) => $"if ( ( 1st ` {x} ) = (/) , {Fv(P1(x))} , -u ( {Fv(P2(x))} + 1 ) )";

    /// <summary>The bridge from the model's Int onto ZZ.</summary>
    public static readonly string Gi = $"( x e. {IntT} |-> {GBody("x")} )";
    public static string Iv(string t) => $"( {Gi} ` {t} )";

    /// <summary>G's preimage of an integer.</summary>
    public static string Dv(string a) => $"if ( 0 <_ {a} , {OfN($"( `' {F} ` {a} )")} , {NegS($"( `' {F} ` ( -u {a} - 1 ) )")} )";

    private const string IAdd = "( lean.Int.add ` U )", IMul = "( lean.Int.mul ` U )", INeg = "( lean.Int.neg ` U )";
    private const string INegOf = "( lean.Int.negOfNat ` U )", ISnn = "( lean.Int.subNatNat ` U )";
    private static string Bin(string f, string a, string b) => $"( ( {f} ` {a} ) ` {b} )";

    private Proof FIn(string h, string a, Proof hu, Proof ma) => Imp(h, "ffvelcdm", [Imp(h, "f1of", [Imp(h, "lean-nat-f1o", [hu])]), ma]);
    private Proof FCn(string h, string a, Proof hu, Proof ma) => Imp(h, "nn0cn", [FIn(h, a, hu, ma)]);

    /// <summary>A theorem from a proof the model built, with exactly the $d conditions it needs.</summary>
    private void AddModel(string label, string comment, Proof p) => Add(label, comment, p.Proves, p.Proof, Required(p.Proof));

    // ---------------------------------------------------------------- tuples

    private Proof First0(string h, string a) => Imp(h, "op1stg", [Lift(h, Use("0ex")), Lift(h, Opex(a, "(/)"))]);
    private Proof First1(string h, string a) => Imp(h, "op1stg", [Lift(h, Use("1oex")), Lift(h, Opex("(/)", $"<. {a} , (/) >."))]);

    private Proof ProjOfN(string h, string a, Proof av)
    {
        Proof s1 = Imp(h, "op2ndg", [Lift(h, Use("0ex")), Lift(h, Opex(a, "(/)"))]);
        Proof s2 = Imp(h, "op1stg", [av, Lift(h, Use("0ex"))]);
        return Trans(Ce("( 1st ` Y )", s1), s2);
    }

    private Proof ProjNegS(string h, string a, Proof av)
    {
        Proof s1 = Imp(h, "op2ndg", [Lift(h, Use("1oex")), Lift(h, Opex("(/)", $"<. {a} , (/) >."))]);
        Proof s2 = Imp(h, "op2ndg", [Lift(h, Use("0ex")), Lift(h, Opex(a, "(/)"))]);
        Proof s3 = Imp(h, "op1stg", [av, Lift(h, Use("0ex"))]);
        return Trans(Ce("( 1st ` ( 2nd ` Y ) )", s1), Ce("( 1st ` Y )", s2), s3);
    }

    // ---------------------------------------------------------------- cases on an integer

    /// <summary>
    /// ( h -> goal ) by cases on x in the model's Int (lean-int-cases): <paramref name="ofn"/> proves it under
    /// ( h /\ ( n e. N /\ x = ofNat n ) ), <paramref name="negs"/> under ( h /\ ( n e. N /\ x = negSucc n ) ), n read off x.
    /// </summary>
    private Proof ByCases(string h, string x, Proof hu, Proof xIn, Func<string, string, Proof> ofn, Func<string, string, Proof> negs)
    {
        string a1 = P1(x), a2 = P2(x);
        string cl = $"( {h} /\\ ( {a1} e. {Nat} /\\ {x} = {OfN(a1)} ) )", cr = $"( {h} /\\ ( {a2} e. {Nat} /\\ {x} = {NegS(a2)} ) )";
        Proof cases = Imp(h, "lean-int-cases", [hu, xIn]);
        return Use("mpd", cases, Use("jaod", Use("ex", ofn(cl, a1)), Use("ex", negs(cr, a2))));
    }

    /// <summary>( h -> ( G ` x ) = value ) for x = ofNat n or negSucc n in h.</summary>
    private Proof GAt(string h, string x, string n, bool neg, Proof hu)
    {
        Proof xe = Hyp(h, $"{x} = {(neg ? NegS(n) : OfN(n))}");
        Proof mn = Hyp(h, $"{n} e. {Nat}");
        return Trans(Ce(Iv("Y"), xe), Imp(h, neg ? "lean-int-gnegsucc" : "lean-int-gofnat", [hu, mn]));
    }

    // ---------------------------------------------------------------- the bridge

    public void IntBridge(TheoremTranslator tt)
    {
        Terms t = tt.Terms;
        Model m = tt.Model;
        foreach (string c in new[] { "Int", "Int.ofNat", "Int.negSucc", "Int.neg", "Int.add", "Int.mul", "Int.negOfNat", "Int.subNatNat", "Int.NonNeg" })
        {
            m.Define(((Const)tt.Const0(c)).Name);
        }
        {
            var (es, ep, _) = m.Equation(((Const)tt.Const0("Int")).Name);
            Add("lean-Int-eq", "The definitional equation of Int.", es, ep, Required(ep));
            var (ns, np, _) = m.Equation(((Const)tt.Const0("Int.NonNeg")).Name);
            Add("lean-Int.NonNeg-eq", "The definitional equation of Int.NonNeg.", ns, np, Required(np));
        }
        Expr natT = tt.Const0("Nat"), intT = tt.Const0("Int");
        Expr ofNat = tt.Const0("Int.ofNat"), negSucc = tt.Const0("Int.negSucc"), succ = tt.Const0("Nat.succ");
        Expr add = tt.Const0("Int.add"), mul = tt.Const0("Int.mul"), neg = tt.Const0("Int.neg"), negOf = tt.Const0("Int.negOfNat");
        Expr nadd = tt.Const0("Nat.add"), nmul = tt.Const0("Nat.mul"), snn = tt.Const0("Int.subNatNat");
        Expr A1(Expr f, Expr a) => t.App(f, a);
        Expr A2(Expr f, Expr a, Expr b) => t.App(t.App(f, a), b);
        var pa = Placeholder(t);
        var pb = Placeholder(t);
        List<(Expr, string, Expr)> N1 = [(pa, "A", natT)], N2 = [(pa, "A", natT), (pb, "B", natT)];
        List<(Expr, string, Expr)> I1 = [(pa, "A", intT)], I2 = [(pa, "A", intT), (pb, "B", intT)];
        void Rule(string label, string comment, List<(Expr, string, Expr)> vars, Expr l, Expr r) => AddModel(label, comment, m.ProveDefEqIn(vars, l, r));
        void Member(string label, string comment, List<(Expr, string, Expr)> vars, Expr e) => AddModel(label, comment, m.ProveMemIn(vars, e));

        // Membership of the operations, by the model's typing.
        AddModel("lean-int-ty", "The model's Int is a type of Lean's Type.", m.ProveMemIn([], intT));
        Member("lean-int-negel", "Int.neg stays in the model's Int.", I1, A1(neg, pa));
        Member("lean-int-addel", "Int.add stays in the model's Int.", I2, A2(add, pa, pb));
        Member("lean-int-mulel", "Int.mul stays in the model's Int.", I2, A2(mul, pa, pb));
        Member("lean-int-negofnatel", "Int.negOfNat is in the model's Int.", N1, A1(negOf, pa));
        Member("lean-int-snnel", "Int.subNatNat is in the model's Int.", N2, A2(snn, pa, pb));
        Member("lean-nat-predel", "Nat.pred stays in the model's Nat.", N1, A1(tt.Const0("Nat.pred"), pa));

        // The constructors.
        foreach (var (ctor, label, tup, tag) in new[] { ("ofNat", "lean-int-ofnateq", (Func<string, string>)Tup0, "(/)"), ("negSucc", "lean-int-negsucceq", Tup1, "1o") })
        {
            string h = $"( U e. {D} /\\ A e. {Nat} )";
            string mpt = $"( x e. {Nat} |-> {tup("x")} )";
            Proof f1 = Use("fvmpt", SubEq("u", "U", $"( x e. ( lean.Nat ` u ) |-> {tup("x")} )"), Ax($"df-lean.Int.{ctor}"),
                UseS("mptex", [("x", "x"), ("B", tup("x"))], Fvex("lean.Nat", "U")));
            string rest = tag == "(/)" ? "<. A , (/) >." : "<. (/) , <. A , (/) >. >.";
            Proof f2 = Use("fvmpt", SubEq("x", "A", tup("x")), UseS("eqid", [("A", mpt)]), Opex(tag, rest));
            Proof e1 = Ce("( Y ` A )", Use("syl", Hyp(h, $"U e. {D}"), f1));
            Thm(label, $"The model's Int.{ctor} at the universe U.", Trans(e1, Use("syl", Hyp(h, $"A e. {Nat}"), f2)));
        }
        string u1 = $"U_ x e. {Nat} {{ {Tup0("x")} }}", u2 = $"U_ y e. {Nat} {{ {Tup1("y")} }}";
        foreach (var (label, ctorEq, tup, x, orc, uu) in new[] { ("lean-int-ofnatel", "lean-int-ofnateq", (Func<string, string>)Tup0, "x", "orcd", u1), ("lean-int-negsuccel", "lean-int-negsucceq", Tup1, "y", "olcd", u2) })
        {
            string h = $"( U e. {D} /\\ A e. {Nat} )";
            Proof hu = Hyp(h, $"U e. {D}"), ha = Hyp(h, $"A e. {Nat}");
            string tv = tup("A");
            Proof tvx = tup == Tup0 ? Opex("(/)", "<. A , (/) >.") : Opex("1o", "<. (/) , <. A , (/) >. >.");
            Proof sn = Imp(h, "snidg", [Lift(h, tvx)]);
            Proof ex = Imp(h, "rspcev", [ha, sn], closed: [SubBi(x, "A", $"{tv} e. {{ {tup(x)} }}")]);
            Proof inU = Use("sylibr", ex, UseS("eliun", [("A", tv), ("x", x), ("B", Nat), ("C", $"{{ {tup(x)} }}")]));
            Proof inUn = Use("sylibr", UseS(orc, [("ch", $"{tv} e. {(orc == "orcd" ? u2 : u1)}")], inU), UseS("elun", [("A", tv), ("B", u1), ("C", u2)]));
            Proof inInt = Use("eleqtrrd", inUn, Imp(h, "lean-Int-eq", [hu]));
            Thm(label, "A constructor's value is in the model's Int.", Use("eqeltrrd", Symm(Imp(h, ctorEq, [hu, ha])), inInt));
        }
        // Every element of the model's Int is ofNat or negSucc of the number read off it.
        {
            const string h0 = "( U e. lean.-tower /\\ X e. ( lean.Int ` U ) )";
            string h = ProofKit.Replace(h0, "lean.-tower", D);
            Proof hu = Hyp(h, $"U e. {D}");
            Proof inU = Rw(Hyp(h, $"X e. {IntT}"), Imp(h, "lean-Int-eq", [hu]));
            Proof disj = Use("sylib", inU, UseS("elun", [("A", "X"), ("B", u1), ("C", u2)]));
            string lt = $"( {P1("X")} e. {Nat} /\\ X = {OfN(P1("X"))} )", rt = $"( {P2("X")} e. {Nat} /\\ X = {NegS(P2("X"))} )";
            Proof Side(string x, Func<string, string> tup, Func<string, string> pr, Func<string, string, Proof, Proof> proj, string ctorEq, string uu)
            {
                string h2 = $"( ( {h} /\\ {x} e. {Nat} ) /\\ X e. {{ {tup(x)} }} )";
                Proof hu2 = Hyp(h2, $"U e. {D}");
                Proof xe = Imp(h2, "elsni", [Hyp(h2, $"X e. {{ {tup(x)} }}")]);
                Proof p = Trans(Ce(pr("Y"), xe), proj(h2, x, Lift(h2, UseS("vex", [("x", x)]))));      // pr X = x
                Proof mem = Use("eqeltrd", p, Hyp(h2, $"{x} e. {Nat}"));
                Proof xo = Trans(xe, Ce(tup("Y"), Symm(p)), Symm(Imp(h2, ctorEq, [hu2, mem])));
                Proof both = Use("jca", mem, xo);
                return Use("sylbid", Lift(h, UseS("eliun", [("A", "X"), ("x", x), ("B", Nat), ("C", $"{{ {tup(x)} }}")])),
                    Use("rexlimdva", Use("ex", both)));
            }
            Proof l = Use("syl6", Side("x", Tup0, P1, ProjOfN, "lean-int-ofnateq", u1), UseS("orc", [("ph", lt), ("ps", rt)]));
            Proof r = Use("syl6", Side("y", Tup1, P2, ProjNegS, "lean-int-negsucceq", u2), UseS("olc", [("ph", rt), ("ps", lt)]));
            Thm("lean-int-cases", "Every element of the model's Int is ofNat or negSucc of the number read off it.", Use("mpd", disj, Use("jaod", l, r)));
        }
        // G at the constructors.
        foreach (bool isNeg in new[] { false, true })
        {
            string h = $"( U e. {D} /\\ A e. {Nat} )";
            Proof hu = Hyp(h, $"U e. {D}"), ha = Hyp(h, $"A e. {Nat}");
            string c = isNeg ? NegS("A") : OfN("A"), tv = isNeg ? Tup1("A") : Tup0("A");
            Proof mem = Imp(h, isNeg ? "lean-int-negsuccel" : "lean-int-ofnatel", [hu, ha]);
            Proof cv = Lift(h, UseS("ifex", [("ph", $"( 1st ` {c} ) = (/)")], Fvex(F, P1(c)), UseS("negex", [("A", $"( {Fv(P2(c))} + 1 )")])));
            Proof fv = UseS("fvmptd3", [("F", Gi)], UseS("eqid", [("A", Gi)]), SubEq("x", c, GBody("x")), mem, cv);
            Proof ce = Imp(h, isNeg ? "lean-int-negsucceq" : "lean-int-ofnateq", [hu, ha]);
            Proof toT = Ce(ProofKit.Replace(GBody(c), c, "Y"), ce);
            string cond = $"( 1st ` {tv} ) = (/)";
            Proof av = Use("elexd", ha);
            Proof val;
            if (!isNeg)
            {
                Proof ift = Use("syl", First0(h, "A"), UseS("iftrue", [("ph", cond), ("A", Fv(P1(tv))), ("B", $"-u ( {Fv(P2(tv))} + 1 )")]));
                val = Trans(fv, toT, ift, Ce(Fv("Y"), ProjOfN(h, "A", av)));
                Thm("lean-int-gofnat", "G takes ofNat n to F n. G is the bridge from the model's Int to ZZ. Lean's Int has two constructors: ofNat n is the non-negative integer n, and negSucc n is the negative integer -(n+1).", val);
            }
            else
            {
                Proof notc = Use("mtbird", Lift(h, Use("neii", Use("1n0"))), UseS("eqeq1d", [("C", "(/)")], First1(h, "A")));
                Proof iff = Use("syl", notc, UseS("iffalse", [("ph", cond), ("A", Fv(P1(tv))), ("B", $"-u ( {Fv(P2(tv))} + 1 )")]));
                val = Trans(fv, toT, iff, Ce($"-u ( {Fv("Y")} + 1 )", ProjNegS(h, "A", av)));
                Thm("lean-int-gnegsucc", "G takes negSucc n to -u ( F n + 1 ). negSucc n stands for -(n+1), not -n: that way 0 has one representation, ofNat 0, and every integer has exactly one.", val);
            }
        }
        // G takes values in ZZ.
        {
            string h = $"( U e. {D} /\\ A e. {IntT} )";
            Proof hu = Hyp(h, $"U e. {D}");
            Proof p = ByCases(h, "A", hu, Hyp(h, $"A e. {IntT}"),
                (c, n) => Use("eqeltrd", GAt(c, "A", n, false, Hyp(c, $"U e. {D}")), Imp(c, "nn0z", [FIn(c, n, Hyp(c, $"U e. {D}"), Hyp(c, $"{n} e. {Nat}"))])),
                (c, n) =>
                {
                    Proof z = Imp(c, "nn0z", [FIn(c, n, Hyp(c, $"U e. {D}"), Hyp(c, $"{n} e. {Nat}"))]);
                    return Use("eqeltrd", GAt(c, "A", n, true, Hyp(c, $"U e. {D}")), Imp(c, "znegcl", [Imp(c, "peano2z", [z])]));
                });
            Thm("lean-int-gcl", "G takes the model's Int into ZZ. Unlike Nat, Lean's Int has negatives, so its set.mm counterpart is ZZ. With lean-int-ginj and lean-int-dinv, G is a bijection onto ZZ.", p);
        }
        IntInjective();
        IntPreimage();
        NatPred();

        // Int.negOfNat, and negation.
        Rule("lean-int-negofnat-zero", "Int.negOfNat 0 is 0, from its definition.", [], A1(negOf, tt.Const0("Nat.zero")), A1(ofNat, tt.Const0("Nat.zero")));
        Rule("lean-int-negofnat-succ", "Int.negOfNat (succ m) is negSucc m, from its definition.", N1, A1(negOf, A1(succ, pa)), A1(negSucc, pa));
        Rule("lean-int-neg-ofnat", "Int.neg (ofNat n) is negOfNat n, from its definition.", N1, A1(neg, A1(ofNat, pa)), A1(negOf, pa));
        Rule("lean-int-neg-negsucc", "Int.neg (negSucc n) is ofNat (succ n), from its definition.", N1, A1(neg, A1(negSucc, pa)), A1(ofNat, A1(succ, pa)));
        GNegOfNat();
        GNeg();
        GSubNatNat(tt);

        // Int.add and Int.mul at the constructors.
        Rule("lean-int-add-oo", "ofNat m + ofNat n = ofNat (m + n), from Int.add's definition.", N2, A2(add, A1(ofNat, pa), A1(ofNat, pb)), A1(ofNat, A2(nadd, pa, pb)));
        Rule("lean-int-add-on", "ofNat m + negSucc n = subNatNat m (succ n), from Int.add's definition.", N2, A2(add, A1(ofNat, pa), A1(negSucc, pb)), A2(snn, pa, A1(succ, pb)));
        Rule("lean-int-add-no", "negSucc m + ofNat n = subNatNat n (succ m), from Int.add's definition.", N2, A2(add, A1(negSucc, pa), A1(ofNat, pb)), A2(snn, pb, A1(succ, pa)));
        Rule("lean-int-add-nn", "negSucc m + negSucc n = negSucc (succ (m + n)), from Int.add's definition.", N2, A2(add, A1(negSucc, pa), A1(negSucc, pb)), A1(negSucc, A1(succ, A2(nadd, pa, pb))));
        Rule("lean-int-mul-oo", "ofNat m * ofNat n = ofNat (m * n), from Int.mul's definition.", N2, A2(mul, A1(ofNat, pa), A1(ofNat, pb)), A1(ofNat, A2(nmul, pa, pb)));
        Rule("lean-int-mul-on", "ofNat m * negSucc n = negOfNat (m * succ n), from Int.mul's definition.", N2, A2(mul, A1(ofNat, pa), A1(negSucc, pb)), A1(negOf, A2(nmul, pa, A1(succ, pb))));
        Rule("lean-int-mul-no", "negSucc m * ofNat n = negOfNat (succ m * n), from Int.mul's definition.", N2, A2(mul, A1(negSucc, pa), A1(ofNat, pb)), A1(negOf, A2(nmul, A1(succ, pa), pb)));
        Rule("lean-int-mul-nn", "negSucc m * negSucc n = ofNat (succ m * succ n), from Int.mul's definition.", N2, A2(mul, A1(negSucc, pa), A1(negSucc, pb)), A1(ofNat, A2(nmul, A1(succ, pa), A1(succ, pb))));
        GBinary(false);
        GBinary(true);

        // Order.
        Rule("lean-int-le-def", "a <= b on Int is NonNeg (b + -a), from the definitions.", I2,
            t.MkApp(tt.Const0("LE.le"), [intT, tt.Const0("Int.instLEInt"), pa, pb]), A1(tt.Const0("Int.NonNeg"), A2(add, pb, A1(neg, pa))));
        Rule("lean-int-lt-def", "a < b on Int is a + 1 <= b, from the definitions.", I2,
            t.MkApp(tt.Const0("LT.lt"), [intT, tt.Const0("Int.instLTInt"), pa, pb]),
            t.MkApp(tt.Const0("LE.le"), [intT, tt.Const0("Int.instLEInt"), A2(add, pa, A1(ofNat, t.Nat(1))), pb]));
        IntOrder();
    }

    // ---------------------------------------------------------------- one-to-one and onto

    private void IntInjective()
    {
        string h = $"( ( U e. {D} /\\ A e. {IntT} ) /\\ B e. {IntT} )";
        Proof hu = Hyp(h, $"U e. {D}");
        string eq = $"{Iv("A")} = {Iv("B")}";
        Proof fwd = ByCases(h, "A", hu, Hyp(h, $"A e. {IntT}"),
            (c, a) => ByCases(c, "B", Hyp(c, $"U e. {D}"), Hyp(c, $"B e. {IntT}"),
                (d, b) => SameCtor(d, a, b, false), (d, b) => MixedCtor(d, a, b, false)),
            (c, a) => ByCases(c, "B", Hyp(c, $"U e. {D}"), Hyp(c, $"B e. {IntT}"),
                (d, b) => MixedCtor(d, b, a, true), (d, b) => SameCtor(d, a, b, true)));
        Proof bwd = Lift(h, UseS("fveq2", [("A", "A"), ("B", "B"), ("F", Gi)]));
        Thm("lean-int-ginj", "G is one-to-one: two elements of the model's Int are equal when their values under G are.", Use("impbid", fwd, bwd));
    }

    /// <summary>( d -> ( G A = G B -> A = B ) ) when A and B come from the same constructor, at a and b.</summary>
    private Proof SameCtor(string d, string a, string b, bool neg)
    {
        Proof hu = Hyp(d, $"U e. {D}");
        string e = $"( {d} /\\ {Iv("A")} = {Iv("B")} )";
        Proof hue = Hyp(e, $"U e. {D}"), ma = Hyp(e, $"{a} e. {Nat}"), mb = Hyp(e, $"{b} e. {Nat}");
        Proof ga = GAt(e, "A", a, neg, hue), gb = GAt(e, "B", b, neg, hue);
        Proof vEq = Trans(Symm(ga), Hyp(e, $"{Iv("A")} = {Iv("B")}"), gb);
        Proof fEq;
        if (!neg)
        {
            fEq = vEq;
        }
        else
        {
            Proof ca = FCn(e, a, hue, ma), cb = FCn(e, b, hue, mb);
            Proof one = Lift(e, Use("ax-1cn"));
            Proof p1 = Use("mpbid", vEq, Imp(e, "neg11", [Imp(e, "peano2cn", [ca]), Imp(e, "peano2cn", [cb])]));
            fEq = Use("mpbid", p1, Imp(e, "addcan2", [ca, cb, one]));
        }
        Proof nEq = Use("mpbird", fEq, Imp(e, "lean-nat-eq", [hue, Use("jca", ma, mb)]));
        string ctor = neg ? NegS("Y") : OfN("Y");
        Proof r = Trans(Hyp(e, $"A = {(neg ? NegS(a) : OfN(a))}"), Ce(ctor, nEq), Symm(Hyp(e, $"B = {(neg ? NegS(b) : OfN(b))}")));
        return Use("ex", r);
    }

    /// <summary>( d -> ( G A = G B -> A = B ) ) when one is ofNat o and the other negSucc n: G of the first is >= 0, of the second &lt; 0.</summary>
    private Proof MixedCtor(string d, string o, string n, bool swapped)
    {
        Proof hu = Hyp(d, $"U e. {D}"), mo = Hyp(d, $"{o} e. {Nat}"), mn = Hyp(d, $"{n} e. {Nat}");
        string xo = swapped ? "B" : "A", xn = swapped ? "A" : "B";
        Proof go = GAt(d, xo, o, false, hu), gn = GAt(d, xn, n, true, hu);
        Proof foIn = FIn(d, o, hu, mo), fnIn = FIn(d, n, hu, mn);
        Proof ge = Use("breqtrrd", Imp(d, "nn0ge0", [foIn]), go);                         // 0 <_ G xo
        Proof re1 = Imp(d, "peano2re", [Imp(d, "nn0re", [fnIn])]);
        Proof pos = Imp(d, "nngt0", [Imp(d, "nn0p1nn", [fnIn])]);
        Proof neglt = Use("mpbid", pos, Imp(d, "lt0neg2", [re1]));                          // -u ( F n + 1 ) < 0
        Proof lt = Use("eqbrtrd", gn, neglt);                                              // G xn < 0
        Proof gnRe = Imp(d, "zre", [Imp(d, "lean-int-gcl", [hu, Hyp(d, $"{xn} e. {IntT}")])]);
        Proof notGe = Use("mpbid", lt, Use("ltnled", gnRe, Lift(d, Use("0re"))));          // -. 0 <_ G xn
        string eq = $"{Iv("A")} = {Iv("B")}";
        string e = $"( {d} /\\ {eq} )";
        Proof geE = UseS("adantr", [("ch", eq)], ge);
        Proof eqE = Hyp(e, eq);
        Proof bad = swapped ? Use("breqtrrd", geE, eqE) : Use("breqtrd", geE, eqE);   // 0 <_ G xn
        Proof notEq = Use("mtand", notGe, bad);
        return UseS("pm2.21d", [("ch", "A = B")], notEq);
    }

    private void IntPreimage()
    {
        string h = $"( U e. {D} /\\ A e. ZZ )";
        string k = $"( `' {F} ` A )", m = "( -u A - 1 )", k2 = $"( `' {F} ` {m} )";
        string goal = $"( {Dv("A")} e. {IntT} /\\ {Iv(Dv("A"))} = A )";
        Proof yes;
        {
            string c = $"( {h} /\\ 0 <_ A )";
            Proof hu = Hyp(c, $"U e. {D}");
            Proof n0 = Use("mpbir2and", Hyp(c, "A e. ZZ"), Hyp(c, "0 <_ A"), Lift(c, UseS("elnn0z", [("N", "A")])));
            Proof f1o = Imp(c, "lean-nat-f1o", [hu]);
            Proof kin = Imp(c, "ffvelcdm", [Imp(c, "f1of", [Imp(c, "f1ocnv", [f1o])]), n0]);
            Proof de = Use("syl", Hyp(c, "0 <_ A"), UseS("iftrue", [("ph", "0 <_ A"), ("A", OfN(k)), ("B", NegS(k2))]));
            Proof mem = Use("eqeltrrd", Symm(de), Imp(c, "lean-int-ofnatel", [hu, kin]));
            Proof val = Trans(Ce(Iv("Y"), de), Imp(c, "lean-int-gofnat", [hu, kin]), Imp(c, "f1ocnvfv2", [f1o, n0]));
            yes = Use("jca", mem, val);
        }
        Proof no;
        {
            string c = $"( {h} /\\ -. 0 <_ A )";
            Proof hu = Hyp(c, $"U e. {D}");
            Proof disj = Use("sylib", Hyp(c, "A e. ZZ"), UseS("elznn0nn", [("N", "A")]));
            Proof notN0 = Use("mtod", Hyp(c, "-. 0 <_ A"), Lift(c, UseS("nn0ge0", [("N", "A")])));
            Proof negNn = Use("simprd", Use("mpd", notN0, Use("ord", disj)));                  // -u A e. NN
            Proof mN0 = Imp(c, "nnm1nn0", [negNn]);
            Proof f1o = Imp(c, "lean-nat-f1o", [hu]);
            Proof kin = Imp(c, "ffvelcdm", [Imp(c, "f1of", [Imp(c, "f1ocnv", [f1o])]), mN0]);
            Proof de = Use("syl", Hyp(c, "-. 0 <_ A"), UseS("iffalse", [("ph", "0 <_ A"), ("A", OfN(k)), ("B", NegS(k2))]));
            Proof mem = Use("eqeltrrd", Symm(de), Imp(c, "lean-int-negsuccel", [hu, kin]));
            Proof acn = Imp(c, "zcn", [Hyp(c, "A e. ZZ")]);
            Proof v1 = Trans(Ce(Iv("Y"), de), Imp(c, "lean-int-gnegsucc", [hu, kin]),
                Ce("-u ( Y + 1 )", Imp(c, "f1ocnvfv2", [f1o, mN0])),
                Ce("-u Y", Imp(c, "npcan", [Use("negcld", acn), Lift(c, Use("ax-1cn"))])),
                Imp(c, "negneg", [acn]));
            no = Use("jca", mem, v1);
        }
        Thm("lean-int-dinv", "G is onto ZZ: every integer is G of an element of the model's Int, given explicitly.", Use("pm2.61dan", yes, no));
    }

    /// <summary>lean-nat-predex: a nonzero element of the model's Nat is a successor, of F⁻¹ ( F A - 1 ).</summary>
    private void NatPred()
    {
        string h = $"( ( U e. {D} /\\ A e. {Nat} ) /\\ {Fv("A")} =/= 0 )";
        Proof hu = Hyp(h, $"U e. {D}"), ha = Hyp(h, $"A e. {Nat}");
        Proof fa = FIn(h, "A", hu, ha);
        Proof nn = Use("mpbir2and", fa, Hyp(h, $"{Fv("A")} =/= 0"), Lift(h, UseS("elnnne0", [("N", Fv("A"))])));
        Proof m0 = Imp(h, "nnm1nn0", [nn]);
        Proof f1o = Imp(h, "lean-nat-f1o", [hu]);
        string mm = $"( `' {F} ` ( {Fv("A")} - 1 ) )";
        Proof min = Imp(h, "ffvelcdm", [Imp(h, "f1of", [Imp(h, "f1ocnv", [f1o])]), m0]);
        Proof fs = Trans(Imp(h, "lean-nat-fsucc", [hu, min]), Ce("( Y + 1 )", Imp(h, "f1ocnvfv2", [f1o, m0])),
            Imp(h, "npcan", [Imp(h, "nn0cn", [fa]), Lift(h, Use("ax-1cn"))]));                  // F ( succ M ) = F A
        Proof sIn = Imp(h, "lean-nat-succel", [hu, min]);
        Proof eq = Use("mpbird", Symm(fs), Imp(h, "lean-nat-eq", [hu, Use("jca", ha, sIn)]));
        Thm("lean-nat-predex", "A nonzero element of the model's Nat is the successor of F⁻¹ ( F A - 1 ).", Use("jca", min, eq));
    }

    private void GNegOfNat()
    {
        string h = $"( U e. {D} /\\ A e. {Nat} )";
        string goal = $"{Iv($"( {INegOf} ` A )")} = -u {Fv("A")}";
        Proof zero;
        {
            string c = $"( {h} /\\ {Fv("A")} = 0 )";
            Proof hu = Hyp(c, $"U e. {D}"), ha = Hyp(c, $"A e. {Nat}");
            Proof z = Imp(c, "lean-nat-zeroel", [hu]), fz = Imp(c, "lean-nat-fzero", [hu]);
            Proof az = Use("mpbird", Trans(Hyp(c, $"{Fv("A")} = 0"), Symm(fz)), Imp(c, "lean-nat-eq", [hu, Use("jca", ha, z)]));
            Proof l = Trans(Ce(Iv($"( {INegOf} ` Y )"), az), Ce(Iv("Y"), Imp(c, "lean-int-negofnat-zero", [hu])),
                Imp(c, "lean-int-gofnat", [hu, z]), fz);
            Proof r = Trans(Ce("-u Y", Hyp(c, $"{Fv("A")} = 0")), Lift(c, Use("neg0")));
            zero = Trans(l, Symm(r));
        }
        Proof succ;
        {
            string c = $"( {h} /\\ -. {Fv("A")} = 0 )";
            Proof hu = Hyp(c, $"U e. {D}"), ha = Hyp(c, $"A e. {Nat}");
            Proof pe = Imp(c, "lean-nat-predex", [Use("jca", Use("jca", hu, ha), Use("neqned", Hyp(c, $"-. {Fv("A")} = 0")))]);
            Proof min = Use("simpld", pe), ae = Use("simprd", pe);
            string mm = $"( `' {F} ` ( {Fv("A")} - 1 ) )";
            Proof l = Trans(Ce(Iv($"( {INegOf} ` Y )"), ae), Ce(Iv("Y"), Imp(c, "lean-int-negofnat-succ", [hu, min])),
                Imp(c, "lean-int-gnegsucc", [hu, min]));                                       // = -u ( F M + 1 )
            Proof fa = Trans(Ce(Fv("Y"), ae), Imp(c, "lean-nat-fsucc", [hu, min]));            // F A = F M + 1
            succ = Trans(l, Symm(Ce("-u Y", fa)));
        }
        Thm("lean-int-gnegofnat", "G takes negOfNat n to -u F n.", Use("pm2.61dan", zero, succ));
    }

    private void GNeg()
    {
        string h = $"( U e. {D} /\\ A e. {IntT} )";
        Proof hu = Hyp(h, $"U e. {D}");
        Proof p = ByCases(h, "A", hu, Hyp(h, $"A e. {IntT}"),
            (c, a) =>
            {
                Proof hc = Hyp(c, $"U e. {D}"), ma = Hyp(c, $"{a} e. {Nat}");
                Proof ne = Trans(Ce($"( {INeg} ` Y )", Hyp(c, $"A = {OfN(a)}")), Imp(c, "lean-int-neg-ofnat", [hc, ma]));
                Proof g = Trans(Ce(Iv("Y"), ne), Imp(c, "lean-int-gnegofnat", [hc, ma]));
                return Trans(g, Symm(Ce("-u Y", GAt(c, "A", a, false, hc))));
            },
            (c, a) =>
            {
                Proof hc = Hyp(c, $"U e. {D}"), ma = Hyp(c, $"{a} e. {Nat}");
                Proof ne = Trans(Ce($"( {INeg} ` Y )", Hyp(c, $"A = {NegS(a)}")), Imp(c, "lean-int-neg-negsucc", [hc, ma]));
                Proof sIn = Imp(c, "lean-nat-succel", [hc, ma]);
                Proof g = Trans(Ce(Iv("Y"), ne), Imp(c, "lean-int-gofnat", [hc, sIn]), Imp(c, "lean-nat-fsucc", [hc, ma]));
                Proof r = Trans(Ce("-u Y", GAt(c, "A", a, true, hc)), Imp(c, "negneg", [Imp(c, "peano2cn", [FCn(c, a, hc, ma)])]));
                return Trans(g, Symm(r));
            });
        Thm("lean-int-gneg", "Bridge: Lean's Int.neg is -u through G.", p);
    }

    /// <summary>( h -> lhs = rhs ) from |- ( h -> (/) e. ⟦@Eq T l r⟧ ), ⟦l⟧ = lhs and ⟦r⟧ = rhs, both in T, T a type (tyMem).</summary>
    private Proof EqHoldsIn(string h, Proof inEq, Proof dl, Proof dr, Proof lm, Proof rm, Proof tyMem, Proof hu)
    {
        Proof lmI = Use("eqeltrrd", Symm(dl), lm), rmI = Use("eqeltrrd", Symm(dr), rm);
        Proof eqv = Imp(h, "lean-Eq.u1-eq", [Use("jca", Use("jca", Use("jca", hu, tyMem), lmI), rmI)]);
        Proof holds = Rw(inEq, eqv);
        string cond = _k.Split(ProofKit.Of(holds)).X;
        string rEqL = _pr.Render(ProofKit.Child(ProofKit.Child(_k.Wff(cond), "B"), "ph"));
        Proof rl = Use("sylib", holds, UseS("lean-prop", [("ph", rEqL)]));
        return Trans(Symm(dl), Symm(rl), dr);
    }

    /// <summary>lean-int-gsubnn: G ( subNatNat A B ) = F A - F B, from Lean's Int.subNatNat_of_le and Int.subNatNat_of_lt.</summary>
    private void GSubNatNat(TheoremTranslator tt)
    {
        Terms t = tt.Terms;
        var ops = new Ops(t);
        foreach (string n in new[] { "Int.subNatNat_of_le", "Int.subNatNat_of_lt", "Nat.succ_pred_eq_of_pos" })
        {
            EnsureLeanThm(tt, n);
        }
        Expr natT = tt.Const0("Nat");
        Expr ofNat = tt.Const0("Int.ofNat"), negSucc = tt.Const0("Int.negSucc"), nsub = tt.Const0("Nat.sub"), pred = tt.Const0("Nat.pred");
        var (ls, lp) = tt.ProveDefEq([natT, natT], v => { var e = Conclusion(ops, tt.Type0("Int.subNatNat_of_le"), v); return (e[2], t.App(ofNat, t.App(t.App(nsub, v[0]), v[1]))); });
        Add("lean-int-snn-le-rhs", "Int.subNatNat_of_le's right side, ↑(m - n), unfolded to ofNat (Nat.sub m n).", ls, lp, Required(lp));
        var (gs, gp) = tt.ProveDefEq([natT, natT], v => { var e = Conclusion(ops, tt.Type0("Int.subNatNat_of_lt"), v); return (e[2], t.App(negSucc, t.App(pred, t.App(t.App(nsub, v[1]), v[0])))); });
        Add("lean-int-snn-lt-rhs", "Int.subNatNat_of_lt's right side unfolded to negSucc (pred (Nat.sub n m)).", gs, gp, Required(gp));
        Expr snnC = tt.Const0("Int.subNatNat"), succC = tt.Const0("Nat.succ");
        foreach (var (thm, lbl) in new[] { ("Int.subNatNat_of_le", "lean-int-snn-le-lhs"), ("Int.subNatNat_of_lt", "lean-int-snn-lt-lhs") })
        {
            var (xs, xp) = tt.ProveDefEq([natT, natT], v => { var e = Conclusion(ops, tt.Type0(thm), v); return (e[1], t.App(t.App(snnC, v[0]), v[1])); });
            Add(lbl, $"{thm}'s left side, subNatNat m n.", xs, xp, Required(xp));
        }
        {
            var (xs, xp) = tt.ProveDefEq([natT], v => { var e = Conclusion(ops, tt.Type0("Nat.succ_pred_eq_of_pos"), v); return (e[1], t.App(succC, t.App(pred, v[0]))); });
            Add("lean-nat-succpred-lhs", "Nat.succ_pred_eq_of_pos's left side, succ (pred n).", xs, xp, Required(xp));
            var (ys, yp) = tt.ProveDefEq([natT], v => { var e = Conclusion(ops, tt.Type0("Nat.succ_pred_eq_of_pos"), v); return (e[2], v[0]); });
            Add("lean-nat-succpred-rhs", "Nat.succ_pred_eq_of_pos's right side, n.", ys, yp, Required(yp));
        }

        string h = $"( U e. {D} /\\ ( A e. {Nat} /\\ B e. {Nat} ) )";
        string fA = Fv("A"), fB = Fv("B");
        string c0 = $"{fB} <_ {fA}";
        string snnAB = Bin(ISnn, "A", "B");
        Proof le;
        {
            string c = $"( {h} /\\ {c0} )";
            Proof hu = Hyp(c, $"U e. {D}"), ha = Hyp(c, $"A e. {Nat}"), hb = Hyp(c, $"B e. {Nat}");
            Proof ctx = Use("jca", Use("jca", hu, ha), hb);
            Proof hle = Use("mpbird", Hyp(c, c0), Imp(c, "lean-nat-le", [hu, Use("jca", hb, ha)]));
            Proof inEq = Imp(c, "lean-thm-Int.subNatNat_of_le", [Use("jca", ctx, hle)]);
            Proof dl = Imp(c, "lean-int-snn-le-lhs", [ctx]), dr = Imp(c, "lean-int-snn-le-rhs", [ctx]);
            Proof sIn = Mem(c, SubOf("A", "B"), hu);
            Proof eq = EqHoldsIn(c, inEq, dl, dr, Imp(c, "lean-int-snnel", [ctx]), Imp(c, "lean-int-ofnatel", [hu, sIn]), Imp(c, "lean-int-ty", [hu]), hu);
            Proof sub = Imp(c, "lean-nat-sub", [hu, Use("jca", ha, hb)]);
            Proof ift = Use("syl", Hyp(c, c0), UseS("iftrue", [("ph", c0), ("A", $"( {fA} - {fB} )"), ("B", "0")]));
            le = Trans(Ce(Iv("Y"), eq), Imp(c, "lean-int-gofnat", [hu, sIn]), sub, ift);
        }
        Proof lt;
        {
            string c = $"( {h} /\\ -. {c0} )";
            Proof hu = Hyp(c, $"U e. {D}"), ha = Hyp(c, $"A e. {Nat}"), hb = Hyp(c, $"B e. {Nat}");
            Proof ctx = Use("jca", Use("jca", hu, ha), hb);
            Proof aRe = Imp(c, "nn0re", [FIn(c, "A", hu, ha)]), bRe = Imp(c, "nn0re", [FIn(c, "B", hu, hb)]);
            Proof abLt = Use("mpbird", Hyp(c, $"-. {c0}"), Imp(c, "ltnle", [aRe, bRe]));          // F A < F B
            Proof hlt = Use("mpbird", abLt, Imp(c, "lean-nat-lt", [hu, Use("jca", ha, hb)]));
            Proof inEq = Imp(c, "lean-thm-Int.subNatNat_of_lt", [Use("jca", ctx, hlt)]);
            string x = SubOf("B", "A"), px = $"( ( lean.Nat.pred ` U ) ` {x} )";
            Proof xIn = Mem(c, x, hu);
            Proof pIn = Imp(c, "lean-nat-predel", [hu, xIn]);
            Proof dl = Imp(c, "lean-int-snn-lt-lhs", [ctx]), dr = Imp(c, "lean-int-snn-lt-rhs", [ctx]);
            Proof eq = EqHoldsIn(c, inEq, dl, dr, Imp(c, "lean-int-snnel", [ctx]), Imp(c, "lean-int-negsuccel", [hu, pIn]), Imp(c, "lean-int-ty", [hu]), hu);
            // F x = F B - F A, and 0 < F x.
            Proof ab = Use("ltled", aRe, bRe, abLt);
            string c1 = $"{fA} <_ {fB}";
            Proof fx = Trans(Imp(c, "lean-nat-sub", [hu, Use("jca", hb, ha)]),
                Use("syl", ab, UseS("iftrue", [("ph", c1), ("A", $"( {fB} - {fA} )"), ("B", "0")])));
            Proof zd = Imp(c, "lean-nat-sub-zerodef", [ctx]);                                      // ⟦0⟧ = zero
            Proof z0 = Use("eqeltrrd", Symm(zd), Imp(c, "lean-nat-zeroel", [hu]));
            Proof ltIff = Imp(c, "lean-nat-lt", [hu, Use("jca", z0, xIn)]);
            Proof f0 = Trans(Ce(Fv("Y"), zd), Imp(c, "lean-nat-fzero", [hu]));
            Proof pos = Use("mpbid", abLt, Imp(c, "posdif", [aRe, bRe]));                            // 0 < F B - F A
            Proof hpos = Use("mpbird", Use("mpbird", pos, UseS("breq12d", [("R", "<")], f0, fx)), ltIff);
            Proof inEq2 = Imp(c, "lean-thm-Nat.succ_pred_eq_of_pos", [Use("jca", Use("jca", hu, xIn), hpos)]);
            string sp = Succ(px);
            Proof eq2 = EqHoldsIn(c, inEq2, Imp(c, "lean-nat-succpred-lhs", [hu, xIn]), Imp(c, "lean-nat-succpred-rhs", [hu, xIn]),
                Imp(c, "lean-nat-succel", [hu, pIn]), xIn, Imp(c, "lean-ty-Nat", [hu]), hu);
            Proof fsp = Trans(Symm(Imp(c, "lean-nat-fsucc", [hu, pIn])), Ce(Fv("Y"), eq2), fx);       // F ( pred x ) + 1 = F B - F A
            Proof g = Trans(Ce(Iv("Y"), eq), Imp(c, "lean-int-gnegsucc", [hu, pIn]), Ce("-u Y", fsp),
                Imp(c, "negsubdi2", [Imp(c, "recn", [bRe]), Imp(c, "recn", [aRe])]));
            lt = g;
        }
        Thm("lean-int-gsubnn", "G takes subNatNat m n to F m - F n. subNatNat is the true difference of two naturals, as an integer: it can be negative, unlike Nat's own - , which stops at 0 (lean-nat-sub). From Lean's Int.subNatNat_of_le and Int.subNatNat_of_lt.", Use("pm2.61dan", le, lt));
    }

    /// <summary>( c -> ( G ` x ) = value ) for x built from ofNat, negSucc, negOfNat and subNatNat of Nat terms.</summary>
    private Proof GVal(string c, string x, Proof hu)
    {
        SyntaxTree n = _k.Tree("class", x.Split(' '));
        if (n.Rule.Label == "cfv")
        {
            string f = _pr.Render(n.Children[1]), arg = _pr.Render(n.Children[0]);
            Proof mem = Mem(c, arg, hu);
            switch (f)
            {
                case "( lean.Int.ofNat ` U )":
                    return Trans(Imp(c, "lean-int-gofnat", [hu, mem]), FVal(c, arg, hu));
                case "( lean.Int.negSucc ` U )":
                    return Trans(Imp(c, "lean-int-gnegsucc", [hu, mem]), Ce("-u ( Y + 1 )", FVal(c, arg, hu)));
                case INegOf:
                    return Trans(Imp(c, "lean-int-gnegofnat", [hu, mem]), Ce("-u Y", FVal(c, arg, hu)));
            }
            SyntaxTree g = n.Children[1];
            if (g.Rule.Label == "cfv" && _pr.Render(g.Children[1]) == ISnn)
            {
                string a = _pr.Render(g.Children[0]);
                Proof ma = Mem(c, a, hu);
                Proof s = Imp(c, "lean-int-gsubnn", [hu, Use("jca", ma, mem)]);
                Proof fa = FVal(c, a, hu), fb = FVal(c, arg, hu);
                return Trans(s, UseS("oveq12d", [("F", "-")], fa, fb));
            }
        }
        throw new InvalidOperationException($"GVal: no rule for {x}");
    }

    /// <summary>lean-int-gadd (or lean-int-gmul): G ( A + B ) = G A + G B, by cases on A and B and the computation rules.</summary>
    private void GBinary(bool isMul)
    {
        string op = isMul ? IMul : IAdd, rel = isMul ? "x." : "+", tag = isMul ? "mul" : "add";
        string h = $"( ( U e. {D} /\\ A e. {IntT} ) /\\ B e. {IntT} )";
        Proof hu = Hyp(h, $"U e. {D}");
        Proof Case(string d, string a, string b, bool na, bool nb)
        {
            Proof hd = Hyp(d, $"U e. {D}"), ma = Hyp(d, $"{a} e. {Nat}"), mb = Hyp(d, $"{b} e. {Nat}");
            string ca = na ? NegS(a) : OfN(a), cb = nb ? NegS(b) : OfN(b);
            Proof lhs = Trans(Ce($"( ( {op} ` Y ) ` B )", Hyp(d, $"A = {ca}")), Ce($"( ( {op} ` {ca} ) ` Y )", Hyp(d, $"B = {cb}")));
            string rule = $"lean-int-{tag}-{(na ? "n" : "o")}{(nb ? "n" : "o")}";
            Proof r = Imp(d, rule, [Use("jca", Use("jca", hd, ma), mb)]);
            string rhs = Rhs(r);
            Proof g = Trans(Ce(Iv("Y"), Trans(lhs, r)), GVal(d, rhs, hd));                          // G ( A op B ) = value
            Proof ga = GAt(d, "A", a, na, hd), gb = GAt(d, "B", b, nb, hd);
            Proof sum = UseS("oveq12d", [("F", rel)], ga, gb);                                      // ( G A op G B ) = ( va op vb )
            Proof fa = FCn(d, a, hd, ma), fb = FCn(d, b, hd, mb);
            Proof one = Lift(d, Use("ax-1cn"));
            Proof fa1 = Imp(d, "peano2cn", [fa]), fb1 = Imp(d, "peano2cn", [fb]);
            Proof alg;   // value = ( va op vb )
            if (!isMul)
            {
                alg = (na, nb) switch
                {
                    (false, false) => _k.Refl(d, Rhs(g)),
                    (false, true) => Symm(Imp(d, "negsub", [fa, fb1])),
                    (true, false) => Trans(Symm(Imp(d, "negsub", [fb, fa1])), Imp(d, "addcom", [fb, Use("negcld", fa1)])),
                    _ => Symm(Trans(Symm(Imp(d, "negdi", [fa1, fb1])), Ce("-u Y", Trans(Symm(Imp(d, "addass", [fa1, fb, one])),
                        Ce("( Y + 1 )", Imp(d, "add32", [fa, one, fb])))))),
                };
            }
            else
            {
                alg = (na, nb) switch
                {
                    (false, false) => _k.Refl(d, Rhs(g)),
                    (false, true) => Symm(Imp(d, "mulneg2", [fa, fb1])),
                    (true, false) => Symm(Imp(d, "mulneg1", [fa1, fb])),
                    _ => Symm(Imp(d, "mul2neg", [fa1, fb1])),
                };
            }
            return Trans(g, alg, Symm(sum));
        }
        Proof p = ByCases(h, "A", hu, Hyp(h, $"A e. {IntT}"),
            (c, a) => ByCases(c, "B", Hyp(c, $"U e. {D}"), Hyp(c, $"B e. {IntT}"), (d, b) => Case(d, a, b, false, false), (d, b) => Case(d, a, b, false, true)),
            (c, a) => ByCases(c, "B", Hyp(c, $"U e. {D}"), Hyp(c, $"B e. {IntT}"), (d, b) => Case(d, a, b, true, false), (d, b) => Case(d, a, b, true, true)));
        Thm($"lean-int-g{tag}", $"Bridge: Lean's Int.{tag} is {rel} through G.", p);
    }

    private void IntOrder()
    {
        // NonNeg x holds exactly when 0 <_ G x.
        {
            string h = $"( U e. {D} /\\ A e. {IntT} )";
            Proof hu = Hyp(h, $"U e. {D}"), hA = Hyp(h, $"A e. {IntT}");
            Proof nn = Imp(h, "lean-Int.NonNeg-eq", [Use("jca", hu, hA)]);
            string cond = _pr.Render(ProofKit.Child(_k.Tree("class", Rhs(nn).Split(' ')), "ph"));   // E. y e. N A = ( ofNat ` y )
            SyntaxTree cw = _k.Wff(cond);
            string y = _pr.Render(ProofKit.Child(cw, "x")), body = _pr.Render(ProofKit.Child(cw, "ph"));
            Proof s1 = UseS("eleq2d", [("C", "(/)")], nn);
            Proof s2 = Lift(h, UseS("lean-prop", [("ph", cond)]));
            Proof s3 = ByCases(h, "A", hu, hA,
                (c, a) =>
                {
                    Proof hc = Hyp(c, $"U e. {D}"), ma = Hyp(c, $"{a} e. {Nat}");
                    Proof ex = Imp(c, "rspcev", [ma, Hyp(c, $"A = {OfN(a)}")], closed: [SubBi(y, a, body)]);
                    Proof ge = Use("breqtrrd", Imp(c, "nn0ge0", [FIn(c, a, hc, ma)]), GAt(c, "A", a, false, hc));
                    return Use("2thd", ex, ge);
                },
                (c, a) =>
                {
                    Proof hc = Hyp(c, $"U e. {D}"), ma = Hyp(c, $"{a} e. {Nat}");
                    string c1 = $"( {c} /\\ {y} e. {Nat} )", c2 = $"( {c1} /\\ {body} )";
                    Proof h2 = Hyp(c2, $"U e. {D}");
                    Proof one = Trans(Symm(First1(c2, a)), Symm(Ce("( 1st ` Y )", Trans(Hyp(c2, $"A = {NegS(a)}"), Imp(c2, "lean-int-negsucceq", [h2, Hyp(c2, $"{a} e. {Nat}")])))),
                        Ce("( 1st ` Y )", Trans(Hyp(c2, body), Imp(c2, "lean-int-ofnateq", [h2, Hyp(c2, $"{y} e. {Nat}")]))), First0(c2, y));   // 1o = (/)
                    Proof notEq = Use("mtand", Lift(c1, Use("neii", Use("1n0"))), one);
                    Proof notEx = Use("sylib", Use("ralrimiva", notEq), UseS("ralnex", [("x", y), ("A", Nat), ("ph", body)]));
                    Proof fIn = FIn(c, a, hc, ma);
                    Proof re1 = Imp(c, "peano2re", [Imp(c, "nn0re", [fIn])]);
                    Proof neglt = Use("mpbid", Imp(c, "nngt0", [Imp(c, "nn0p1nn", [fIn])]), Imp(c, "lt0neg2", [re1]));
                    Proof lt = Use("eqbrtrd", GAt(c, "A", a, true, hc), neglt);
                    Proof gRe = Imp(c, "zre", [Imp(c, "lean-int-gcl", [hc, Hyp(c, $"A e. {IntT}")])]);
                    Proof notGe = Use("mpbid", lt, Use("ltnled", gRe, Lift(c, Use("0re"))));
                    return Use("2falsed", notEx, notGe);
                });
            Thm("lean-int-nonneg", "Lean's Int.NonNeg in the model is 0 <_ through G.", Bi(s1, s2, s3));
        }
        // <= and <.
        {
            string h = $"( ( U e. {D} /\\ A e. {IntT} ) /\\ B e. {IntT} )";
            Proof hu = Hyp(h, $"U e. {D}"), ha = Hyp(h, $"A e. {IntT}"), hb = Hyp(h, $"B e. {IntT}");
            Proof ctx = Use("jca", Use("jca", hu, ha), hb);
            Proof d = Imp(h, "lean-int-le-def", [ctx]);
            string x = Bin(IAdd, "B", $"( {INeg} ` A )");
            Proof negIn = Imp(h, "lean-int-negel", [Use("jca", hu, ha)]);
            Proof xIn = Imp(h, "lean-int-addel", [Use("jca", Use("jca", hu, hb), negIn)]);
            Proof s1 = UseS("eleq2d", [("C", "(/)")], d);
            Proof s2 = Imp(h, "lean-int-nonneg", [hu, xIn]);
            Proof gA = Imp(h, "lean-int-gcl", [hu, ha]), gB = Imp(h, "lean-int-gcl", [hu, hb]);
            Proof gx = Trans(Imp(h, "lean-int-gadd", [Use("jca", Use("jca", hu, hb), negIn)]), Ce($"( {Iv("B")} + Y )", Imp(h, "lean-int-gneg", [hu, ha])),
                Imp(h, "negsub", [Imp(h, "zcn", [gB]), Imp(h, "zcn", [gA])]));
            Proof s3 = UseS("breq2d", [("R", "<_"), ("C", "0")], gx);
            Proof s4 = Imp(h, "subge0", [Imp(h, "zre", [gB]), Imp(h, "zre", [gA])]);
            Thm("lean-int-le", "Bridge: Lean's <= on the model's Int is <_ through G.", Bi(s1, s2, s3, s4));

            Proof dl = Imp(h, "lean-int-lt-def", [ctx]);
            string one = Lt(Ofn("1"));
            Proof oneIn = Imp(h, "lean-nat-litnumel", [hu, Lift(h, Use("1nn0"))]);
            Proof oIn = Imp(h, "lean-int-ofnatel", [hu, oneIn]);
            Proof yIn = Imp(h, "lean-int-addel", [Use("jca", Use("jca", hu, ha), oIn)]);
            Proof t1 = UseS("eleq2d", [("C", "(/)")], dl);
            Proof t2 = Imp(h, "lean-int-le", [Use("jca", Use("jca", hu, yIn), hb)]);
            Proof gy = Trans(Imp(h, "lean-int-gadd", [Use("jca", Use("jca", hu, ha), oIn)]),
                Ce($"( {Iv("A")} + Y )", Trans(Imp(h, "lean-int-gofnat", [hu, oneIn]), Lift(h, Imp(null, "lean-nat-flitnum", [Use("1nn0")])))));
            Proof t3 = UseS("breq1d", [("R", "<_"), ("C", Iv("B"))], gy);
            Proof t4 = Use("bicomd", Imp(h, "zltp1le", [gA, gB]));
            Thm("lean-int-lt", "Bridge: Lean's < on the model's Int is < through G.", Bi(t1, t2, t3, t4));
        }
    }

    // ---------------------------------------------------------------- Lean's Int theorems in ZZ

    private Expr IntNf(TheoremTranslator tt, Expr e)
    {
        Terms t = tt.Terms;
        Expr add = tt.Const0("Int.add"), mul = tt.Const0("Int.mul"), neg = tt.Const0("Int.neg"), ofNat = tt.Const0("Int.ofNat");
        Expr h = Ops.Spine(e, out List<Expr> a);
        string hn = h is Const c ? $"{c.Name}" : "";
        return (h, hn, a.Count) switch
        {
            (FVar, _, 0) => e,
            (_, "Int.add", 2) => t.App(t.App(add, IntNf(tt, a[0])), IntNf(tt, a[1])),
            (_, "HAdd.hAdd.{0,0,0}", 6) => t.App(t.App(add, IntNf(tt, a[4])), IntNf(tt, a[5])),
            (_, "Int.mul", 2) => t.App(t.App(mul, IntNf(tt, a[0])), IntNf(tt, a[1])),
            (_, "HMul.hMul.{0,0,0}", 6) => t.App(t.App(mul, IntNf(tt, a[4])), IntNf(tt, a[5])),
            (_, "Int.neg", 1) => t.App(neg, IntNf(tt, a[0])),
            (_, "Neg.neg.{0}", 3) => t.App(neg, IntNf(tt, a[2])),
            (_, "HSub.hSub.{0,0,0}", 6) => t.App(t.App(add, IntNf(tt, a[4])), t.App(neg, IntNf(tt, a[5]))),
            (_, "OfNat.ofNat.{0}", 3) when a[1] is NatLit l && l.Value <= 9 => t.App(ofNat, t.Nat(l.Value)),
            (_, "Int.ofNat", 1) when a[0] is NatLit l && l.Value <= 9 => e,
            _ => throw new Model.Refused($"restating: {e} is not built from Int's +, *, -, literals and variables"),
        };
    }

    private static string? Digit(string natText)
    {
        for (int d = 0; d <= 9; d++)
        {
            if (natText == Lt(Ofn($"{d}")))
            {
                return $"{d}";
            }
        }
        return null;
    }

    private Proof IntMem(string ph, string x, Proof hu)
    {
        SyntaxTree n = _k.Tree("class", x.Split(' '));
        if (n.Rule.Label == "cfv")
        {
            string f = _pr.Render(n.Children[1]), arg = _pr.Render(n.Children[0]);
            if (f == "( lean.Int.ofNat ` U )")
            {
                Proof mem = Digit(arg) is string d ? Imp(ph, "lean-nat-litnumel", [hu, Lift(ph, Use($"{d}nn0"))]) : Mem(ph, arg, hu);
                return Imp(ph, "lean-int-ofnatel", [hu, mem]);
            }
            if (f == INeg)
            {
                return Imp(ph, "lean-int-negel", [Use("jca", hu, IntMem(ph, arg, hu))]);
            }
            SyntaxTree g = n.Children[1];
            if (g.Rule.Label == "cfv" && _pr.Render(g.Children[1]) is IAdd or IMul)
            {
                string op = _pr.Render(g.Children[1]), a = _pr.Render(g.Children[0]);
                return Imp(ph, op == IAdd ? "lean-int-addel" : "lean-int-mulel", [Use("jca", Use("jca", hu, IntMem(ph, a, hu)), IntMem(ph, arg, hu))]);
            }
        }
        return Hyp(ph, $"{x} e. {IntT}");
    }

    private Proof IntGV(string ph, string x, Proof hu)
    {
        SyntaxTree n = _k.Tree("class", x.Split(' '));
        if (n.Rule.Label == "cfv")
        {
            string f = _pr.Render(n.Children[1]), arg = _pr.Render(n.Children[0]);
            if (f == "( lean.Int.ofNat ` U )" && Digit(arg) is string d)
            {
                Proof mem = Imp(ph, "lean-nat-litnumel", [hu, Lift(ph, Use($"{d}nn0"))]);
                return Trans(Imp(ph, "lean-int-gofnat", [hu, mem]), Lift(ph, Imp(null, "lean-nat-flitnum", [Use($"{d}nn0")])));
            }
            if (f == INeg)
            {
                return Trans(Imp(ph, "lean-int-gneg", [hu, IntMem(ph, arg, hu)]), Ce("-u Y", IntGV(ph, arg, hu)));
            }
            SyntaxTree g = n.Children[1];
            if (g.Rule.Label == "cfv" && _pr.Render(g.Children[1]) is IAdd or IMul)
            {
                string op = _pr.Render(g.Children[1]), a = _pr.Render(g.Children[0]);
                Proof s = Imp(ph, op == IAdd ? "lean-int-gadd" : "lean-int-gmul", [Use("jca", Use("jca", hu, IntMem(ph, a, hu)), IntMem(ph, arg, hu))]);
                return Trans(s, UseS("oveq12d", [("F", op == IAdd ? "+" : "x.")], IntGV(ph, a, hu), IntGV(ph, arg, hu)));
            }
        }
        return _k.Refl(ph, Iv(x));
    }

    /// <summary>
    /// A Lean theorem about Int, ∀ (a b … : Int), l = r (or ≤, &lt;) with l and r built from +, *, -, literals and the
    /// variables, proved through the model and restated in ZZ: lean-int-T through G, then lean-zz-T for A B … in ZZ.
    /// </summary>
    public void IntRestate(TheoremTranslator tt, string name)
    {
        Terms t = tt.Terms;
        var ops = new Ops(t);
        Model m = tt.Model;
        string lp = Model.LabelOf(t.Of(name));
        EnsureLeanThm(tt, name);
        Expr intT = tt.Const0("Int");
        Expr ty = tt.Type0(name);
        var vars = new List<(Expr, string, Expr)>();
        Expr body = ty;
        while (body is Binder { IsPi: true } pb)
        {
            if (!IsNatOr(pb.Domain, intT))
            {
                throw new Model.Refused($"{name}: restating needs every binder in Int, not {pb.Domain}");
            }
            Expr fv = Placeholder(t);
            vars.Add((fv, ((char)('A' + vars.Count)).ToString(), intT));
            body = ops.Instantiate(pb.Body, [fv]);
        }
        Expr head = Ops.Spine(body, out List<Expr> a);
        string hn = head is Const c ? $"{c.Name}" : "";
        (string kind, Expr l, Expr r) = hn switch
        {
            _ when hn.StartsWith("Eq.{", StringComparison.Ordinal) && a.Count == 3 => ("eq", a[1], a[2]),
            "LE.le.{0}" when a.Count == 4 => ("le", a[2], a[3]),
            "LT.lt.{0}" when a.Count == 4 => ("lt", a[2], a[3]),
            _ => throw new Model.Refused($"{name}: restating needs an equation or an inequality on Int"),
        };
        string ph = m.ContextText(vars);
        Proof hu = Hyp(ph, $"U e. {D}");
        Proof dl = m.ProveDefEqIn(vars, l, IntNf(tt, l)), dr = m.ProveDefEqIn(vars, r, IntNf(tt, r));
        string nfl = Rhs(dl), nfr = Rhs(dr);
        Proof lm = IntMem(ph, nfl, hu), rm = IntMem(ph, nfr, hu);
        Proof thm = Use($"lean-thm-{lp}");
        Proof model;
        if (kind == "eq")
        {
            Proof e = EqHoldsIn(ph, thm, dl, dr, lm, rm, Imp(ph, "lean-int-ty", [hu]), hu);
            model = Trans(Symm(IntGV(ph, nfl, hu)), Ce(Iv("Y"), e), IntGV(ph, nfr, hu));
        }
        else
        {
            string tm = m.Translate(vars, body);
            SyntaxTree n = _k.Tree("class", tm.Split(' '));
            string relText = _pr.Render(n.Children[1].Children[1]);
            Proof eq = Use("fveq12d", UseS("fveq2d", [("F", relText)], dl), dr);
            Proof s1 = UseS("eleq2d", [("C", "(/)")], eq);
            Proof s2 = Imp(ph, kind == "le" ? "lean-int-le" : "lean-int-lt", [Use("jca", Use("jca", hu, lm), rm)]);
            Proof s3 = UseS("breq12d", [("R", kind == "le" ? "<_" : "<")], IntGV(ph, nfl, hu), IntGV(ph, nfr, hu));
            model = Use("mpbid", thm, Bi(s1, s2, s3));
        }
        Thm($"lean-int-{lp}", $"The Lean theorem {name} through G, for elements of the model's Int: from its proof through the model.", model);

        var names = vars.Select(v => v.Item2).ToList();
        Proof inst = UseS($"lean-int-{lp}", [("U", "U"), .. names.Select(v => (v, Dv(v)))]);
        string ph2 = names.Aggregate($"U e. {D}", (acc, v) => $"( {acc} /\\ {v} e. ZZ )");
        Proof hu2 = Hyp(ph2, $"U e. {D}");
        var dinv = names.ToDictionary(v => v, v => Imp(ph2, "lean-int-dinv", [hu2, Hyp(ph2, $"{v} e. ZZ")], s: [("A", v)]));
        Proof ctx = hu2;
        foreach (string v in names)
        {
            ctx = Use("jca", ctx, Use("simpld", dinv[v]));
        }
        Proof res = Use("syl", ctx, inst);
        foreach (string v in names)
        {
            res = Rw(res, Use("simprd", dinv[v]));
        }
        Thm($"lean-zz-{lp}", $"The Lean theorem {name}, restated in ZZ: derived from Lean's proof through the model and the bridge G.", res);
    }

    private static bool IsNatOr(Expr e, Expr want) => ReferenceEquals(e, want) || $"{e}" == $"{want}";

    /// <summary>The statement of lean-zz-T, proved again from set.mm's own lemma: two independent proofs of one statement.</summary>
    public void CrossCheckZZ(string name)
    {
        string lp = name.Replace("Int.", "Int.");
        string label = $"lean-zz-{name}";
        if (!Db.Statements.TryGetValue(label, out Statement? st))
        {
            return;
        }
        string h1 = $"( U e. {D} /\\ A e. ZZ )", h2 = $"( ( U e. {D} /\\ A e. ZZ ) /\\ B e. ZZ )";
        Proof Zc(string h, string v) => Imp(h, "zcn", [Hyp(h, $"{v} e. ZZ")]);
        (Proof p, string lemma) = name switch
        {
            "Int.add_zero" => (Imp(h1, "addrid", [Zc(h1, "A")]), "addrid"),
            "Int.neg_neg" => (Imp(h1, "negneg", [Zc(h1, "A")]), "negneg"),
            "Int.mul_one" => (Imp(h1, "mulrid", [Zc(h1, "A")]), "mulrid"),
            "Int.add_comm" => (Imp(h2, "addcom", [Zc(h2, "A"), Zc(h2, "B")]), "addcom"),
            "Int.mul_comm" => (Imp(h2, "mulcom", [Zc(h2, "A"), Zc(h2, "B")]), "mulcom"),
            "Int.le_refl" => (Imp(h1, "leid", [Imp(h1, "zre", [Hyp(h1, "A e. ZZ")])]), "leid"),
            _ => (default, ""),
        };
        if (lemma == "")
        {
            return;
        }
        string want = string.Join(' ', st.Expr.Symbols);
        if (want != ProofKit.Of(p))
        {
            throw new InvalidOperationException($"the cross-check proves {ProofKit.Of(p)}, not {label}'s {want}");
        }
        Thm($"{label}-setmm", $"The statement of {label}, from set.mm's own {lemma}: a second, independent proof.", p);
    }
}

