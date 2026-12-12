using TenetZfc.Metamath;
using Proof = (System.Collections.Generic.List<string> Proof, TenetZfc.Metamath.Expr Proves);

namespace TenetZfc;

public sealed partial class NatBridge
{
    private const string ModelDiv = "( lean.Nat.div ` U )";
    private const string ModelMod = "( lean.Nat.mod ` U )";

    /// <summary>
    /// Division and remainder of literals in one step, for the translator's conversions (NatLitStep). Lean defines
    /// Nat.div and Nat.mod by recursion on fuel, and unfolding them, even at 1 / 2, takes millions of steps; here
    /// both come from Lean's own theorems, proved through the model, and the order bridge (NatLeBridge, with &lt;):
    /// - Nat.div_add_mod gives B * ( A / B ) + A % B = A in the model, so
    ///   ( ( F B x. F ( A / B ) ) + F ( A % B ) ) = F A (lean-nat-divmod);
    /// - Nat.mod_lt gives A % B &lt; B when 0 &lt; B, so F ( A % B ) &lt; F B (lean-nat-modlt);
    /// - a quotient and remainder below the divisor are unique (divalgmod, mulcanad), so when set.mm proves
    ///   ( ( B x. Q ) + R ) = A and ( ( R + K ) + 1 ) = B for numerals, Nat.div at the literals of A and B is the
    ///   literal of Q (lean-nat-litdiv) and Nat.mod is the literal of R (lean-nat-litmod).
    /// </summary>
    public void NatDivBridge(TheoremTranslator tt)
    {
        Terms t = tt.Terms;
        var ops = new Ops(t);
        EnsureLeanThm(tt, "Nat.div_add_mod");
        EnsureLeanThm(tt, "Nat.mod_lt");
        EnsureEq(tt);
        tt.EnsureTy("Nat.div");
        tt.EnsureTy("Nat.mod");
        Expr natT = tt.Const0("Nat"), zeroT = tt.Const0("Nat.zero");
        string hu0 = $"U e. {D}";
        string h0 = $"( {hu0} /\\ ( A e. {Nat} /\\ B e. {Nat} ) )";
        string q = Ga(ModelDiv, "A", "B"), r = Ga(ModelMod, "A", "B");

        // k * ( m / k ) + m % k = m, through F.
        Expr sty = tt.Type0("Nat.div_add_mod");   // ∀ (m k : Nat), k * (m / k) + m % k = m
        var (dS, dP) = tt.ProveDefEq([natT, natT], v => { var e = Conclusion(ops, sty, v); return (e[1], Nf(tt, e[1])); });
        Add("lean-nat-divmod-def", "k * ( m / k ) + m % k in Lean's notation, unfolded to Nat.add, Nat.mul, Nat.div and Nat.mod.", dS, dP, Required(dP));
        {
            string h = h0;
            Proof hu = Hyp(h, hu0), ha = Hyp(h, $"A e. {Nat}"), hb = Hyp(h, $"B e. {Nat}");
            Proof ctx = Use("jca", Use("jca", hu, ha), hb);
            Proof inEq = Imp(h, "lean-thm-Nat.div_add_mod", [ctx]);
            Proof dl = Imp(h, "lean-nat-divmod-def", [ctx]);
            string nf = _k.Sides(_k.Split(ProofKit.Of(dl)).X).R;
            Proof eq = EqHolds(h, inEq, dl, _k.Refl(h, "A"), hu);                           // nf = A
            Thm("lean-nat-divmod", "Bridge: Lean's quotient and remainder on Nat satisfy ( b x. ( a / b ) ) + ( a % b ) = a through F. From Lean's Nat.div_add_mod.",
                Trans(Symm(FVal(h, nf, hu)), Ce(Fv("Y"), eq)));
        }

        // m % k < k when 0 < k, through F.
        Expr mty = tt.Type0("Nat.mod_lt");        // ∀ (x : Nat) {y : Nat}, y > 0 → x % y < y
        (Expr Hyp, Expr Concl) ModLt(IReadOnlyList<Expr> v)
        {
            Expr e = ops.Instantiate(((Binder)mty).Body, [v[0]]);
            e = ops.Instantiate(((Binder)e).Body, [v[1]]);
            var b = (Binder)e;
            return (b.Domain, ops.Instantiate(b.Body, [v[0]]));
        }
        Expr LtE(Expr a, Expr b) => t.MkApp(tt.Const0("LT.lt"), [natT, tt.Const0("instLTNat"), a, b]);
        var (hS, hP) = tt.ProveDefEq([natT, natT], v => (ModLt(v).Hyp, LtE(zeroT, v[1])));
        Add("lean-nat-modlt-hyp", "y > 0 on Nat is, by definition, 0 < y.", hS, hP, Required(hP));
        var (cS, cP) = tt.ProveDefEq([natT, natT], v =>
        {
            Ops.Spine(ModLt(v).Concl, out List<Expr> a);   // LT.lt Nat inst ( x % y ) y
            return (ModLt(v).Concl, LtE(Nf(tt, a[2]), v[1]));
        });
        Add("lean-nat-modlt-concl", "x % y < y in Lean's notation, with % unfolded to Nat.mod.", cS, cP, Required(cP));
        {
            string pos = $"0 < {Fv("B")}";
            string h = $"( {h0} /\\ {pos} )";
            Proof hu = Hyp(h, hu0), ha = Hyp(h, $"A e. {Nat}"), hb = Hyp(h, $"B e. {Nat}");
            Proof ctx = Use("jca", Use("jca", hu, ha), hb);
            Proof zel = Imp(h, "lean-nat-zeroel", [hu]);
            // (/) e. ⟦0 < B⟧, from 0 < F B.
            Proof b1 = Imp(h, "lean-nat-lt", [hu, Use("jca", zel, hb)]);                    // ( (/) e. LT zero B <-> F zero < F B )
            Proof fz = Imp(h, "lean-nat-fzero", [hu]);
            Proof b2 = UseS("breq1d", [("R", "<"), ("C", Fv("B"))], fz);                    // ( F zero < F B <-> 0 < F B )
            Proof inLt = Use("mpbird", Hyp(h, pos), Use("bitrd", b1, b2));
            Proof inHyp = Use("eleqtrrd", inLt, Imp(h, "lean-nat-modlt-hyp", [ctx]));       // (/) e. ⟦B > 0⟧
            Proof thm = Imp(h, "lean-thm-Nat.mod_lt", [Use("jca", ctx, inHyp)]);            // (/) e. ⟦A % B < B⟧
            Proof inLt2 = Use("eleqtrd", thm, Imp(h, "lean-nat-modlt-concl", [ctx]));       // (/) e. LT ( mod A B ) B
            Proof rIn = Mem(h, r, hu);
            Proof b3 = Imp(h, "lean-nat-lt", [hu, Use("jca", rIn, hb)]);
            Thm("lean-nat-modlt", "Bridge: Lean's remainder on Nat is below a positive divisor, through F. From Lean's Nat.mod_lt and the order bridge.",
                Use("mpbid", inLt2, b3));
        }

        // At two literals.
        foreach (bool div in new[] { true, false })
        {
            string la = Lt(Ofn("A")), lb = Lt(Ofn("B"));
            string lq = Ga(ModelDiv, la, lb), lr = Ga(ModelMod, la, lb), fq = Fv(lq), fr = Fv(lr);
            string f1 = "( ( B x. Q ) + R ) = A", f2 = "( ( R + K ) + 1 ) = B";
            string h = $"( ( {hu0} /\\ ( A e. NN0 /\\ B e. NN0 ) ) /\\ ( ( ( Q e. NN0 /\\ R e. NN0 ) /\\ K e. NN0 ) /\\ ( {f1} /\\ {f2} ) ) )";
            Proof hu = Hyp(h, hu0), ha = Hyp(h, "A e. NN0"), hb = Hyp(h, "B e. NN0"), hq = Hyp(h, "Q e. NN0"), hr = Hyp(h, "R e. NN0"), hk = Hyp(h, "K e. NN0");
            Proof am = Imp(h, "lean-nat-litnumel", [hu, ha]), bm = Imp(h, "lean-nat-litnumel", [hu, hb]);
            Proof flA = Imp(h, "lean-nat-flitnum", [ha]), flB = Imp(h, "lean-nat-flitnum", [hb]);
            // B is positive and R is below it: B = ( R + K ) + 1.
            Proof rk = Imp(h, "nn0addcl", [hr, hk]);
            Proof bnn = Use("eqeltrrd", Hyp(h, f2), Imp(h, "nn0p1nn", [rk]));              // B e. NN
            Proof rRe = Imp(h, "nn0re", [hr]), rkRe = Imp(h, "nn0re", [rk]);
            Proof rle = Imp(h, "nn0addge1", [rRe, hk]);                                    // R <_ ( R + K )
            Proof rklt = Imp(h, "ltp1", [rkRe]);                                           // ( R + K ) < ( ( R + K ) + 1 )
            Proof rltS = Use("lelttrd", rRe, rkRe, Imp(h, "peano2re", [rkRe]), rle, rklt);
            Proof rlt = Use("breqtrd", rltS, Hyp(h, f2));                                  // R < B
            // The model's quotient and remainder, in NN0.
            Proof tyD = Imp(h, "lean-ty-Nat.div", [hu]), tyM = Imp(h, "lean-ty-Nat.mod", [hu]);
            Proof qIn = Imp(h, "ffvelcdm", [Imp(h, "elmapi", [Imp(h, "ffvelcdm", [Imp(h, "elmapi", [tyD]), am])]), bm]);
            Proof rIn = Imp(h, "ffvelcdm", [Imp(h, "elmapi", [Imp(h, "ffvelcdm", [Imp(h, "elmapi", [tyM]), am])]), bm]);
            Proof f = Imp(h, "f1of", [Imp(h, "lean-nat-f1o", [hu])]);
            Proof fqN = Imp(h, "ffvelcdm", [f, qIn]), frN = Imp(h, "ffvelcdm", [f, rIn]);
            Proof h0p = Use("jca", hu, Use("jca", am, bm));
            Proof sum = Trans(Symm(Ce($"( ( Y x. {fq} ) + {fr} )", flB)), Imp(h, "lean-nat-divmod", [hu, Use("jca", am, bm)]), flA);   // ( ( B x. fq ) + fr ) = A
            Proof posB = Use("mpbird", Imp(h, "nngt0", [bnn]), UseS("breq2d", [("R", "<"), ("C", "0")], flB));     // 0 < F lb
            Proof frlt = Use("mpbid", Imp(h, "lean-nat-modlt", [h0p, posB]), UseS("breq2d", [("R", "<"), ("C", fr)], flB));   // fr < B
            // Both remainders are A mod B (divalgmod).
            Proof bz = Imp(h, "nnz", [bnn]), az = Imp(h, "nn0z", [ha]);
            Proof bc = Imp(h, "nn0cn", [hb]);
            Proof Rem(string x, string y, Proof xN, Proof yN, Proof eq, Proof lt)
            {
                // ( ( B x. y ) + x ) = A, x < B: x = ( A mod B ).
                Proof prod = Imp(h, "mulcl", [bc, Imp(h, "nn0cn", [yN])]);
                Proof diff = Trans(Symm(Ce($"( Y - {x} )", eq)), Use("pncand", prod, Imp(h, "nn0cn", [xN])));   // ( A - x ) = ( B x. y )
                Proof dv = Use("breqtrrd", Imp(h, "dvdsmul1", [bz, Imp(h, "nn0z", [yN])]), diff);               // B || ( A - x )
                Proof bi = Imp(h, "divalgmod", [az, bnn], s: [("R", x)]);
                return Use("mpbird", Use("jca", xN, Use("jca", lt, dv)), bi);
            }
            Proof r1 = Rem(fr, fq, frN, fqN, sum, frlt), r2 = Rem("R", "Q", hr, hq, Hyp(h, f1), rlt);
            Proof rEq = Trans(r1, Symm(r2));                                                // fr = R
            Proof val;
            if (div)
            {
                // ( ( B x. fq ) + R ) = ( ( B x. Q ) + R ), so fq = Q.
                Proof both = Trans(Symm(Ce($"( ( B x. {fq} ) + Y )", rEq)), sum, Symm(Hyp(h, f1)));
                Proof pq = Imp(h, "mulcl", [bc, Imp(h, "nn0cn", [fqN])]), pQ = Imp(h, "mulcl", [bc, Imp(h, "nn0cn", [hq])]);
                Proof prods = Use("mpbid", both, Use("addcan2d", pq, pQ, Imp(h, "nn0cn", [hr])));
                val = Use("mulcanad", Imp(h, "nn0cn", [fqN]), Imp(h, "nn0cn", [hq]), bc, Imp(h, "nnne0", [bnn]), prods);   // fq = Q
            }
            else
            {
                val = rEq;
            }
            string x0 = div ? lq : lr, n0 = div ? "Q" : "R";
            Proof nN = div ? hq : hr, xIn = div ? qIn : rIn;
            Proof lm = Imp(h, "lean-nat-litnumel", [hu, nN]);
            Proof fEq = Trans(val, Symm(Imp(h, "lean-nat-flitnum", [nN])));                 // F x0 = F ( literal of n0 )
            Thm(div ? "lean-nat-litdiv" : "lean-nat-litmod",
                (div ? "Division" : "Remainder") + " of literals in one step: when set.mm proves ( ( B x. Q ) + R ) = A and ( ( R + K ) + 1 ) = B for numerals, so that R is below B, the model's "
                    + (div ? "Nat.div at the literals of A and B is the literal of Q." : "Nat.mod at the literals of A and B is the literal of R."),
                Use("mpbird", fEq, Imp(h, "lean-nat-eq", [hu, Use("jca", xIn, lm)])));
        }
    }

    private const string ModelLand = "( lean.Nat.land ` U )";

    /// <summary>
    /// Whether the bit test 1 &amp;&amp;&amp; n can be bridged cheaply: Lean's Nat.one_and_eq_mod_two is in the export and
    /// already proved (a library has it). Proving it here would unfold Nat.bitwise, which is well-founded recursion:
    /// 672 s and 15 GB when measured alone, too much to pay in each run.
    /// </summary>
    public bool HasLandTheorem(TheoremTranslator tt)
    {
        Terms t = tt.Terms;
        if (!tt.Has("Nat.one_and_eq_mod_two") || !tt.Has("Nat.land"))
        {
            return false;
        }
        string lp = Model.LabelOf(t.Of("Nat.one_and_eq_mod_two"));
        return Db.Statements.ContainsKey($"lean-ty-{lp}") || Db.Statements.ContainsKey($"lean-thm-{lp}");
    }

    /// <summary>
    /// The lowest bit of a literal in one step: Nat.land at the literals of 1 and A is the literal of A's remainder by 2
    /// (lean-nat-litland1), from Lean's Nat.one_and_eq_mod_two and lean-nat-litmod. This is the test Lean's compiled
    /// pattern matches make (Nat.hasNotBit mask index is 1 &amp;&amp;&amp; ( mask >>> index ) ≠ 1), and Nat.land is defined by
    /// well-founded recursion, so unfolding it instead takes billions of steps.
    /// </summary>
    public void NatLandBridge(TheoremTranslator tt)
    {
        Terms t = tt.Terms;
        var ops = new Ops(t);
        EnsureLeanThm(tt, "Nat.one_and_eq_mod_two");
        EnsureEq(tt);
        tt.EnsureTy("Nat.land");
        Expr natT = tt.Const0("Nat");
        string hu0 = $"U e. {D}";
        Expr sty = tt.Type0("Nat.one_and_eq_mod_two");   // ∀ (n : Nat), 1 &&& n = n % 2
        var (lS, lP) = tt.ProveDefEq([natT], v => { var e = Conclusion(ops, sty, v); return (e[1], Nf(tt, e[1])); });
        Add("lean-nat-land1-l", "1 &&& n in Lean's notation, unfolded to Nat.land.", lS, lP, Required(lP));
        var (rS, rP) = tt.ProveDefEq([natT], v => { var e = Conclusion(ops, sty, v); return (e[2], Nf(tt, e[2])); });
        Add("lean-nat-land1-r", "n % 2 in Lean's notation, unfolded to Nat.mod.", rS, rP, Required(rP));
        string one = Succ(Zero), two = Succ(one);
        {
            string h = $"( {hu0} /\\ A e. {Nat} )";
            Proof hu = Hyp(h, hu0), ha = Hyp(h, $"A e. {Nat}");
            Proof ctx = Use("jca", hu, ha);
            Proof eq = EqHolds(h, Imp(h, "lean-thm-Nat.one_and_eq_mod_two", [ctx]), Imp(h, "lean-nat-land1-l", [ctx]), Imp(h, "lean-nat-land1-r", [ctx]), hu);
            Thm("lean-nat-land1", "Lean's 1 &&& n is n % 2 on Nat, as Nat.land and Nat.mod in the model. From Lean's Nat.one_and_eq_mod_two.", eq);
        }
        {
            string f1 = "( ( 2 x. Q ) + R ) = A", f2 = "( ( R + K ) + 1 ) = 2";
            string h = $"( ( {hu0} /\\ A e. NN0 ) /\\ ( ( ( Q e. NN0 /\\ R e. NN0 ) /\\ K e. NN0 ) /\\ ( {f1} /\\ {f2} ) ) )";
            Proof hu = Hyp(h, hu0), ha = Hyp(h, "A e. NN0");
            string la = Lt(Ofn("A"));
            Proof am = Imp(h, "lean-nat-litnumel", [hu, ha]);
            Proof n0 = Lift(h, Use("0nn0")), n1 = Lift(h, Use("1nn0")), n2 = Lift(h, Use("2nn0"));
            // succ zero and succ ( succ zero ) are the literals 1 and 2.
            Proof z = Imp(h, "lean-nat-litzero", [hu]);                                                    // zero = lit 0
            Proof s1 = Imp(h, "lean-nat-litsucc", [Use("jca", hu, n0), Use("jca", n1, Lift(h, Use("0p1e1")))], s: [("A", "0"), ("C", "1")]);
            Proof s2 = Imp(h, "lean-nat-litsucc", [Use("jca", hu, n1), Use("jca", n2, Lift(h, Use("1p1e2")))], s: [("A", "1"), ("C", "2")]);
            Proof oneEq = Trans(Ce(Succ("Y"), z), s1);                                                     // succ zero = lit 1
            Proof twoEq = Trans(Ce(Succ("Y"), oneEq), s2);                                                 // succ ( succ zero ) = lit 2
            Proof land = Imp(h, "lean-nat-land1", [hu, am], s: [("A", la)]);                               // land ( succ zero ) la = mod la ( succ succ zero )
            Proof facts = Use("jca", Use("jca", Use("jca", Hyp(h, "Q e. NN0"), Hyp(h, "R e. NN0")), Hyp(h, "K e. NN0")), Use("jca", Hyp(h, f1), Hyp(h, f2)));
            Proof mod = Imp(h, "lean-nat-litmod", [Use("jca", hu, Use("jca", ha, n2)), facts], s: [("B", "2")]);
            Thm("lean-nat-litland1", "The lowest bit of a literal in one step: when set.mm proves ( ( 2 x. Q ) + R ) = A with R below 2, the model's Nat.land at the literals of 1 and A is the literal of R.",
                Trans(Symm(Ce(Ga(ModelLand, "Y", la), oneEq)), land, Ce(Ga(ModelMod, la, "Y"), twoEq), mod));
        }
    }
}
