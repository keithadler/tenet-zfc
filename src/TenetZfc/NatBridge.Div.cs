using TenetZfc.Metamath;
using Proof = (System.Collections.Generic.List<string> Proof, TenetZfc.Metamath.Expr Proves);

namespace TenetZfc;

/// <summary>
/// Division and remainder on literals in one step, as Lean's kernel computes them with big-number arithmetic. The
/// model's Nat.div and Nat.mod are characterized through F by Lean's own theorems, proved through the model:
/// - Nat.div_add_mod: k * ( m / k ) + m % k = m, so F k x. F ( m / k ) + F ( m % k ) = F m;
/// - Nat.mod_lt: 0 &lt; k gives m % k &lt; k, so F ( m % k ) &lt; F k (lean-nat-lt);
/// and set.mm's uniqueness of the remainder (divalgmodcl): when F m = ( F k x. Q ) + R with R &lt; F k, then
/// F ( m % k ) = R and F ( m / k ) = Q (addcan2, mulcan). With set.mm's decimal arithmetic for the numerals, Nat.div and
/// Nat.mod at two literals are literals in one step (lean-nat-litdiv, lean-nat-litmod), where unfolding Nat.div's fuel
/// one step at a time ran out of fuel (15 >>> 4 in Lean.Grind.CommRing.Expr.toPoly._sparseCasesOn_1).
/// </summary>
public sealed partial class NatBridge
{
    private const string ModelDiv = "( lean.Nat.div ` U )", ModelMod = "( lean.Nat.mod ` U )";

    /// <summary>Lean's ∀ binders of a theorem's type, peeled with the free variables, and the body left.</summary>
    private static Expr Peel(Ops ops, Expr ty, IReadOnlyList<Expr> v, int count)
    {
        Expr e = ty;
        for (int i = 0; i < count && e is Binder { IsPi: true } pb; i++)
        {
            e = ops.Instantiate(pb.Body, [v[i]]);
        }
        return e;
    }

    /// <summary>( ph -> ( ( op ` x ) ` y ) e. Nat ) for Nat.div or Nat.mod, by its typing lemma applied twice (elmapi, ffvelcdm).</summary>
    private Proof OpMem(string ph, string op, Proof xm, Proof ym, Proof hu)
    {
        Proof ty = Imp(ph, $"lean-ty-{op}", [hu]);
        Proof s1 = Imp(ph, "ffvelcdm", [Imp(ph, "elmapi", [ty]), xm]);
        return Imp(ph, "ffvelcdm", [Imp(ph, "elmapi", [s1]), ym]);
    }

    /// <summary>The division bridge: lean-nat-natdivmod, then lean-nat-litdiv and lean-nat-litmod. Needs NatMulRules and LiteralRules.</summary>
    public void NatDivRules(TheoremTranslator tt)
    {
        Terms t = tt.Terms;
        var ops = new Ops(t);
        if (!Db.Statements.ContainsKey("lean-nat-lt"))
        {
            NatLeBridge(tt, withLt: true);
        }
        EnsureLeanThm(tt, "Nat.div_add_mod");
        EnsureLeanThm(tt, "Nat.mod_lt");
        EnsureEq(tt);
        foreach (string op in new[] { "Nat.div", "Nat.mod" })
        {
            if (tt.Model.EnsureTypingLemma(t.Of(op)) != $"lean-ty-{op}")
            {
                throw new Model.Refused($"{op}'s typing lemma isn't lean-ty-{op}");
            }
        }
        Expr natT = tt.Const0("Nat"), zeroT = tt.Const0("Nat.zero");
        Expr LtE(Expr a, Expr b) => t.MkApp(tt.Const0("LT.lt"), [natT, tt.Const0("instLTNat"), a, b]);

        // Nat.div_add_mod (m k) : k * ( m / k ) + m % k = m, its left side unfolded to Nat.add, Nat.mul, Nat.div, Nat.mod.
        Expr dty = tt.Type0("Nat.div_add_mod");
        var (dS, dP) = tt.ProveDefEq([natT, natT], v => { var e = Conclusion(ops, dty, v); return (e[1], Nf(tt, e[1])); });
        Add("lean-nat-divmod-def", "k * ( m / k ) + m % k in Lean's notation, unfolded to Nat.add, Nat.mul, Nat.div and Nat.mod.", dS, dP, Required(dP));
        // Nat.mod_lt (x) {y} : y > 0 → x % y < y: its hypothesis is 0 < y, its conclusion Nat.mod x y < y.
        Expr mty = tt.Type0("Nat.mod_lt");
        var (hS, hP) = tt.ProveDefEq([natT, natT], v =>
        {
            Expr body = Peel(ops, mty, v, 2);
            Expr hyp = ((Binder)body).Domain;
            return (hyp, LtE(zeroT, v[1]));
        });
        Add("lean-nat-modlt-hypdef", "y > 0 in Lean's notation is Nat.zero < y.", hS, hP, Required(hP));
        var (cS, cP) = tt.ProveDefEq([natT, natT], v =>
        {
            Expr body = Peel(ops, mty, v, 2);
            Expr concl = ops.Instantiate(((Binder)body).Body, [v[0]]);
            Ops.Spine(concl, out List<Expr> a);
            return (concl, LtE(Nf(tt, a[2]), v[1]));
        });
        Add("lean-nat-modlt-concdef", "x % y < y in Lean's notation is Nat.mod x y < y.", cS, cP, Required(cP));

        string fA = Fv("A"), fB = Fv("B");
        string div = Ga(ModelDiv, "A", "B"), mod = Ga(ModelMod, "A", "B");
        string fD = Fv(div), fM = Fv(mod);
        string spec = $"( ( Q e. NN0 /\\ R e. NN0 ) /\\ ( R < {fB} /\\ {fA} = ( ( {fB} x. Q ) + R ) ) )";
        string h = $"( ( U e. {D} /\\ ( A e. {Nat} /\\ B e. {Nat} ) ) /\\ {spec} )";
        Proof hu = Hyp(h, $"U e. {D}"), ha = Hyp(h, $"A e. {Nat}"), hb = Hyp(h, $"B e. {Nat}");
        Proof hq = Hyp(h, "Q e. NN0"), hr = Hyp(h, "R e. NN0"), hlt = Hyp(h, $"R < {fB}"), hval = Hyp(h, $"{fA} = ( ( {fB} x. Q ) + R )");
        Proof f = Imp(h, "f1of", [Imp(h, "lean-nat-f1o", [hu])]);
        Proof aN0 = Imp(h, "ffvelcdm", [f, ha]), bN0 = Imp(h, "ffvelcdm", [f, hb]);
        Proof dIn = OpMem(h, "Nat.div", ha, hb, hu), mIn = OpMem(h, "Nat.mod", ha, hb, hu);
        Proof dN0 = Imp(h, "ffvelcdm", [f, dIn]), mN0 = Imp(h, "ffvelcdm", [f, mIn]);
        Proof Cn(Proof n0) => Imp(h, "nn0cn", [n0]);
        Proof Re(Proof n0) => Imp(h, "nn0re", [n0]);

        // 0 < F B, from 0 <_ R < F B; so F B is in NN.
        Proof zLe = Imp(h, "nn0ge0", [hr]);
        Proof zLt = Use("lelttrd", Lift(h, Use("0re")), Re(hr), Re(bN0), zLe, hlt);
        Proof bNN = Use("mpbir2and", bN0, zLt, Lift(h, UseS("elnnnn0b", [("N", fB)])));

        // F B x. F ( A / B ) + F ( A % B ) = F A, from Nat.div_add_mod.
        Proof sum;
        {
            Proof inEq = Imp(h, "lean-thm-Nat.div_add_mod", [Use("jca", Use("jca", hu, ha), hb)]);
            Proof dl = Imp(h, "lean-nat-divmod-def", [Use("jca", Use("jca", hu, ha), hb)]);
            Proof eq = EqHolds(h, inEq, dl, _k.Refl(h, "A"), hu);                                  // nf = A
            string nf = _k.Sides(_k.Split(ProofKit.Of(dl)).X).R;
            sum = Trans(Symm(FVal(h, nf, hu)), Ce(Fv("Y"), eq));                                     // ( ( F B x. F d ) + F m ) = F A
        }
        // F ( A % B ) < F B, from Nat.mod_lt.
        Proof mLt;
        {
            Proof zIn = Imp(h, "lean-nat-zeroel", [hu]);
            Proof ltIff0 = Imp(h, "lean-nat-lt", [hu, Use("jca", zIn, hb)]);                       // ( (/) e. ⟦0 < B⟧ <-> F 0 < F B )
            Proof fz = Imp(h, "lean-nat-fzero", [hu]);                                             // F zero = 0
            Proof in0 = Use("mpbird", Use("eqbrtrd", fz, zLt), ltIff0);                             // (/) e. ⟦zero < B⟧
            Proof hdef = Imp(h, "lean-nat-modlt-hypdef", [Use("jca", Use("jca", hu, ha), hb)]);
            Proof inGt = Use("eleqtrrd", in0, hdef);                                               // (/) e. ⟦B > 0⟧
            Proof inLt = Imp(h, "lean-thm-Nat.mod_lt", [Use("jca", Use("jca", Use("jca", hu, ha), hb), inGt)]);
            Proof cdef = Imp(h, "lean-nat-modlt-concdef", [Use("jca", Use("jca", hu, ha), hb)]);
            Proof inMl = Use("eleqtrd", inLt, cdef);                                               // (/) e. ⟦Nat.mod A B < B⟧
            mLt = Use("mpbid", inMl, Imp(h, "lean-nat-lt", [hu, Use("jca", mIn, hb)]));           // F ( A % B ) < F B
        }
        // Both remainders are F A mod F B (divalgmodcl): F B divides F A - F ( A % B ) and F A - R.
        Proof aZ = Imp(h, "nn0z", [aN0]);
        string prod = $"( {fB} x. {fD} )";
        Proof Rem(Proof rN0, string r, Proof rLt, Proof diffEq, string q)
        {
            // diffEq: ( F A - r ) = ( F B x. q ); then F B || ( F A - r ), so r = ( F A mod F B ).
            Proof dv = Imp(h, "dvdsmul1", [Imp(h, "nnz", [bNN]), Imp(h, "nn0z", [q == "Q" ? hq : dN0])]);
            Proof dvd = Use("breqtrrd", dv, diffEq);
            Proof iff = Imp(h, "divalgmodcl", [aZ, bNN, rN0]);
            return Use("mpbird", Use("jca", rLt, dvd), iff);
        }
        Proof mEq;
        {
            // ( F A - F m ) = ( F B x. F d ) <-> ( ( F B x. F d ) + F m ) = F A   (subadd2)
            Proof pc = Imp(h, "mulcl", [Cn(bN0), Cn(dN0)]);
            Proof diff = Use("mpbird", sum, Imp(h, "subadd2", [Cn(aN0), Cn(mN0), pc]));
            mEq = Rem(mN0, fM, mLt, diff, fD);                                                     // F m = ( F A mod F B )
        }
        Proof rEq;
        {
            Proof pc = Imp(h, "mulcl", [Cn(bN0), Cn(hq)]);
            Proof diff = Use("mpbird", Symm(hval), Imp(h, "subadd2", [Cn(aN0), Cn(hr), pc]));
            rEq = Rem(hr, "R", hlt, diff, "Q");                                                    // R = ( F A mod F B )
        }
        Proof modR = Trans(mEq, Symm(rEq));                                                        // F ( A % B ) = R
        // ( F B x. F d ) + R = F A = ( F B x. Q ) + R, so F d = Q.
        Proof divQ;
        {
            Proof s2 = Trans(Symm(Ce($"( {prod} + Y )", modR)), sum, hval);                       // ( ( F B x. F d ) + R ) = ( ( F B x. Q ) + R )
            Proof pc1 = Imp(h, "mulcl", [Cn(bN0), Cn(dN0)]), pc2 = Imp(h, "mulcl", [Cn(bN0), Cn(hq)]);
            Proof canA = Use("mpbid", s2, Imp(h, "addcan2", [pc1, pc2, Cn(hr)]));                   // ( F B x. F d ) = ( F B x. Q )
            Proof ne0 = Imp(h, "nnne0", [bNN]);
            divQ = Use("mpbid", canA, Imp(h, "mulcan", [Cn(dN0), Cn(hq), Use("jca", Cn(bN0), ne0)]));
        }
        Thm("lean-nat-natdivmod", "Bridge: Lean's / and % on Nat are set.mm's quotient and remainder through F. When F A = ( F B x. Q ) + R with R < F B, F ( A / B ) = Q and F ( A % B ) = R. From Lean's Nat.div_add_mod and Nat.mod_lt, and the uniqueness of the remainder (divalgmodcl).",
            Use("jca", divQ, modR));

        // At literals: the literals of Q and R, when set.mm proves ( ( R + E ) + 1 ) = B and ( ( B x. Q ) + R ) = A.
        foreach (bool isDiv in new[] { true, false })
        {
            string la = Lt(Ofn("A")), lb = Lt(Ofn("B")), lq = Lt(Ofn("Q")), lr = Lt(Ofn("R"));
            string facts = "( ( ( R + E ) + 1 ) = B /\\ ( ( B x. Q ) + R ) = A )";
            string hl = $"( ( U e. {D} /\\ ( A e. NN0 /\\ B e. NN0 ) ) /\\ ( ( Q e. NN0 /\\ ( R e. NN0 /\\ E e. NN0 ) ) /\\ {facts} ) )";
            Proof u = Hyp(hl, $"U e. {D}");
            Proof a0 = Hyp(hl, "A e. NN0"), b0 = Hyp(hl, "B e. NN0"), q0 = Hyp(hl, "Q e. NN0"), r0 = Hyp(hl, "R e. NN0"), e0 = Hyp(hl, "E e. NN0");
            Proof am = Imp(hl, "lean-nat-litnumel", [u, a0]), bm = Imp(hl, "lean-nat-litnumel", [u, b0]);
            Proof fa = Imp(hl, "lean-nat-flitnum", [a0]), fb = Imp(hl, "lean-nat-flitnum", [b0]);
            // R < B, from R <_ R + E < ( R + E ) + 1 = B.
            Proof rRe = Imp(hl, "nn0re", [r0]);
            Proof reN0 = Imp(hl, "nn0addcl", [r0, e0]);
            Proof le = Imp(hl, "nn0addge1", [rRe, e0]);
            Proof lt1 = Imp(hl, "ltp1", [Imp(hl, "nn0re", [reN0])]);
            Proof rLt = Use("breqtrd", Use("lelttrd", rRe, Imp(hl, "nn0re", [reN0]), Imp(hl, "peano2re", [Imp(hl, "nn0re", [reN0])]), le, lt1),
                Hyp(hl, "( ( R + E ) + 1 ) = B"));
            Proof rLtF = Use("breqtrrd", rLt, fb);                                                // R < F lb
            Proof valF = Trans(fa, Symm(Hyp(hl, "( ( B x. Q ) + R ) = A")), Ce("( ( Y x. Q ) + R )", Symm(fb)));   // F la = ( ( F lb x. Q ) + R )
            Proof both = Imp(hl, "lean-nat-natdivmod", [Use("jca", u, Use("jca", am, bm)), Use("jca", Use("jca", q0, r0), Use("jca", rLtF, valF))]);
            Proof part = isDiv ? Use("simpld", both) : Use("simprd", both);                       // F ( la op lb ) = Q (or R)
            string op = isDiv ? ModelDiv : ModelMod, target = isDiv ? lq : lr;
            Proof tm = Imp(hl, "lean-nat-litnumel", [u, isDiv ? q0 : r0]);
            Proof xm = OpMem(hl, isDiv ? "Nat.div" : "Nat.mod", am, bm, u);
            Proof eqb = Imp(hl, "lean-nat-eq", [u, Use("jca", xm, tm)]);
            Proof ft = Imp(hl, "lean-nat-flitnum", [isDiv ? q0 : r0]);
            string name = isDiv ? "div" : "mod";
            Thm($"lean-nat-lit{name}", $"Literal {(isDiv ? "division" : "remainder")} in one step: when set.mm proves ( ( R + E ) + 1 ) = B and ( ( B x. Q ) + R ) = A for numerals, the model's Nat.{name} at the literals of A and B is the literal of {(isDiv ? "Q" : "R")}. What Lean's kernel computes with big-number arithmetic, here by set.mm's decimal arithmetic through the bridge F (lean-nat-natdivmod).",
                Use("mpbird", Trans(part, Symm(ft)), eqb));
        }
    }
}
