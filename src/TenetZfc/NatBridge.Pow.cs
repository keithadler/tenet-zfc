using TenetZfc.Metamath;
using Proof = (System.Collections.Generic.List<string> Proof, TenetZfc.Metamath.Expr Proves);

namespace TenetZfc;

public sealed partial class NatBridge
{
    private const string ModelMul = "( lean.Nat.mul ` U )";

    /// <summary>Nat.pow's computation rules for a function G: a ^ 0 = 1 and a ^ succ b = a ^ b * a (with the model's Nat.mul).</summary>
    public string PowRules(string g) =>
        $"( ( U e. {D} /\\ A. a e. {Nat} ( ( {g} ` a ) ` {Zero} ) = {Succ(Zero)} ) /\\ " +
        $"A. a e. {Nat} A. b e. {Nat} ( ( {g} ` a ) ` {Succ("b")} ) = {Ga(ModelMul, Ga(g, "a", "b"), "a")} )";

    /// <summary>
    /// The power bridge, on top of the multiplication bridge in tower mode: any G with Nat.pow's computation rules is ^
    /// through F (lean-nat-pow, by induction on the exponent, as lean-nat-mulind; the step is
    /// F ( A ^ j * A ) = F A ^ j x. F A = F A ^ ( j + 1 ), by lean-nat-natmul and expp1). Then Nat.pow's rules are proved
    /// from its definition, so ⟦Nat.pow⟧ is ^ with no hypotheses but the tower's (lean-nat-natpow). With it a power of
    /// literals is set.mm's decimal arithmetic (DecimalArith): the cross-check is 2 ^ 8 = 256, UInt8.size.
    /// Needs NatMulRules first.
    /// </summary>
    public void NatPowRules(TheoremTranslator tt)
    {
        const string g = "G";
        string h0 = PowRules(g);
        string c0 = $"( {h0} /\\ A e. {Nat} )";
        Proof eqG = UseS("eqid", [("A", Gm)]);
        string one = Succ(Zero);
        string r0 = $"A. a e. {Nat} ( ( {g} ` a ) ` {Zero} ) = {one}";
        string r1 = $"A. a e. {Nat} A. b e. {Nat} ( ( {g} ` a ) ` {Succ("b")} ) = {Ga(ModelMul, Ga(g, "a", "b"), "a")}";
        {
            string p = $"( {Ga(g, "A", Lt("n"))} e. {Nat} /\\ {Fv(Ga(g, "A", Lt("n")))} = ( {Fv("A")} ^ {Gv("n")} ) )";
            // Base: A ^ 0 = 1, and F 1 = 0 + 1 = 1 = F A ^ 0.
            Proof hu = Hyp(c0, $"U e. {D}"), ha = Hyp(c0, $"A e. {Nat}");
            Proof l0 = Trans(Lift(c0, Ax("lean-nat-lit0")), Symm(Imp(c0, "lean-nat-zeroeq", [hu])));
            Proof rz = Spec(SubBi("a", "A", $"( ( {g} ` a ) ` {Zero} ) = {one}"), Hyp(c0, r0), ha);
            Proof g0 = Trans(Ce(Ga(g, "A", "Y"), l0), rz);
            Proof zel = Imp(c0, "lean-nat-zeroel", [hu]);
            Proof mem0 = Use("eqeltrd", g0, Imp(c0, "lean-nat-succel", [hu, zel]));
            Proof fa = Imp(c0, "lean-nat-fcn", [hu, ha]);
            Proof f1 = Trans(Imp(c0, "lean-nat-fsucc", [hu, zel]), Ce("( Y + 1 )", Imp(c0, "lean-nat-fzero", [hu])), Lift(c0, Use("0p1e1")));
            Proof f0 = Trans(Ce(Fv("Y"), g0), f1);
            Proof pow0 = Symm(Imp(c0, "exp0", [fa]));
            Proof z0 = Symm(Ce($"( {Fv("A")} ^ Y )", Lift(c0, Use("om2uz0i", Use("0z"), eqG))));
            Proof b = Use("jca", mem0, Trans(f0, pow0, z0));

            // Step: A ^ succ j = A ^ j * A.
            string pj = ProofKit.Replace(p, "n", "j");
            string h = $"( ( j e. _om /\\ {c0} ) /\\ {pj} )";
            Proof hj = Hyp(h, "j e. _om"), hu2 = Hyp(h, $"U e. {D}"), ha2 = Hyp(h, $"A e. {Nat}");
            Proof xm = Use("simpld", Hyp(h, pj));
            Proof xf = Use("simprd", Hyp(h, pj));
            Proof ljn = Imp(h, "lean-nat-litnat", [hu2, hj]);
            Proof ls = Trans(Imp(h, "lean-nat-litsuc", [hj]), Symm(Imp(h, "lean-nat-succeq", [hu2, ljn])));
            string body1(string a) => $"A. b e. {Nat} ( ( {g} ` {a} ) ` {Succ("b")} ) = {Ga(ModelMul, Ga(g, a, "b"), a)}";
            Proof ra = Spec(SubBi("a", "A", body1("a")), Hyp(h, r1), ha2);
            Proof rb = Spec(SubBi("b", Lt("j"), $"( ( {g} ` A ) ` {Succ("b")} ) = {Ga(ModelMul, Ga(g, "A", "b"), "A")}"), ra, ljn);
            Proof g1 = Trans(Ce(Ga(g, "A", "Y"), ls), rb);
            Proof both = Use("jca", xm, ha2);
            Proof mem = Use("eqeltrd", g1, Imp(h, "lean-nat-natmul-el", [hu2, both]));
            Proof fmul = Imp(h, "lean-nat-natmul", [hu2, both]);            // F ( x * A ) = F x x. F A
            Proof f3 = Ce($"( Y x. {Fv("A")} )", xf);                       // = ( F A ^ Gv j ) x. F A
            Proof faj = Imp(h, "lean-nat-fcn", [hu2, ha2]);
            Proof gn = Imp(h, "ffvelcdm", [Lift(h, Imp(null, "f1of", [Ax("lean-nat-omf1o")])), hj]);   // Gv j e. NN0
            Proof f4 = Symm(Imp(h, "expp1", [faj, gn]));                    // = F A ^ ( Gv j + 1 )
            Proof f5 = Ce($"( {Fv("A")} ^ Y )", Symm(Imp(h, "om2uzsuci", [hj], closed: [Use("0z"), eqG])));
            Proof st = Use("jca", mem, Trans(Ce(Fv("Y"), g1), fmul, f3, f4, f5));
            Thm("lean-nat-powind", "Powers by induction: any G with Nat.pow's computation rules raises literals to powers as ^ does.",
                _k.Finds("n", "j", p, c0, b, st, "C"));
        }
        {
            string h = $"( {h0} /\\ ( A e. {Nat} /\\ B e. {Nat} ) )";
            Proof hu = Hyp(h, $"U e. {D}");
            Proof ar = Rw(Hyp(h, $"B e. {Nat}"), Symm(Imp(h, "lean-nat-rnlit", [hu])));
            Proof litf1o = Ax("lean-nat-litf1o");
            Proof kom = Imp(h, "f1ocnvdm", [Lift(h, litf1o), ar]);
            Proof ctx = Use("jca", Hyp(h, h0), Hyp(h, $"A e. {Nat}"));
            Proof pk = Use("mpd", ctx, Imp(h, "lean-nat-powind", [kom]));
            Proof lk = Imp(h, "f1ocnvfv2", [Lift(h, litf1o), ar]);
            Proof gk = Symm(Imp(h, "lean-nat-fval", [ar]));
            Proof both = Rw(Rw(pk, lk), gk);
            Thm("lean-nat-powel", "A function with Nat.pow's computation rules stays in the model's Nat.", Use("simpld", both));
            Thm("lean-nat-pow", "Bridge: any function with Nat.pow's computation rules is ^ through F.", Use("simprd", both));
        }

        // The model's own Nat.pow: its rules from its definition.
        Expr natT = tt.Const0("Nat"), zeroT = tt.Const0("Nat.zero"), succT = tt.Const0("Nat.succ"), mulT = tt.Const0("Nat.mul"), powT = tt.Const0("Nat.pow");
        Terms t = tt.Terms;
        Expr Power(Expr a, Expr b2) => t.App(t.App(powT, a), b2);
        var (zs, zp) = tt.ProveDefEq([natT], v => (Power(v[0], zeroT), t.App(succT, zeroT)));
        Add("lean-nat-natpow-zero", "Nat.pow's first computation rule, n ^ 0 = 1, proved from its definition: it holds in tower mode.", zs, zp, Required(zp));
        var (ss, sp) = tt.ProveDefEq([natT, natT], v => (Power(v[0], t.App(succT, v[1])), t.App(t.App(mulT, Power(v[0], v[1])), v[0])));
        Add("lean-nat-natpow-succ", "Nat.pow's second computation rule, n ^ succ m = n ^ m * n, proved from its definition: it holds in tower mode.", ss, sp, Required(sp));
        const string gp = "( lean.Nat.pow ` U )";
        string hu0 = $"U e. {D}";
        Proof rz0 = Use("ralrimiva", UseS("lean-nat-natpow-zero", [("U", "U"), ("A", "a")]));
        Proof rs0 = Use("ralrimiva", Use("ralrimiva", UseS("lean-nat-natpow-succ", [("U", "U"), ("A", "a"), ("B", "b")])));
        Proof rules = Use("jca", Use("jca", UseS("id", [("ph", hu0)]), rz0), rs0);
        if (_k.Split(ProofKit.Of(rules)).X != PowRules(gp))
        {
            throw new InvalidOperationException($"Nat.pow's rules came out as {ProofKit.Of(rules)}, not {PowRules(gp)}");
        }
        Thm("lean-nat-natpow-rules", "In tower mode the model's Nat.pow satisfies its computation rules.", rules);
        string hab = $"( {hu0} /\\ ( A e. {Nat} /\\ B e. {Nat} ) )";
        Proof rr = Imp(hab, "lean-nat-natpow-rules", [Hyp(hab, hu0)]);
        Proof ab = Hyp(hab, $"( A e. {Nat} /\\ B e. {Nat} )");
        Thm("lean-nat-natpow", "Bridge: Lean's ^ on Nat is set.mm's ^ through F, F ( a ^ b ) = F a ^ F b. A power of naturals is a natural, so nothing is lost. No hypotheses but the tower's.", Imp(hab, "lean-nat-pow", [rr, ab]));
        Thm("lean-nat-natpow-el", "The model's Nat.pow stays in the model's Nat.", Imp(hab, "lean-nat-powel", [rr, ab]));

        // 2 ^ 8 = 256 (UInt8.size) through the bridge, by set.mm's decimal arithmetic.
        {
            var arith = new DecimalArith(_pr, Db);
            string l2 = Lt(Ofn("2")), l8 = Lt(Ofn("8")), l256 = Lt(Ofn("; ; 2 5 6"));
            string h = hu0;
            Proof hu = Hyp(h, h);
            Proof l2n = Imp(h, "lean-nat-litnumel", [hu, Lift(h, Use("2nn0"))]);
            Proof l8n = Imp(h, "lean-nat-litnumel", [hu, Lift(h, Use("8nn0"))]);
            Proof l256n = Imp(h, "lean-nat-litnumel", [hu, Lift(h, arith.Nn0(256))]);
            Proof xm = Imp(h, "lean-nat-natpow-el", [hu, Use("jca", l2n, l8n)]);
            Proof eqb = Imp(h, "lean-nat-eq", [hu, Use("jca", xm, l256n)]);
            Proof fx = Imp(h, "lean-nat-natpow", [hu, Use("jca", l2n, l8n)]);
            Proof f2 = Lift(h, Imp(null, "lean-nat-flitnum", [Use("2nn0")]));
            Proof f8 = Lift(h, Imp(null, "lean-nat-flitnum", [Use("8nn0")]));
            Proof f256 = Lift(h, Imp(null, "lean-nat-flitnum", [arith.Nn0(256)]));
            Proof val = Trans(fx, Ce($"( Y ^ {Fv(l8)} )", f2), Ce("( 2 ^ Y )", f8));
            Proof iff = Rw(Rw(eqb, val), f256);
            Thm("lean-nat-2exp8-iff", "Cross-check: 2 ^ 8 = 256 in the model is set.mm's ( 2 ^ 8 ) = 256, through the bridge.", iff);
            Thm("lean-nat-natpow-2exp8", "Cross-check: set.mm's decimal arithmetic proves 2 ^ 8 = 256 for the model's Nat.pow, the size of UInt8.", Use("mpbird", Lift(h, arith.Pow(2, 8)), iff));
        }
    }

    /// <summary>
    /// Arithmetic on literals in one step, for the translator's conversions (NatLitStep): for numerals A, B and C with
    /// |- ( A op B ) = C in set.mm, the model's Nat.add, Nat.mul or Nat.pow at the literals of A and B is the literal of
    /// C. From the op's bridge (F ( a op b ) = F a op F b), F on a literal (lean-nat-flitnum) and F's injectivity
    /// (lean-nat-eq). Needs NatPowRules first.
    /// </summary>
    public void LiteralRules()
    {
        foreach ((string name, string op, string token) in new[] { ("add", "+", "lean.Nat.add"), ("mul", "x.", "lean.Nat.mul"), ("pow", "^", "lean.Nat.pow") })
        {
            string la = Lt(Ofn("A")), lb = Lt(Ofn("B")), lc = Lt(Ofn("C"));
            string fact = $"( A {op} B ) = C";
            string h = $"( ( U e. {D} /\\ ( A e. NN0 /\\ B e. NN0 ) ) /\\ ( C e. NN0 /\\ {fact} ) )";
            Proof hu = Hyp(h, $"U e. {D}");
            Proof am = Imp(h, "lean-nat-litnumel", [hu, Hyp(h, "A e. NN0")]);
            Proof bm = Imp(h, "lean-nat-litnumel", [hu, Hyp(h, "B e. NN0")]);
            Proof cm = Imp(h, "lean-nat-litnumel", [hu, Hyp(h, "C e. NN0")]);
            Proof both = Use("jca", am, bm);
            Proof xm = Imp(h, $"lean-nat-nat{name}-el", [hu, both]);
            Proof eqb = Imp(h, "lean-nat-eq", [hu, Use("jca", xm, cm)]);
            Proof fx = Imp(h, $"lean-nat-nat{name}", [hu, both]);
            Proof fa = Imp(h, "lean-nat-flitnum", [Hyp(h, "A e. NN0")]);
            Proof fb = Imp(h, "lean-nat-flitnum", [Hyp(h, "B e. NN0")]);
            Proof fc = Imp(h, "lean-nat-flitnum", [Hyp(h, "C e. NN0")]);
            Proof val = Trans(fx, Ce($"( Y {op} {Fv(lb)} )", fa), Ce($"( A {op} Y )", fb), Hyp(h, fact), Symm(fc));
            Thm($"lean-nat-lit{name}", $"Literal arithmetic in one step: when set.mm proves {fact} for numerals, the model's {token[5..]} at the literals of A and B is the literal of C. What Lean's kernel computes with big-number arithmetic, here by set.mm's decimal arithmetic through the bridge F.",
                Use("mpbird", val, eqb));
        }
    }
}
