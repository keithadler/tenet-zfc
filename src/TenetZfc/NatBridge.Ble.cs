using TenetZfc.Metamath;
using Proof = (System.Collections.Generic.List<string> Proof, TenetZfc.Metamath.Expr Proves);

namespace TenetZfc;

public sealed partial class NatBridge
{
    private const string ModelBle = "( lean.Nat.ble ` U )";
    private const string BTrue = "( lean.Bool.true ` U )";
    private const string BFalse = "( lean.Bool.false ` U )";

    /// <summary>
    /// Comparison of literals in one step, for the translator's conversions (NatLitStep): Nat.ble at the literals of two
    /// numerals is Bool.true when the second is the first plus a numeral, and Bool.false when the first is the second
    /// plus a numeral plus one. Nat.ble's three rules are proved from its definition; then two inductions on the
    /// smaller literal: ble n ( n + b ) = true (lean-nat-bleadd) and ble ( succ ( n + b ) ) n = false
    /// (lean-nat-blesucc), each step through succ n + b = succ ( n + b ) (lean-nat-succadd, by F). Also the literal
    /// forms of zero and succ (lean-nat-litzero, lean-nat-litsucc). Needs LiteralRules first.
    /// </summary>
    public void NatBleRules(TheoremTranslator tt)
    {
        string hu0 = $"U e. {D}";
        // succ a + b = succ ( a + b ), through F: ( F a + 1 ) + F b = ( F a + F b ) + 1.
        {
            string h = $"( {hu0} /\\ ( A e. {Nat} /\\ B e. {Nat} ) )";
            Proof hu = Hyp(h, hu0), ha = Hyp(h, $"A e. {Nat}"), hb = Hyp(h, $"B e. {Nat}");
            Proof sa = Imp(h, "lean-nat-succel", [hu, ha]);
            Proof l = Imp(h, "lean-nat-natadd-el", [hu, Use("jca", sa, hb)]);
            Proof ab = Imp(h, "lean-nat-natadd-el", [hu, Use("jca", ha, hb)]);
            Proof r = Imp(h, "lean-nat-succel", [hu, ab]);
            Proof eqb = Imp(h, "lean-nat-eq", [hu, Use("jca", l, r)]);
            Proof fa = Imp(h, "lean-nat-fcn", [hu, ha]), fb = Imp(h, "lean-nat-fcn", [hu, hb]);
            Proof fl = Trans(Imp(h, "lean-nat-natadd", [hu, Use("jca", sa, hb)]), Ce($"( Y + {Fv("B")} )", Imp(h, "lean-nat-fsucc", [hu, ha])));
            Proof fr = Trans(Imp(h, "lean-nat-fsucc", [hu, ab]), Ce("( Y + 1 )", Imp(h, "lean-nat-natadd", [hu, Use("jca", ha, hb)])));
            Proof swap = Use("add32d", fa, Lift(h, Use("ax-1cn")), fb);   // ( ( F A + 1 ) + F B ) = ( ( F A + F B ) + 1 )
            Thm("lean-nat-succadd", "succ a + b = succ ( a + b ) in the model's Nat, through F.", Use("mpbird", Trans(fl, swap, Symm(fr)), eqb));
        }

        // Nat.ble's rules from its definition.
        Expr natT = tt.Const0("Nat"), zeroT = tt.Const0("Nat.zero"), succT = tt.Const0("Nat.succ"), bleT = tt.Const0("Nat.ble");
        Expr trueT = tt.Const0("Bool.true"), falseT = tt.Const0("Bool.false");
        Terms t = tt.Terms;
        Expr Ble(Expr a, Expr b2) => t.App(t.App(bleT, a), b2);
        Expr Sc(Expr a) => t.App(succT, a);
        var (s1, p1) = tt.ProveDefEq([natT], v => (Ble(zeroT, v[0]), trueT));
        Add("lean-nat-natble-zero", "Nat.ble's first rule, ble 0 m = true, proved from its definition.", s1, p1, Required(p1));
        var (s2, p2) = tt.ProveDefEq([natT], v => (Ble(Sc(v[0]), zeroT), falseT));
        Add("lean-nat-natble-succzero", "Nat.ble's second rule, ble ( succ n ) 0 = false, proved from its definition.", s2, p2, Required(p2));
        var (s3, p3) = tt.ProveDefEq([natT, natT], v => (Ble(Sc(v[0]), Sc(v[1])), Ble(v[0], v[1])));
        Add("lean-nat-natble-succsucc", "Nat.ble's third rule, ble ( succ n ) ( succ m ) = ble n m, proved from its definition.", s3, p3, Required(p3));

        string c0 = $"( {hu0} /\\ B e. {Nat} )";
        foreach (bool le in new[] { true, false })
        {
            // le: ble n ( n + B ) = true.   otherwise: ble ( succ ( n + B ) ) n = false.
            string Sum(string n) => Ga(ModelAdd, n, "B");
            string P(string n) => le ? $"{Ga(ModelBle, n, Sum(n))} = {BTrue}" : $"{Ga(ModelBle, Succ(Sum(n)), n)} = {BFalse}";
            string p = P(Lt("n"));
            // Base, at the literal of (/), which is zero.
            Proof hu = Hyp(c0, hu0), hb = Hyp(c0, $"B e. {Nat}");
            Proof l0 = Trans(Lift(c0, Ax("lean-nat-lit0")), Symm(Imp(c0, "lean-nat-zeroeq", [hu])));   // Lt (/) = zero
            Proof zel = Imp(c0, "lean-nat-zeroel", [hu]);
            Proof sum0 = Imp(c0, "lean-nat-natadd-el", [hu, Use("jca", zel, hb)]);
            Proof rule0 = le
                ? Imp(c0, "lean-nat-natble-zero", [hu, sum0])
                : Imp(c0, "lean-nat-natble-succzero", [hu, sum0]);
            string ctx0 = le ? Ga(ModelBle, "Y", Sum("Y")) : Ga(ModelBle, Succ(Sum("Y")), "Y");
            Proof b = Trans(Ce(ctx0, l0), rule0);

            // Step, at the literal of suc j, which is succ of the literal of j.
            string pj = ProofKit.Replace(p, "n", "j");
            string h = $"( ( j e. _om /\\ {c0} ) /\\ {pj} )";
            Proof hj = Hyp(h, "j e. _om"), hu2 = Hyp(h, hu0), hb2 = Hyp(h, $"B e. {Nat}");
            string x = Lt("j");
            Proof xm = Imp(h, "lean-nat-litnat", [hu2, hj]);
            Proof ls = Trans(Imp(h, "lean-nat-litsuc", [hj]), Symm(Imp(h, "lean-nat-succeq", [hu2, xm])));   // Lt suc j = succ x
            Proof sumx = Imp(h, "lean-nat-natadd-el", [hu2, Use("jca", xm, hb2)]);
            Proof sa = Imp(h, "lean-nat-succadd", [hu2, Use("jca", xm, hb2)]);                                // succ x + B = succ ( x + B )
            Proof e1 = Ce(ctx0, ls);
            Proof st;
            if (le)
            {
                Proof e2 = Ce(Ga(ModelBle, Succ(x), "Y"), sa);
                Proof e3 = Imp(h, "lean-nat-natble-succsucc", [Use("jca", hu2, xm), sumx]);
                st = Trans(e1, e2, e3, Hyp(h, pj));
            }
            else
            {
                Proof e2 = Ce(Ga(ModelBle, Succ("Y"), Succ(x)), sa);
                Proof e3 = Imp(h, "lean-nat-natble-succsucc", [Use("jca", hu2, Imp(h, "lean-nat-succel", [hu2, sumx])), xm]);
                st = Trans(e1, e2, e3, Hyp(h, pj));
            }
            Thm(le ? "lean-nat-bleadd" : "lean-nat-blesucc",
                le ? "ble n ( n + b ) = true for every literal n, by induction." : "ble ( succ ( n + b ) ) n = false for every literal n, by induction.",
                _k.Finds("n", "j", p, c0, b, st, "C"));
        }

        // The literal forms of zero and succ.
        {
            Proof hu = Hyp(hu0, hu0);
            Proof zel = Imp(hu0, "lean-nat-zeroel", [hu]);
            Proof l0 = Imp(hu0, "lean-nat-litnumel", [hu, Lift(hu0, Use("0nn0"))]);
            Proof eqb = Imp(hu0, "lean-nat-eq", [hu, Use("jca", zel, l0)]);
            Proof f = Trans(Imp(hu0, "lean-nat-fzero", [hu]), Symm(Lift(hu0, Imp(null, "lean-nat-flitnum", [Use("0nn0")]))));
            Thm("lean-nat-litzero", "The model's zero is the literal 0.", Use("mpbird", f, eqb));
        }
        {
            string h = $"( ( {hu0} /\\ A e. NN0 ) /\\ ( C e. NN0 /\\ ( A + 1 ) = C ) )";
            string la = Lt(Ofn("A")), lc = Lt(Ofn("C"));
            Proof hu = Hyp(h, hu0);
            Proof am = Imp(h, "lean-nat-litnumel", [hu, Hyp(h, "A e. NN0")]);
            Proof cm = Imp(h, "lean-nat-litnumel", [hu, Hyp(h, "C e. NN0")]);
            Proof sm = Imp(h, "lean-nat-succel", [hu, am]);
            Proof eqb = Imp(h, "lean-nat-eq", [hu, Use("jca", sm, cm)]);
            Proof fs = Trans(Imp(h, "lean-nat-fsucc", [hu, am]), Ce("( Y + 1 )", Imp(h, "lean-nat-flitnum", [Hyp(h, "A e. NN0")])),
                Hyp(h, "( A + 1 ) = C"), Symm(Imp(h, "lean-nat-flitnum", [Hyp(h, "C e. NN0")])));
            Thm("lean-nat-litsucc", "The model's successor of the literal of a numeral A is the literal of C, when set.mm proves ( A + 1 ) = C.", Use("mpbird", fs, eqb));
        }

        // Nat.ble at two literals.
        {
            // A <_ C, as C = A + B: ble A C = true.
            string la = Lt(Ofn("A")), lb = Lt(Ofn("B")), lc = Lt(Ofn("C"));
            string h = $"( ( {hu0} /\\ ( A e. NN0 /\\ B e. NN0 ) ) /\\ ( C e. NN0 /\\ ( A + B ) = C ) )";
            Proof hu = Hyp(h, hu0);
            Proof bm = Imp(h, "lean-nat-litnumel", [hu, Hyp(h, "B e. NN0")]);
            Proof om = Imp(h, "lean-nat-ofnumom", [Hyp(h, "A e. NN0")]);
            Proof ind = Use("mpd", Use("jca", hu, bm), Imp(h, "lean-nat-bleadd", [om], s: [("B", lb)]));   // ble la ( la + lb ) = true
            Proof sum = Imp(h, "lean-nat-litadd", [Hyp(h, $"( {hu0} /\\ ( A e. NN0 /\\ B e. NN0 ) )"), Hyp(h, "( C e. NN0 /\\ ( A + B ) = C )")]);
            Thm("lean-nat-litble-t", "Comparison of literals in one step: when set.mm proves ( A + B ) = C for numerals, so that A is at most C, the model's Nat.ble at the literals of A and C is Bool.true.",
                Trans(Symm(Ce(Ga(ModelBle, la, "Y"), sum)), ind));
        }
        {
            // A < C, as C = ( A + B ) + 1: ble C A = false.
            string la = Lt(Ofn("A")), lb = Lt(Ofn("B")), lc = Lt(Ofn("C")), ab = "( A + B )", lab = Lt(Ofn("( A + B )"));
            string h = $"( ( {hu0} /\\ ( A e. NN0 /\\ B e. NN0 ) ) /\\ ( C e. NN0 /\\ ( ( A + B ) + 1 ) = C ) )";
            Proof hu = Hyp(h, hu0), ha = Hyp(h, "A e. NN0"), hb = Hyp(h, "B e. NN0"), hc = Hyp(h, "C e. NN0");
            Proof bm = Imp(h, "lean-nat-litnumel", [hu, hb]);
            Proof om = Imp(h, "lean-nat-ofnumom", [ha]);
            Proof ind = Use("mpd", Use("jca", hu, bm), Imp(h, "lean-nat-blesucc", [om], s: [("B", lb)]));  // ble ( succ ( la + lb ) ) la = false
            Proof abn = Imp(h, "nn0addcl", [ha, hb]);
            Proof sum = Imp(h, "lean-nat-litadd", [Use("jca", hu, Use("jca", ha, hb)), Use("jca", abn, Lift(h, UseS("eqid", [("A", ab)])))],
                s: [("C", ab)]);                                                                         // la + lb = L ( A + B )
            Proof suc = Imp(h, "lean-nat-litsucc", [Use("jca", hu, abn), Use("jca", hc, Hyp(h, "( ( A + B ) + 1 ) = C"))],
                s: [("A", ab)]);                                                                         // succ L ( A + B ) = L C
            Proof arg = Trans(Ce(Succ("Y"), sum), suc);                                                  // succ ( la + lb ) = L C
            Thm("lean-nat-litble-f", "Comparison of literals in one step: when set.mm proves ( ( A + B ) + 1 ) = C for numerals, so that A is less than C, the model's Nat.ble at the literals of C and A is Bool.false.",
                Trans(Symm(Ce(Ga(ModelBle, "Y", la), arg)), ind));
        }
    }
}
