using TenetZfc.Metamath;
using Proof = (System.Collections.Generic.List<string> Proof, TenetZfc.Metamath.Expr Proves);

namespace TenetZfc;

public sealed partial class NatBridge
{
    private const string ModelBeq = "( lean.Nat.beq ` U )";

    /// <summary>
    /// Equality tests of literals in one step, for the translator's conversions (NatLitStep): Nat.beq at the literals
    /// of two numerals is Bool.true when they are the same numeral, and Bool.false when one is the other plus a
    /// numeral plus one. Nat.beq's four rules are proved from its definition; then three inductions on the smaller
    /// literal: beq n n = true (lean-nat-beqrefl), beq n ( succ ( n + b ) ) = false (lean-nat-beqlt) and
    /// beq ( succ ( n + b ) ) n = false (lean-nat-beqgt). Needs NatBleRules first (lean-nat-succadd, -litsucc).
    /// </summary>
    public void NatBeqRules(TheoremTranslator tt)
    {
        string hu0 = $"U e. {D}";
        Expr natT = tt.Const0("Nat"), zeroT = tt.Const0("Nat.zero"), succT = tt.Const0("Nat.succ"), beqT = tt.Const0("Nat.beq");
        Expr trueT = tt.Const0("Bool.true"), falseT = tt.Const0("Bool.false");
        Terms t = tt.Terms;
        Expr Beq(Expr a, Expr b2) => t.App(t.App(beqT, a), b2);
        Expr Sc(Expr a) => t.App(succT, a);
        // beq 0 0 = true, stated over a variable it doesn't use so that it has the shape of the other rules.
        var (s1, p1) = tt.ProveDefEq([natT], v => (Beq(zeroT, zeroT), trueT));
        Add("lean-nat-natbeq-zero", "Nat.beq's first rule, beq 0 0 = true, proved from its definition.", s1, p1, Required(p1));
        var (s2, p2) = tt.ProveDefEq([natT], v => (Beq(zeroT, Sc(v[0])), falseT));
        Add("lean-nat-natbeq-zerosucc", "Nat.beq's second rule, beq 0 ( succ m ) = false, proved from its definition.", s2, p2, Required(p2));
        var (s3, p3) = tt.ProveDefEq([natT], v => (Beq(Sc(v[0]), zeroT), falseT));
        Add("lean-nat-natbeq-succzero", "Nat.beq's third rule, beq ( succ n ) 0 = false, proved from its definition.", s3, p3, Required(p3));
        var (s4, p4) = tt.ProveDefEq([natT, natT], v => (Beq(Sc(v[0]), Sc(v[1])), Beq(v[0], v[1])));
        Add("lean-nat-natbeq-succsucc", "Nat.beq's fourth rule, beq ( succ n ) ( succ m ) = beq n m, proved from its definition.", s4, p4, Required(p4));

        string c0 = $"( {hu0} /\\ B e. {Nat} )";
        foreach (int kind in new[] { 0, 1, 2 })
        {
            // 0: beq n n = true.   1: beq n ( succ ( n + B ) ) = false.   2: beq ( succ ( n + B ) ) n = false.
            string Sum(string n) => Ga(ModelAdd, n, "B");
            string Lhs(string n) => kind switch
            {
                0 => Ga(ModelBeq, n, n),
                1 => Ga(ModelBeq, n, Succ(Sum(n))),
                _ => Ga(ModelBeq, Succ(Sum(n)), n),
            };
            string P(string n) => $"{Lhs(n)} = {(kind == 0 ? BTrue : BFalse)}";
            string p = P(Lt("n"));
            // Base, at the literal of (/), which is zero.
            Proof hu = Hyp(c0, hu0), hb = Hyp(c0, $"B e. {Nat}");
            Proof l0 = Trans(Lift(c0, Ax("lean-nat-lit0")), Symm(Imp(c0, "lean-nat-zeroeq", [hu])));   // Lt (/) = zero
            Proof zel = Imp(c0, "lean-nat-zeroel", [hu]);
            Proof sum0 = Imp(c0, "lean-nat-natadd-el", [hu, Use("jca", zel, hb)]);
            Proof rule0 = kind switch
            {
                0 => Imp(c0, "lean-nat-natbeq-zero", [hu, hb]),
                1 => Imp(c0, "lean-nat-natbeq-zerosucc", [hu, sum0]),
                _ => Imp(c0, "lean-nat-natbeq-succzero", [hu, sum0]),
            };
            Proof b = Trans(Ce(Lhs("Y"), l0), rule0);

            // Step, at the literal of suc j, which is succ of the literal of j.
            string pj = ProofKit.Replace(p, "n", "j");
            string h = $"( ( j e. _om /\\ {c0} ) /\\ {pj} )";
            Proof hj = Hyp(h, "j e. _om"), hu2 = Hyp(h, hu0), hb2 = Hyp(h, $"B e. {Nat}");
            string x = Lt("j");
            Proof xm = Imp(h, "lean-nat-litnat", [hu2, hj]);
            Proof ls = Trans(Imp(h, "lean-nat-litsuc", [hj]), Symm(Imp(h, "lean-nat-succeq", [hu2, xm])));   // Lt suc j = succ x
            Proof sumx = Imp(h, "lean-nat-natadd-el", [hu2, Use("jca", xm, hb2)]);
            Proof ssum = Imp(h, "lean-nat-succel", [hu2, sumx]);
            Proof sa = Imp(h, "lean-nat-succadd", [hu2, Use("jca", xm, hb2)]);                                // succ x + B = succ ( x + B )
            Proof e1 = Ce(Lhs("Y"), ls);
            Proof st = kind switch
            {
                0 => Trans(e1, Imp(h, "lean-nat-natbeq-succsucc", [Use("jca", hu2, xm), xm]), Hyp(h, pj)),
                1 => Trans(e1, Ce(Ga(ModelBeq, Succ(x), Succ("Y")), sa), Imp(h, "lean-nat-natbeq-succsucc", [Use("jca", hu2, xm), ssum]), Hyp(h, pj)),
                _ => Trans(e1, Ce(Ga(ModelBeq, Succ("Y"), Succ(x)), sa), Imp(h, "lean-nat-natbeq-succsucc", [Use("jca", hu2, ssum), xm]), Hyp(h, pj)),
            };
            Thm(kind switch { 0 => "lean-nat-beqrefl", 1 => "lean-nat-beqlt", _ => "lean-nat-beqgt" },
                kind switch
                {
                    0 => "beq n n = true for every literal n, by induction.",
                    1 => "beq n ( succ ( n + b ) ) = false for every literal n, by induction.",
                    _ => "beq ( succ ( n + b ) ) n = false for every literal n, by induction.",
                },
                _k.Finds("n", "j", p, c0, b, st, "C"));
        }

        // Nat.beq at two literals.
        {
            string la = Lt(Ofn("A"));
            string h = $"( {hu0} /\\ A e. NN0 )";
            Proof hu = Hyp(h, hu0), ha = Hyp(h, "A e. NN0");
            Proof am = Imp(h, "lean-nat-litnumel", [hu, ha]);
            Proof om = Imp(h, "lean-nat-ofnumom", [ha]);
            Thm("lean-nat-litbeq-t", "Equality test of literals in one step: the model's Nat.beq at the literal of a numeral A, twice, is Bool.true.",
                Use("mpd", Use("jca", hu, am), Imp(h, "lean-nat-beqrefl", [om], s: [("B", la)])));
        }
        foreach (bool lt in new[] { true, false })
        {
            // A < C, as C = ( A + B ) + 1: beq A C = false and beq C A = false.
            string la = Lt(Ofn("A")), lb = Lt(Ofn("B")), ab = "( A + B )";
            string h = $"( ( {hu0} /\\ ( A e. NN0 /\\ B e. NN0 ) ) /\\ ( C e. NN0 /\\ ( ( A + B ) + 1 ) = C ) )";
            Proof hu = Hyp(h, hu0), ha = Hyp(h, "A e. NN0"), hb = Hyp(h, "B e. NN0"), hc = Hyp(h, "C e. NN0");
            Proof bm = Imp(h, "lean-nat-litnumel", [hu, hb]);
            Proof om = Imp(h, "lean-nat-ofnumom", [ha]);
            Proof ind = Use("mpd", Use("jca", hu, bm), Imp(h, lt ? "lean-nat-beqlt" : "lean-nat-beqgt", [om], s: [("B", lb)]));
            Proof abn = Imp(h, "nn0addcl", [ha, hb]);
            Proof sum = Imp(h, "lean-nat-litadd", [Use("jca", hu, Use("jca", ha, hb)), Use("jca", abn, Lift(h, UseS("eqid", [("A", ab)])))],
                s: [("C", ab)]);                                                                         // la + lb = L ( A + B )
            Proof suc = Imp(h, "lean-nat-litsucc", [Use("jca", hu, abn), Use("jca", hc, Hyp(h, "( ( A + B ) + 1 ) = C"))],
                s: [("A", ab)]);                                                                         // succ L ( A + B ) = L C
            Proof arg = Trans(Ce(Succ("Y"), sum), suc);                                                  // succ ( la + lb ) = L C
            string ctx = lt ? Ga(ModelBeq, la, "Y") : Ga(ModelBeq, "Y", la);
            Thm(lt ? "lean-nat-litbeq-lt" : "lean-nat-litbeq-gt",
                "Equality test of literals in one step: when set.mm proves ( ( A + B ) + 1 ) = C for numerals, so that A is less than C, the model's Nat.beq at the literals of "
                    + (lt ? "A and C" : "C and A") + " is Bool.false.",
                Trans(Symm(Ce(ctx, arg)), ind));
        }
    }
}
