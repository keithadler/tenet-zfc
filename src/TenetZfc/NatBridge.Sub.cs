using TenetZfc.Metamath;
using MmExpr = TenetZfc.Metamath.Expr;
using Proof = (System.Collections.Generic.List<string> Proof, TenetZfc.Metamath.Expr Proves);

namespace TenetZfc;

/// <summary>
/// Truncated subtraction (tasks2.md, task D item 2): the model's Nat.sub is, through F,
///
///   ( F ` ( A - B ) ) = if ( ( F ` B ) <_ ( F ` A ) , ( ( F ` A ) - ( F ` B ) ) , 0 )
///
/// set.mm has no monus, so the bridge's target is that if-expression over set.mm's own -, <_ and 0. Both cases come
/// from Lean's own theorems, proved through the model, and the order bridge (NatLeBridge):
/// - if F B <_ F A, then B ≤ A (lean-nat-le), so Nat.sub_add_cancel gives ( A - B ) + B = A in the model, so
///   F ( A - B ) + F B = F A (lean-nat-natadd), and F ( A - B ) = F A - F B (subadd2);
/// - otherwise F A < F B (ltnle), so A ≤ B, and Nat.sub_eq_zero_of_le gives A - B = 0, whose value is 0 (lean-nat-fzero).
/// </summary>
public sealed partial class NatBridge
{
    /// <summary>The model's Nat.sub at two arguments.</summary>
    public static string SubOf(string a, string b) => $"( ( ( lean.Nat.sub ` U ) ` {a} ) ` {b} )";

    /// <summary>Truncated subtraction in set.mm's words: if ( b <_ a , ( a - b ) , 0 ).</summary>
    public static string Monus(string a, string b) => $"if ( {b} <_ {a} , ( {a} - {b} ) , 0 )";

    /// <summary>The arguments of a theorem's conclusion, with its ∀-binders instantiated by the free variables (extra binders, such as hypotheses, by the first).</summary>
    private static List<Expr> Conclusion(Ops ops, Expr ty, IReadOnlyList<Expr> v)
    {
        Expr e = ty;
        int i = 0;
        while (e is Binder { IsPi: true } pb)
        {
            e = ops.Instantiate(pb.Body, [i < v.Count ? v[i] : v[0]]);
            i++;
        }
        Ops.Spine(e, out List<Expr> args);
        return args;
    }

    private void EnsureLeanThm(TheoremTranslator tt, string name)
    {
        string lp = Model.LabelOf(tt.Terms.Of(name));
        if (!Db.Statements.ContainsKey($"lean-thm-{lp}"))
        {
            var (ts, tp) = tt.Prove(tt.Terms.Of(name), cite: true);
            Add($"lean-thm-{lp}", $"The Lean theorem {name}, proved through the model from its proof term.", ts, tp, Required(tp));
        }
    }

    private void EnsureEq(TheoremTranslator tt)
    {
        if (!Db.Statements.ContainsKey("lean-Eq.u1-eq"))
        {
            var (es, ep, _) = tt.Model.Equation(((Const)tt.ConstAt("Eq", tt.Terms.Succ(tt.Terms.Zero))).Name);
            Add("lean-Eq.u1-eq", "The definitional equation of Eq.{1}.", es, ep, Required(ep));
        }
    }

    /// <summary>
    /// From |- ( h -> (/) e. ⟦@Eq Nat l r⟧ ), with ⟦l⟧ = nfL and ⟦r⟧ = nfR proved (dl, dr) and both in the model's Nat:
    /// |- ( h -> nfL = nfR ). Eq is = through lean-Eq.u1-eq and lean-prop.
    /// </summary>
    private Proof EqHolds(string h, Proof inEq, Proof dl, Proof dr, Proof hu)
    {
        string nfl = _k.Sides(_k.Split(ProofKit.Of(dl)).X).R, nfr = _k.Sides(_k.Split(ProofKit.Of(dr)).X).R;
        Proof lm = Use("eqeltrd", dl, Mem(h, nfl, hu));
        Proof rm = Use("eqeltrd", dr, Mem(h, nfr, hu));
        Proof eqv = Imp(h, "lean-Eq.u1-eq", [Use("jca", Use("jca", Use("jca", hu, Imp(h, "lean-ty-Nat", [hu])), lm), rm)]);
        Proof holds = Rw(inEq, eqv);
        string cond = _k.Split(ProofKit.Of(holds)).X;   // (/) e. if ( R = L , 1o , (/) )
        string rEqL = _pr.Render(ProofKit.Child(ProofKit.Child(_k.Wff(cond), "B"), "ph"));
        Proof rl = Use("sylib", holds, UseS("lean-prop", [("ph", rEqL)]));
        return Trans(Symm(dl), Symm(rl), dr);
    }

    /// <summary>The subtraction bridge, lean-nat-sub. Needs NatLeBridge first (lean-nat-le and lean-thm-Nat.sub_add_cancel).</summary>
    public void NatSubBridge(TheoremTranslator tt)
    {
        Terms t = tt.Terms;
        var ops = new Ops(t);
        EnsureLeanThm(tt, "Nat.sub_eq_zero_of_le");
        EnsureEq(tt);
        Expr natT = tt.Const0("Nat");
        Expr zty = tt.Type0("Nat.sub_eq_zero_of_le");   // ∀ {n m : Nat}, n ≤ m → n - m = 0
        var (sS, sP) = tt.ProveDefEq([natT, natT], v => { var e = Conclusion(ops, zty, v); return (e[1], Nf(tt, e[1])); });
        Add("lean-nat-sub-def", "n - m in Lean's notation, unfolded to Nat.sub.", sS, sP, Required(sP));
        var (zS, zP) = tt.ProveDefEq([natT, natT], v => { var e = Conclusion(ops, zty, v); return (e[2], Nf(tt, e[2])); });
        Add("lean-nat-sub-zerodef", "0 in Lean's notation, unfolded to Nat.zero.", zS, zP, Required(zP));

        string h0 = $"( U e. {D} /\\ ( A e. {Nat} /\\ B e. {Nat} ) )";
        string fA = Fv("A"), fB = Fv("B"), sub = SubOf("A", "B"), diff = $"( {fA} - {fB} )";
        string c = $"{fB} <_ {fA}";

        // F B <_ F A: F ( A - B ) = F A - F B.
        Proof yes;
        {
            string h = $"( {h0} /\\ {c} )";
            Proof hu = Hyp(h, $"U e. {D}"), ha = Hyp(h, $"A e. {Nat}"), hb = Hyp(h, $"B e. {Nat}");
            Proof hle = Use("mpbird", Hyp(h, c), Imp(h, "lean-nat-le", [hu, Use("jca", hb, ha)]));   // (/) e. ⟦B ≤ A⟧
            Proof inEq = Imp(h, "lean-thm-Nat.sub_add_cancel", [Use("jca", Use("jca", Use("jca", hu, ha), hb), hle)]);
            Proof dl = Imp(h, "lean-nat-le-subdef", [Use("jca", Use("jca", hu, ha), hb)]);           // ⟦( A - B ) + B⟧ = nf
            string nf = _k.Sides(_k.Split(ProofKit.Of(dl)).X).R;
            Proof dr = _k.Refl(h, "A");
            Proof eq = EqHolds(h, inEq, dl, dr, hu);                                                   // nf = A
            Proof sum = Trans(Symm(FVal(h, nf, hu)), Ce(Fv("Y"), eq));                                 // F ( A - B ) + F B = F A
            Proof sIn = Mem(h, sub, hu);
            Proof bi = Imp(h, "subadd2", [Imp(h, "lean-nat-fcn", [hu, ha]), Imp(h, "lean-nat-fcn", [hu, hb]), Imp(h, "lean-nat-fcn", [hu, sIn])]);
            Proof dEq = Use("mpbird", sum, bi);                                                        // F A - F B = F ( A - B )
            Proof ift = Use("syl", Hyp(h, c), UseS("iftrue", [("ph", c), ("A", diff), ("B", "0")]));
            yes = Trans(Symm(dEq), Symm(ift));
        }
        // Otherwise: A ≤ B, so A - B = 0.
        Proof no;
        {
            string h = $"( {h0} /\\ -. {c} )";
            Proof hu = Hyp(h, $"U e. {D}"), ha = Hyp(h, $"A e. {Nat}"), hb = Hyp(h, $"B e. {Nat}");
            Proof f = Imp(h, "f1of", [Imp(h, "lean-nat-f1o", [hu])]);
            Proof aRe = Imp(h, "nn0re", [Imp(h, "ffvelcdm", [f, ha])]), bRe = Imp(h, "nn0re", [Imp(h, "ffvelcdm", [f, hb])]);
            Proof lt = Use("mpbird", Hyp(h, $"-. {c}"), Imp(h, "ltnle", [aRe, bRe]));                // F A < F B
            Proof le = Use("ltled", aRe, bRe, lt);
            Proof hle = Use("mpbird", le, Imp(h, "lean-nat-le", [hu, Use("jca", ha, hb)]));            // (/) e. ⟦A ≤ B⟧
            Proof inEq = Imp(h, "lean-thm-Nat.sub_eq_zero_of_le", [Use("jca", Use("jca", Use("jca", hu, ha), hb), hle)]);
            Proof ds = Imp(h, "lean-nat-sub-def", [Use("jca", Use("jca", hu, ha), hb)]);
            Proof dz = Imp(h, "lean-nat-sub-zerodef", [Use("jca", Use("jca", hu, ha), hb)]);
            Proof eq = EqHolds(h, inEq, ds, dz, hu);                                                  // A - B = zero
            Proof fz = Trans(Ce(Fv("Y"), eq), Imp(h, "lean-nat-fzero", [hu]));
            Proof iff = Use("syl", Hyp(h, $"-. {c}"), UseS("iffalse", [("ph", c), ("A", diff), ("B", "0")]));
            no = Trans(fz, Symm(iff));
        }
        Thm("lean-nat-sub", "Bridge: Lean's - on Nat is truncated subtraction. Nat has no negatives, so Lean defines a - b as 0 whenever b is larger than a (3 - 5 = 0). set.mm has no such operation, so the statement is an if over its own - : F a - F b when F b <_ F a, and 0 otherwise. From Lean's Nat.sub_add_cancel and Nat.sub_eq_zero_of_le.",
            Use("pm2.61dan", yes, no));
    }

    /// <summary>
    /// Cross-check: Lean's Nat.add_sub_cancel, restated through the bridges (lean-nn0-Nat.add_sub_cancel), is proved
    /// again from set.mm's own nn0addge2, iftrue and pncan: two independent proofs of one statement.
    /// </summary>
    public void CrossCheckAddSubCancel()
    {
        string h = $"( ( U e. {D} /\\ A e. NN0 ) /\\ B e. NN0 )";
        Proof ha = Hyp(h, "A e. NN0"), hb = Hyp(h, "B e. NN0");
        Proof ge = Imp(h, "nn0addge2", [Imp(h, "nn0re", [hb]), ha]);                    // B <_ ( A + B )
        string c = "B <_ ( A + B )";
        Proof ift = Use("syl", ge, UseS("iftrue", [("ph", c), ("A", "( ( A + B ) - B )"), ("B", "0")]));
        Proof pn = Imp(h, "pncan", [Imp(h, "nn0cn", [ha]), Imp(h, "nn0cn", [hb])]);
        Proof p = Trans(ift, pn);
        string want = Db.Statements.TryGetValue("lean-nn0-Nat.add_sub_cancel", out Statement? s) ? string.Join(' ', s.Expr.Symbols) : "";
        if (want != $"|- {ProofKit.Of(p)}" && want != ProofKit.Of(p))
        {
            throw new InvalidOperationException($"the cross-check proves {ProofKit.Of(p)}, not lean-nn0-Nat.add_sub_cancel's {want}");
        }
        Thm("lean-nn0-Nat.add_sub_cancel-setmm", "The statement of lean-nn0-Nat.add_sub_cancel, from set.mm's own nn0addge2 and pncan: a second, independent proof.", p);
    }
}
