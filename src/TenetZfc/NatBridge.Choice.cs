using TenetZfc.Metamath;
using MmExpr = TenetZfc.Metamath.Expr;
using Proof = (System.Collections.Generic.List<string> Proof, TenetZfc.Metamath.Expr Proves);

namespace TenetZfc;

/// <summary>
/// Lean theorems whose proofs go through Classical.choice, for the bridges. The model proves such a theorem with a
/// well-ordering W of the tower's union among its hypotheses, W e. ~P ( X X. X ) and W We X with X = U. ran U. Its
/// statement doesn't mention W unless it names a constant defined by choice, and ZFC proves that such a W exists (weth),
/// so both hypotheses go:
/// - lean-weex: ( U e. D -> E. w e. ~P ( X X. X ) w We X ), from weth, restricted to X by weinxp;
/// - lean-thm-T, with no W: lean-thmw-T (the theorem as proved, with W) at a set variable, and rexlimdva2.
/// The bridges cite lean-thm-T, whose hypotheses are then the ones they expect.
/// </summary>
public sealed partial class NatBridge
{
    /// <summary>Prove a Lean theorem through the model and add it as lean-thm-T, with choice's well-ordering discharged.</summary>
    internal void EnsureLeanThm(TheoremTranslator tt, string name)
    {
        string lp = Model.LabelOf(tt.Terms.Of(name));
        string label = $"lean-thm-{lp}";
        if (Db.Statements.ContainsKey(label))
        {
            return;
        }
        var (ts, tp) = tt.Prove(tt.Terms.Of(name));
        string comment = $"The Lean theorem {name}, proved through the model from its proof term.";
        (string h, string c) = _k.Split(string.Join(' ', ts.Symbols));
        List<string> cs = Conjuncts(h);
        IReadOnlyList<string> choice = tt.Model.ChoiceHypotheses;
        if (cs.Count < 3 || cs[1] != choice[0] || cs[2] != choice[1])
        {
            Add(label, comment, ts, tp, Required(tp));
            return;
        }
        if (c.Split(' ').Contains("W"))
        {
            throw new Model.Refused($"{name}: its statement mentions the well-ordering choice takes, so restating can't discharge it");
        }
        string withW = $"lean-thmw-{lp}";
        Add(withW, $"{comment} The proof goes through choice, which takes a well-ordering W of the tower's union.", ts, tp, Required(tp));
        Proof p = WithoutChoice(tt, withW, cs, c);
        Add(label, $"{comment} Its well-ordering W is discharged: ZFC proves that one exists (lean-weex).", p.Proves, p.Proof, Required(p.Proof));
    }

    private Proof WithoutChoice(TheoremTranslator tt, string withW, List<string> cs, string c)
    {
        EnsureWeEx(tt);
        string text = string.Join(' ', Db[withW].Expr.Symbols);
        string w = Fresh("w", [text, .. Db[withW].Distinct.Select(d => $"{d.Item1} {d.Item2}")]);
        string At(string s) => ProofKit.Replace(s, "W", w);
        string h = Conj([cs[0], .. cs.Skip(3)]);
        string sub = At(cs[1]), we = At(cs[2]);
        string ctx = $"( ( {h} /\\ {sub} ) /\\ {we} )";
        Proof all = cs.Select(x => Hyp(ctx, At(x))).Aggregate((a, b) => Use("jca", a, b));
        Proof inst = Use("syl", all, UseS(withW, [("U", "U"), ("W", w)]));          // ( ctx -> C )
        Proof lim = Use("rexlimdva2", inst);                                        // ( h -> ( E. w e. … w We X -> C ) )
        Proof ex = Imp(h, "lean-weex", [Hyp(h, cs[0])], s: [("w", w)]);
        return Use("mpd", ex, lim);
    }

    /// <summary>lean-weex: the tower's union has a well-ordering that is a set of pairs of its elements.</summary>
    private void EnsureWeEx(TheoremTranslator tt)
    {
        if (Db.Statements.ContainsKey("lean-weex"))
        {
            return;
        }
        string h = $"U e. {D}", x = tt.Model.ChoiceDomain, xx = $"( {x} X. {x} )", r = $"( r i^i {xx} )";
        Proof XIn(string ctx) => Imp(ctx, "uniexg", [Imp(ctx, "rnexg", [Hyp(ctx, h)])]);
        Proof some = Imp(h, "weth", [XIn(h)], s: [("x", "r")]);                     // ( h -> E. r r We X )
        string ctx = $"( {h} /\\ r We {x} )";
        Proof pow = Imp(ctx, "elpw2g", [Imp(ctx, "sqxpexg", [XIn(ctx)])], s: [("A", r)]);
        Proof mem = Use("mpbird", Lift(ctx, UseS("inss2", [("A", "r"), ("B", xx)])), pow);
        Proof we = Use("sylib", Hyp(ctx, $"r We {x}"), UseS("weinxp", [("R", "r"), ("A", x)]));
        Proof at = Imp(ctx, "rspcev", [mem, we], s: [("x", "w")], closed: [UseS("weeq1", [("R", "w"), ("S", r), ("A", x)])]);
        Proof p = Use("mpd", some, UseS("exlimdv", [("x", "r")], Use("ex", at)));
        Add("lean-weex", "The tower's union has a well-ordering, as choice takes it: a set of pairs of its elements. ZFC proves it (weth).",
            p.Proves, p.Proof, Required(p.Proof));
    }

    private List<string> Conjuncts(string h)
    {
        SyntaxTree n = _k.Wff(h);
        return n.Rule.Label == "wa" ? [.. Conjuncts(_pr.Render(ProofKit.Child(n, "ph"))), _pr.Render(ProofKit.Child(n, "ps"))] : [h];
    }

    private static string Conj(IReadOnlyList<string> cs) => cs.Skip(1).Aggregate(cs[0], (acc, x) => $"( {acc} /\\ {x} )");
}
