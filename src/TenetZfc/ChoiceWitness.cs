using TenetZfc.Metamath;
using Proof = (System.Collections.Generic.List<string> Proof, TenetZfc.Metamath.Expr Proves);

namespace TenetZfc;

/// <summary>
/// A theorem proved through Classical.choice has a well-ordering W of the tower's union among its hypotheses,
/// W e. ~P ( X X. X ) and W We X with X = U. ran U. ZFC proves that such a W exists (lean-weex, from weth restricted to X
/// by weinxp), so when the statement doesn't mention W both hypotheses go, by rexlimdva2.
/// </summary>
public sealed class ChoiceWitness(Prover pr, ProofKit k, Model model, Action<string, string, Proof> thm)
{
    private static readonly string[] Letters = "a b c d e f g h i j k l m n o p q r s t v w x y z".Split(' ');

    private Database Db => pr.Database;
    private string UHyp => $"U e. {model.Tower}";

    /// <summary>Whether a statement ( h -> c ) has choice's two hypotheses on W, right after the tower's.</summary>
    public bool Applies(string statement)
    {
        List<string> cs = Conjuncts(k.Split(statement).H);
        IReadOnlyList<string> choice = model.ChoiceHypotheses;
        return cs.Count >= 3 && cs[0] == UHyp && cs[1] == choice[0] && cs[2] == choice[1];
    }

    /// <summary>The theorem <paramref name="label"/>, for which <see cref="Applies"/> holds, without its hypotheses on W; null if its statement mentions W.</summary>
    public Proof? Discharge(string label)
    {
        string text = string.Join(' ', Db[label].Expr.Symbols);
        (string h0, string c) = k.Split(text);
        if (c.Split(' ').Contains("W"))
        {
            return null;
        }
        EnsureWeEx();
        List<string> cs = Conjuncts(h0);
        var used = new HashSet<string>(text.Split(' ').Concat(Db[label].Distinct.SelectMany(d => new[] { d.Item1, d.Item2 })));
        string w = !used.Contains("w") ? "w" : Enumerable.Reverse(Letters).First(l => !used.Contains(l));
        string At(string s) => ProofKit.Replace(s, "W", w);
        string h = Conj([cs[0], .. cs.Skip(3)]);
        string ctx = $"( ( {h} /\\ {At(cs[1])} ) /\\ {At(cs[2])} )";
        Proof all = cs.Select(x => k.Hyp(ctx, At(x))).Aggregate(k.Jca);
        Proof inst = k.Use("syl", all, k.UseS(label, [("U", "U"), ("W", w)]));      // ( ctx -> C )
        Proof lim = k.Use("rexlimdva2", inst);                                      // ( h -> ( E. w e. … w We X -> C ) )
        Proof ex = k.Imp(h, "lean-weex", [k.Hyp(h, cs[0])], subst: [("w", w)]);
        return k.Use("mpd", ex, lim);
    }

    /// <summary>lean-weex: the tower's union has a well-ordering that is a set of pairs of its elements.</summary>
    private void EnsureWeEx()
    {
        if (Db.Statements.ContainsKey("lean-weex"))
        {
            return;
        }
        string h = UHyp, x = model.ChoiceDomain, xx = $"( {x} X. {x} )", r = $"( r i^i {xx} )";
        Proof XIn(string ctx) => k.Imp(ctx, "uniexg", [k.Imp(ctx, "rnexg", [k.Hyp(ctx, h)])]);
        Proof some = k.Imp(h, "weth", [XIn(h)], subst: [("x", "r")]);               // ( h -> E. r r We X )
        string ctx = $"( {h} /\\ r We {x} )";
        Proof pow = k.Imp(ctx, "elpw2g", [k.Imp(ctx, "sqxpexg", [XIn(ctx)])], subst: [("A", r)]);
        Proof mem = k.Use("mpbird", k.Lift(ctx, k.UseS("inss2", [("A", "r"), ("B", xx)])), pow);
        Proof we = k.Use("sylib", k.Hyp(ctx, $"r We {x}"), k.UseS("weinxp", [("R", "r"), ("A", x)]));
        Proof at = k.Imp(ctx, "rspcev", [mem, we], subst: [("x", "w")], closedHyps: [k.UseS("weeq1", [("R", "w"), ("S", r), ("A", x)])]);
        thm("lean-weex", "The tower's union has a well-ordering, as choice takes it: a set of pairs of its elements. ZFC proves it (weth).",
            k.Use("mpd", some, k.UseS("exlimdv", [("x", "r")], k.Use("ex", at))));
    }

    private List<string> Conjuncts(string h)
    {
        SyntaxTree n = k.Wff(h);
        return n.Rule.Label == "wa" ? [.. Conjuncts(pr.Render(ProofKit.Child(n, "ph"))), pr.Render(ProofKit.Child(n, "ps"))] : [h];
    }

    private static string Conj(IReadOnlyList<string> cs) => cs.Skip(1).Aggregate(cs[0], (acc, x) => $"( {acc} /\\ {x} )");
}
