using TenetZfc.Metamath;
using Proof = (System.Collections.Generic.List<string> Proof, TenetZfc.Metamath.Expr Proves);

namespace TenetZfc;

/// <summary>
/// Universe elimination for theorems (docs/milestone4.md, tasks2.md Task C step 3): from a theorem proved in the
/// lowered tower, |- ( ( ( U e. lean.-wtower /\ h1 ) /\ h2 ) … -> c ), a theorem with no universe hypothesis, U replaced
/// by a tower ZFC proves exists:
/// - with no type parameter, lean.-wit (lean-wit-tw);
/// - with one, a hypothesis A e. ( U ` (/) ), the tower around A (lean-witx-tw), which has A in its first level
///   (lean-witx-x), so the hypothesis becomes A e. _V: the theorem for every set A, not only those in a fixed level;
/// - with two, A and B, the tower around { A , B }.
/// The other hypotheses stay, with U replaced. The statement still speaks of the model's constants at that tower:
/// a theorem of ZFC about the model, which a bridge turns into set.mm's vocabulary (as list-bridge does for ccatlen).
/// </summary>
public sealed class PlainTheorem(Prover pr, ProofKit k, Model model, Action<string, string, Proof> thm)
{
    private TowerWitness? _w;

    /// <summary>
    /// For a run's proved theorems (label, Lean name, statement, proof), each again with no universe hypothesis:
    /// lean-zfc-thm-… beside lean-thm-…, after the witness lemmas they cite, in the order to write them. The theorems
    /// are taught to the prover first, so they can be cited. Each one discharged, or not and why, goes to
    /// <paramref name="report"/>. <paramref name="what"/> names what was proved, for the comment ("The Lean theorem
    /// Nat.add_zero"; define says "The definitional equation of Nat.add").
    /// </summary>
    public static List<(string Label, string Comment, Metamath.Expr Statement, List<string> Proof)> DischargeAll(Prover pr, Model model,
        IEnumerable<(string Label, string Name, Metamath.Expr Statement, List<string> Proof)> proved, Action<string, string?, string> report,
        Func<string, string>? what = null, Func<string, IEnumerable<string>>? distinct = null)
    {
        what ??= n => $"The Lean theorem {n}";
        var plain = new List<(string, string, Metamath.Expr, List<string>)>();
        // A theorem's $d conditions as its output states them: what its proof needs, and (distinct) any written by
        // hand beyond that, as define's equations have. A citation must meet all of them, so the plain theorem has them.
        void Teach(string l, Metamath.Expr stmt, List<string> proof, IEnumerable<string>? extra = null)
        {
            if (pr.Database.Statements.ContainsKey(l))
            {
                return;
            }
            var dvs = DistinctVars.Required(pr.Database, proof).Select(d => $"{d.Item1} {d.Item2}").Concat(extra ?? []).Distinct();
            pr.Database.Extend("${ " + string.Join(' ', dvs.Select(d => $"$d {d} $.")) + $" {l} $p {stmt} $= {string.Join(' ', proof)} $. $}}");
        }
        void Thm(string l, string c, Proof p)
        {
            Teach(l, p.Proves, p.Proof);
            plain.Add((l, c, p.Proves, p.Proof));
        }
        var pt = new PlainTheorem(pr, new ProofKit(pr), model, Thm);
        foreach (var d in proved)
        {
            Teach(d.Label, d.Statement, d.Proof, distinct?.Invoke(d.Label));
            string zl = "lean-zfc-" + d.Label["lean-".Length..];
            try
            {
                if (pt.Discharge(d.Label) is (Proof zp0, string tower0))
                {
                    var (zp, towerUsed) = (zp0, tower0);
                    try
                    {
                        Thm(zl, $"{what(d.Name)} with no universe hypothesis: {d.Label} at {towerUsed}, a tower ZFC proves exists. No universe axiom.", zp);
                    }
                    catch (InvalidOperationException) when (towerUsed != "lean.-wit")
                    {
                        // The theorem's $d conditions keep a type parameter apart from U (define's equations state
                        // them by hand), so the tower around the parameter can't stand for U; lean.-wit can, with the
                        // parameters in its first level.
                        (zp, towerUsed) = pt.Discharge(d.Label, fixedWitness: true)!.Value;
                        Thm(zl, $"{what(d.Name)} with no universe hypothesis: {d.Label} at {towerUsed}, a tower ZFC proves exists. No universe axiom.", zp);
                    }
                    model.PlainZfc.Add($"{zl} ({d.Name})");
                    report(d.Name, zl, $"{zp.Proves}");
                }
                else
                {
                    report(d.Name, null, "its statement doesn't start with the lowered tower's hypothesis");
                }
            }
            catch (Exception e) when (e is InvalidOperationException or Model.Refused or KeyNotFoundException)
            {
                // A missing label is a bug in the discharge, reported per theorem rather than ending the run.
                report(d.Name, null, e is KeyNotFoundException ? $"missing lemma {e.Message}" : e.Message);
            }
        }
        return plain;
    }

    private TowerWitness Witness()
    {
        if (_w is null)
        {
            model.EnsureWitness();
            _w = new TowerWitness(pr, k, thm);
            _w.EnsureAround(model.TowerCondition("f"));
        }
        return _w;
    }

    private List<string> Conjuncts(string h)
    {
        SyntaxTree n = k.Tree("wff", h.Split(' '));
        if (n.Rule.Label != "wa")
        {
            return [h];
        }
        return [.. Conjuncts(pr.Render(n.Children[0])), pr.Render(n.Children[1])];
    }

    private static string Conj(IReadOnlyList<string> cs) =>
        cs.Skip(1).Aggregate(cs[0], (acc, c) => $"( {acc} /\\ {c} )");

    /// <summary>
    /// |- ( h' -> c' ) from the theorem <paramref name="label"/>, as described above, or null when its statement
    /// doesn't start with the lowered tower's hypothesis. The result says which tower was used.
    /// </summary>
    public (Proof Proof, string Tower)? Discharge(string label, bool fixedWitness = false)
    {
        string stmt = string.Join(' ', pr.Database[label].Expr.Symbols);
        (string h, string c) = k.Split(stmt);
        List<string> cs = Conjuncts(h);
        if (cs[0] != $"U e. {Model.LoweredTowerToken}")
        {
            return null;
        }
        var choice = new ChoiceWitness(pr, k, model, thm);
        if (choice.Applies(stmt))
        {
            // Proved through choice: first without the well-ordering W, unless the statement mentions it.
            string free = $"{label}.-now";
            if (!pr.Database.Statements.ContainsKey(free) && choice.Discharge(label) is Proof f)
            {
                thm(free, $"{label} with its well-ordering W discharged: ZFC proves that one exists (lean-weex).", f);
            }
            if (pr.Database.Statements.ContainsKey(free))
            {
                return Discharge(free, fixedWitness);
            }
        }
        Witness();
        // Type parameters: a hypothesis X e. ( U ` (/) ) with X a class variable.
        var ps = cs.Skip(1).Where(x => x.EndsWith(" e. ( U ` (/) )", StringComparison.Ordinal) && x.Split(' ').Length == 7
            && pr.Database.FloatOf(x.Split(' ')[0]) is { Expr.Type: "class" }).Select(x => x.Split(' ')[0]).ToList();
        if (fixedWitness)
        {
            return (At(label, cs, c, TowerWitness.Wit, "lean-wit-tw", null, []), "lean.-wit");
        }
        try
        {
            return ps.Count switch
            {
                0 => (At(label, cs, c, TowerWitness.Wit, "lean-wit-tw", null, []), "lean.-wit"),
                1 => (At(label, cs, c, TowerWitness.Tx(ps[0]), "lean-witx-tw", ps[0], ps), $"the tower around {ps[0]}"),
                2 => (At(label, cs, c, TowerWitness.Tx($"{{ {ps[0]} , {ps[1]} }}"), "lean-witx-tw", $"{{ {ps[0]} , {ps[1]} }}", ps), $"the tower around {{ {ps[0]} , {ps[1]} }}"),
                _ => (At(label, cs, c, TowerWitness.Wit, "lean-wit-tw", null, []), "lean.-wit"),
            };
        }
        catch (Exception e) when (ps.Count > 0 && e is InvalidOperationException or Model.Refused)
        {
            // A $d condition the tower around the parameters can't meet (its bound variable, or a parameter that must be
            // distinct from U, as define's equations state): the fixed witness still discharges, with the parameters
            // in its first level.
            return (At(label, cs, c, TowerWitness.Wit, "lean-wit-tw", null, []), "lean.-wit");
        }
    }

    /// <summary>The theorem at the tower <paramref name="tw"/>, its tower hypothesis proved, each parameter's replaced by X e. _V.</summary>
    private Proof At(string label, List<string> cs, string c, string tw, string twLemma, string? x, List<string> ps)
    {
        string Sub(string s) => ProofKit.Replace(s, "U", tw);
        var rest = new List<string>();
        foreach (string h in cs.Skip(1))
        {
            rest.Add(ps.Contains(h.Split(' ')[0]) && h.EndsWith(" e. ( U ` (/) )", StringComparison.Ordinal) ? $"{h.Split(' ')[0]} e. _V" : Sub(h));
        }
        Proof inst = k.UseG(label, $"( {Sub(Conj(cs))} -> {Sub(c)} )");
        Proof twP = x is null ? k.Use(twLemma) : k.UseS(twLemma, [("X", x)]);
        if (rest.Count == 0)
        {
            return k.Use("ax-mp", twP, inst);
        }
        string hp = Conj(rest);
        string l0 = $"( {tw} ` (/) )";
        Proof? xIn = null;
        if (x is not null)
        {
            // X e. ( T ` (/) ): X itself (one parameter, lean-witx-x at the hypothesis X e. _V), or { A , B } (prex).
            xIn = ps.Count == 1
                ? k.Imp(hp, "lean-witx-x", [k.Hyp(hp, $"{x} e. _V")], subst: [("X", x), ("V", "_V")])
                : k.Lift(hp, k.Use("ax-mp", k.UseS("prex", [("A", ps[0]), ("B", ps[1])]), k.UseS("lean-witx-x", [("X", x), ("V", "_V")])));
        }
        Proof acc = k.Lift(hp, twP);
        foreach (string h in cs.Skip(1))
        {
            string p0 = h.Split(' ')[0];
            Proof one;
            if (ps.Contains(p0) && h.EndsWith(" e. ( U ` (/) )", StringComparison.Ordinal))
            {
                if (ps.Count == 1)
                {
                    one = xIn!.Value;
                }
                else
                {
                    // A e. { A , B } C_ ( T ` (/) ), a weak universe (lean-witx-f, lean-wu-w, wunelss).
                    Proof wu = k.Lift(hp, k.Imp(null, "lean-wu-w", [k.Imp(null, "ffvelcdm", [k.UseS("lean-witx-f", [("X", x!)]), k.Use("peano1")])]));
                    Proof ss = k.UseS("wunelss", [("ph", hp), ("U", l0), ("A", x!)], wu, xIn!.Value);
                    Proof inPr = p0 == ps[0]
                        ? k.Imp(hp, "prid1g", [k.Hyp(hp, $"{p0} e. _V")], subst: [("B", ps[1])])
                        : k.Imp(hp, "prid2g", [k.Hyp(hp, $"{p0} e. _V")], subst: [("A", ps[0]), ("V", "_V")]);
                    one = k.Use("sseldd", ss, inPr);
                }
            }
            else
            {
                one = k.Hyp(hp, Sub(h));
            }
            acc = k.Jca(acc, one);
        }
        return k.Use("syl", acc, inst);
    }
}
