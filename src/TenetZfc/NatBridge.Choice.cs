namespace TenetZfc;

/// <summary>
/// Lean theorems whose proofs go through Classical.choice, for the bridges: the model proves such a theorem with a
/// well-ordering W of the tower's union among its hypotheses (lean-thmw-T), and <see cref="ChoiceWitness"/> discharges it.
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
        var choice = new ChoiceWitness(_pr, _k, tt.Model, (l, c, p) => Add(l, c, p.Proves, p.Proof, Required(p.Proof)));
        if (!choice.Applies(string.Join(' ', ts.Symbols)))
        {
            Add(label, comment, ts, tp, Required(tp));
            return;
        }
        string withW = $"lean-thmw-{lp}";
        Add(withW, $"{comment} The proof goes through choice, which takes a well-ordering W of the tower's union.", ts, tp, Required(tp));
        var free = choice.Discharge(withW)
            ?? throw new Model.Refused($"{name}: its statement mentions the well-ordering choice takes, so restating can't discharge it");
        Add(label, $"{comment} Its well-ordering W is discharged: ZFC proves that one exists (lean-weex).", free.Proves, free.Proof, Required(free.Proof));
    }
}
