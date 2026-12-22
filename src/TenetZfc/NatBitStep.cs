using Proof = (System.Collections.Generic.List<string> Proof, TenetZfc.Metamath.Expr Proves);

namespace TenetZfc;

/// <summary>
/// Nat.land, Nat.lor and Nat.xor at closed arguments, each value proved once. They are Nat.bitwise, defined by
/// well-founded recursion, so evaluating one unfolds WellFounded.Nat.fix, its fuel and a PSigma for every bit. Lean
/// compiles a match with a catch-all to a _sparseCasesOn, which has such a call in every branch it doesn't name:
/// Nat.land 1 (Nat.shiftRight 15 k) for k = 4 to 8, all of them Nat.land 1 0 once the shift is evaluated, and each
/// was unfolded again because its text is different. Here the arguments are brought to literals first and the
/// equation at those literals is a lemma, |- ( U e. … -> ⟦Nat.land a b⟧ = ⟦c⟧ ), proved by the ordinary conversion the
/// first time (so trust is unchanged) and cited after that, from a library too.
/// </summary>
public sealed partial class Model
{
    private readonly HashSet<string> _natBitBusy = new(), _natBitFailed = new();

    /// <summary>One step of f a b to the literal it is, with ( ph -> ⟦f a b⟧ = ⟦c⟧ ), or null when it doesn't apply.</summary>
    private (Expr, Proof)? NatBitStep(PCtx c, Const k, List<Expr> args)
    {
        string f = BaseName(k.Name);
        if (f is not ("Nat.land" or "Nat.lor" or "Nat.xor") || args.Count != 2 || k.Levels.Length != 0
            || args.Any(x => x.HasFVar || x.LooseBVarRange > 0))
        {
            return null;
        }
        // While a value is being proved, Nat.land itself unfolds: don't evaluate its arguments again for nothing.
        if (args[0] is NatLit b0 && args[1] is NatLit b1 && _natBitBusy.Contains(NatBitLabel(f, b0.Value, b1.Value)))
        {
            return null;
        }
        try
        {
            var shaped = new List<Expr>(args);
            var v = new System.Numerics.BigInteger[2];
            Proof cur = _d.Refl(c.Ph, TrIn(c, t.MkApp(k, args)));
            for (int i = 0; i < 2; i++)
            {
                if (LitOf(c, shaped[i]) is not var (value, eq))
                {
                    return null;
                }
                v[i] = value;
                if (eq is { } pe)
                {
                    cur = _d.Trans(cur, ArgCong(c, k, shaped, i, pe));
                    shaped[i] = t.Nat(value);
                }
            }
            if (NatBitLemma(k, f, v[0], v[1]) is not var (label, next))
            {
                return null;
            }
            Proof hu = Hyp(c.Ph, UHyp) ?? throw new Refused($"no {UHyp}");
            Proof step = _d.Syl(hu, Cite(label));
            if (Lhs(step) != Rhs(cur))
            {
                step = _d.Trans(AlphaTo(c, Rhs(cur), Lhs(step)), step);
            }
            return (next, Reconcile(c, _d.Trans(cur, step), next));
        }
        catch (Refused e)
        {
            Debug($"NatBitStep {f}: {e.Message}");
            return null;
        }
    }

    private static string NatBitLabel(string f, System.Numerics.BigInteger a, System.Numerics.BigInteger b) => $"lean-nat-lit{f[4..]}-{a}-{b}";

    /// <summary>
    /// The lemma for f at two literals and the literal it gives, proved the first time it is asked for. Null while it
    /// is being proved, or if it was refused before (the ordinary path then runs).
    /// </summary>
    private (string Label, Expr Value)? NatBitLemma(Const k, string f, System.Numerics.BigInteger a, System.Numerics.BigInteger b)
    {
        Expr value = t.Nat(f switch { "Nat.land" => a & b, "Nat.lor" => a | b, _ => a ^ b });
        string label = NatBitLabel(f, a, b);
        if (pr.Database.Statements.ContainsKey(label))
        {
            return (label, value);
        }
        if (_natBitFailed.Contains(label) || !_natBitBusy.Add(label))
        {
            return null;
        }
        try
        {
            var c0 = new PCtx { Ph = UHyp };
            Expr call = t.MkApp(k, [t.Nat(a), t.Nat(b)]);
            if (LitOf(c0, call) is not (var got, { } p) || !ReferenceEquals(t.Nat(got), value))
            {
                throw new Refused($"{f} {a} {b} didn't reduce to {value}");
            }
            EmitLemma(label, $"{f} at {a} and {b}, proved once by unfolding it and cited where a conversion evaluates it.", Reconcile(c0, p, value));
            return (label, value);
        }
        catch (Exception e) when (e is Refused or ChoiceNeeded)
        {
            Debug($"NatBitLemma {label}: {e.Message}");
            _natBitFailed.Add(label);
            return null;
        }
        finally
        {
            _natBitBusy.Remove(label);
        }
    }
}
