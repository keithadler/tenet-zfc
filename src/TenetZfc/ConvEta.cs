using TenetZfc.Metamath;
using Proof = (System.Collections.Generic.List<string> Proof, TenetZfc.Metamath.Expr Proves);

namespace TenetZfc;

/// <summary>
/// η for maps in the conversion (tasks2.md, item 6): λ z, f z against f, where f is stuck (a variable, or a constant
/// applied). In the model f is a function on the λ's domain D, so f = ( z e. D |-> ( f ` z ) ) (dffn5, from f's
/// membership in its Π-type: ixpfn or elmapfn), and the bodies convert under the binder (mpteq2dva). Nested λs
/// (λ z w, f z w) take the step once per binder.
/// </summary>
public sealed partial class Model
{
    /// <summary>( ph -> ⟦lam⟧ = ⟦f⟧ ), or null when f's type isn't a function type on the λ's domain.</summary>
    private Proof? EtaConv(PCtx c, Binder lam, Expr f)
    {
        if (IsProofIn(c, f))
        {
            return null;
        }
        string ta = TrIn(c, lam), tf = TrIn(c, f);
        if (LabelOfText("class", ta) != "cmpt")
        {
            return null;
        }
        string da = KidOf("class", ta, "A");
        try
        {
            Typed m = MemOf(c, f);
            SyntaxTree tn = pr.Parse("class", m.Ty.Split(' '))!;
            bool dep = tn.Rule.Label == "cixp";
            if (!dep && !(tn.Rule.Label == "co" && pr.Render(tn.Children[2]) == "^m"))
            {
                return null;
            }
            string df = pr.Render(tn.Children[1]);
            Proof fn = _d.Syl(m.P, dep
                ? pr.Apply("ixpfn", S(("F", tf), ("x", pr.Render(tn.Children[0])), ("A", df), ("B", pr.Render(tn.Children[2]))))
                : pr.Apply("elmapfn", S(("A", tf), ("B", pr.Render(tn.Children[0])), ("C", df))));
            if (df != da)
            {
                // The same domain up to bound variables and abbreviations, as Poly for List (Nat × Var) (fneq2d).
                Proof deq = DomainEq(c.Ph, df, da) ?? throw new Refused($"a function on {df} where {da} is expected");
                fn = pr.Apply("mpbid", S(("ph", c.Ph), ("ps", $"{tf} Fn {df}"), ("ch", $"{tf} Fn {da}")), fn,
                    pr.Apply("fneq2d", S(("ph", c.Ph), ("A", df), ("B", da), ("F", tf)), deq));
            }
            string v = FreshFor(c.Ph, ta, tf, string.Join(' ', c.Binders));
            // ( ph -> f = ( v e. D |-> ( f ` v ) ) )
            Proof eta = _d.Syl(fn, Bi1(pr.Apply("dffn5", S(("F", tf), ("A", da), ("x", v)))));
            (PCtx d, Expr fv) = Enter(c, lam.Domain, v, da);
            Proof pb = Conv(d, _ops.Instantiate(lam.Body, [fv]), t.App(f, fv));
            string ba = Lhs(pb), bb = Rhs(pb);
            if (bb == $"( {tf} ` (/) )" && TrIn(d, fv) == "(/)")
            {
                // The domain is a proposition: its member v is translated as (/), so the body reads ( f ` (/) ) where
                // dffn5 has ( f ` v ). A member of a proposition is (/) (lean-pf0), so the two are equal (fveq2d).
                EnsurePf0();
                Proof v0 = _d.Syl(_d.Jca(PropIn2o(d, da), HypIn(d, $"{v} e. {da}")), pr.Apply("lean-pf0", S(("A", da), ("B", v))));
                Proof at = pr.Apply("fveq2d", S(("ph", d.Ph), ("A", "(/)"), ("B", v), ("F", tf)), _d.Symm(v0));
                pb = _d.Trans(pb, at);
                bb = Rhs(pb);
            }
            Proof mid = pr.Apply("mpteq2dva", S(("ph", c.Ph), ("x", v), ("A", da), ("B", ba), ("C", bb)), pb);
            string expanded = $"( {v} e. {da} |-> ( {tf} ` {v} ) )";
            Proof toExpanded = _d.Trans(_d.Trans(AlphaIn(c.Ph, ta, $"( {v} e. {da} |-> {ba} )"), mid), AlphaIn(c.Ph, $"( {v} e. {da} |-> {bb} )", expanded));
            return _d.Trans(toExpanded, _d.Symm(eta));
        }
        catch (Refused e)
        {
            Debug($"EtaConv: {e.Message}");
            return null;
        }
    }
}
