using TenetZfc.Metamath;
using Proof = (System.Collections.Generic.List<string> Proof, TenetZfc.Metamath.Expr Proves);

namespace TenetZfc;

/// <summary>
/// The typing of the quotient's constants for the theorem translator (docs/milestone3.md, "Quotients and choice in the
/// tower"): Quot, Quot.mk and Quot.lift by lemmas on their values (<see cref="QuotInLemma"/>), and Quot.ind, a proof,
/// by showing that its statement holds in the model.
/// </summary>
public sealed partial class Model
{
    /// <summary>
    /// ( d.Ph -> (/) e. ⟦body⟧ ) for a quotient constant that is a proof, under its binders (IntroPiProp):
    /// - Quot.ind: β q, from ∀ a, β (Quot.mk r a). q is a class [ z ] R of some z in α (elqsi), and Quot.mk r z
    ///   unfolds to [ z ] R, so the hypothesis at z gives β q. For a quotient of a proposition, q and Quot.mk r a are
    ///   proofs, (/), and the hypothesis at (/) gives it.
    /// - Quot.lift into a proposition β: f at a representative of q gives β.
    /// - Quot.mk of a proposition: Quot r is α, which holds since a proves it.
    /// </summary>
    private Proof QuotProofHolds(PCtx d, Expr body, string which)
    {
        string ph = d.Ph;
        if (which == "Quot.mk")
        {
            // body is Quot r (at α a proposition): ⟦Quot r⟧ unfolds to α, and (/) e. α is a's hypothesis.
            Expr qhead = Ops.Spine(body, out List<Expr> qa);
            string qty0 = TrIn(d, body);
            (Proof eq0, string x0, _) = QuotUnfold(d, qty0);
            Proof aIn = HypIn(d, $"(/) e. {x0}");
            _ = qhead;
            _ = qa;
            return pr.Apply("eleqtrrd", S(("ph", ph), ("A", "(/)"), ("B", x0), ("C", qty0)), aIn, eq0);
        }
        // The q the conclusion is about: the last binder, of type Quot r.
        FVar qf = d.Mems.Keys.Select(k => (Id: k, Ty: d.Types.TryGetValue(k, out Expr? t0) ? t0 : null))
            .Where(kv => kv.Ty is not null && Ops.Spine(kv.Ty, out _) is Const { } qc && BaseName(qc.Name) == "Quot")
            .Select(kv => (FVar)t.FVar(kv.Id)).LastOrDefault() ?? throw new Refused($"{which}: no q : Quot r in the context");
        var qm = d.Mems[qf.Id];
        string q = d.Vars[qf.Id], qty = qm.Ty;
        (Proof eqQ, string x, string qs) = QuotUnfold(d, qty);
        Proof qInQs = pr.Apply("eleqtrd", S(("ph", ph), ("A", q), ("B", qty), ("C", qs)), qm.P, eqQ);
        string goal = $"(/) e. {TrIn(d, body)}";
        string goalHead = which == "Quot.ind" ? Kid("class", goal[7..], "F") : "";

        // The hypothesis to use: for Quot.ind ∀ a, β (Quot.mk r a); for Quot.lift f : α → β.
        Proof hypP = d.Mems.Values.Select(m => m.P).LastOrDefault(p =>
        {
            string s0 = _d.Split(p.Proves).X;
            if (!s0.StartsWith("(/) e. if ( A. ", StringComparison.Ordinal))
            {
                return false;
            }
            string all = Kid("class", Kid("wff", s0, "B"), "ph");
            if (Kid("wff", all, "A") != x)
            {
                return false;
            }
            // Quot.lift: f : α → β, whose body is the conclusion; Quot.ind: ∀ a, β (Quot.mk r a), about β.
            string inner = Kid("wff", all, "ph");
            return which == "Quot.lift" ? inner == goal : inner.StartsWith($"(/) e. ( {goalHead} ` ", StringComparison.Ordinal);
        }) is { Proof: not null } found ? found : throw new Refused($"{which}'s hypothesis isn't in the context");
        string ite = Kid("wff", _d.Split(hypP.Proves).X, "B");

        if (qs == x)
        {
            // A quotient of a proposition: q is (/), and so is Quot.mk r a.
            Proof r0 = PropAt(ph, ite, "(/)", hypP, "(/)", qInQs, []);
            return Close(d, r0, goal);
        }
        string rel = Kid("class", qs, "R");
        string z = FreshFor(ph, qty, qs, ite, goal, q);
        string zx = $"{z} e. {x}", eqz = $"{q} = [ {z} ] {rel}";
        Proof ex = _d.Syl(qInQs, pr.Apply("elqsi", S(("x", z), ("A", x), ("B", q), ("R", rel))));
        string ctx1 = $"( {ph} /\\ {zx} )", ctx2 = $"( {ctx1} /\\ {eqz} )";
        Proof Up(Proof p) => _d.Syl(pr.Apply("simpll", S(("ph", ph), ("ps", zx), ("ch", eqz))), p);
        Proof zIn = pr.Apply("simplr", S(("ph", ph), ("ps", zx), ("ch", eqz)));
        Proof atZ = PropAt(ctx2, ite, "(/)", Up(hypP), z, zIn, [z]);
        Proof atQ;
        if (which == "Quot.lift")
        {
            atQ = atZ;   // β doesn't depend on q
        }
        else
        {
            // β at Quot.mk r z, which unfolds to [ z ] R, that is q.
            string bmk = Kid("wff", _d.Split(atZ.Proves).X, "B"), mkz = Kid("class", bmk, "A"), b = Kid("class", bmk, "F");
            string mktok = Kid("class", Kid("class", Kid("class", Kid("class", mkz, "F"), "F"), "F"), "F");
            string y = Kid("class", Kid("class", mkz, "F"), "A");
            (Proof eqMk, _, _) = Unfold(ctx2, mktok, [x, y, z], (i, dom) => i == 2 ? zIn : Up(HypIn(d, $"{(i == 0 ? x : y)} e. {dom}")));
            if (Rhs(eqMk) != $"[ {z} ] {rel}")
            {
                throw new Refused($"Quot.mk unfolds to {Rhs(eqMk)}, not [ {z} ] {rel}");
            }
            Proof mkIsQ = pr.Apply("eqtr4d", S(("ph", ctx2), ("A", mkz), ("B", $"[ {z} ] {rel}"), ("C", q)), eqMk,
                pr.Apply("simpr", S(("ph", ctx1), ("ps", eqz))));
            Proof fv = pr.Apply("fveq2d", S(("ph", ctx2), ("A", mkz), ("B", q), ("F", b)), mkIsQ);
            atQ = pr.Apply("eleqtrd", S(("ph", ctx2), ("A", "(/)"), ("B", bmk), ("C", $"( {b} ` {q} )")), atZ, fv);
        }
        string got = _d.Split(atQ.Proves).X;
        Proof imp = pr.Apply("ex", S(("ph", ctx1), ("ps", eqz), ("ch", got)), atQ);
        Proof rex = pr.Apply("rexlimdva", S(("ph", ph), ("x", z), ("A", x), ("ps", eqz), ("ch", got)), imp);
        return Close(d, pr.Apply("mpd", S(("ph", ph), ("ps", $"E. {z} e. {x} {eqz}"), ("ch", got)), ex, rex), goal);
    }

    /// <summary>
    /// ( d.Ph -> (/) e. ⟦Eq (Quot r) (Quot.mk r a) (Quot.mk r b)⟧ ) under Quot.sound's binders (IntroPiProp), from its
    /// hypothesis r a b: Eq unfolds to if ( Y = X , 1o , (/) ), and the two classes are equal (lean-sound-k). At level
    /// 0, where α is a proposition, both sides are proofs, (/), and equal outright.
    /// </summary>
    private Proof QuotSoundHolds(PCtx d, Expr body)
    {
        string goalTy = TrIn(d, body);
        if (Ops.Spine(_typing.Whnf(body), out List<Expr> ea) is not Const eqc || ea.Count != 3)
        {
            throw new Refused($"Quot.sound's statement isn't an equation: {goalTy}");
        }
        var texts = ea.Select(e => TrIn(d, e)).ToList();
        (Proof eqEq, _, _) = Unfold(d.Ph, Token(eqc.Name)!, texts, (i, dom) => Check(d, ea[i], i == 0 ? InferIn(d, ea[0]) : ea[0], dom));
        string ite = Rhs(eqEq);
        SyntaxTree n = pr.Parse("class", ite.Split(' '))!;
        if (n.Rule.Label != "cif")
        {
            throw new Refused($"{eqc.Name} doesn't unfold to a proposition: {ite}");
        }
        string phi = pr.Render(n.Children[0]);
        string x = texts[1], y = texts[2];
        Proof xy = x == y ? _d.Refl(d.Ph, x) : QuotMkEq(d, ea[1], ea[2]);
        Proof phiP = phi == $"{x} = {y}" ? xy : phi == $"{y} = {x}" ? _d.Symm(xy) : throw new Refused($"{eqc.Name}'s condition is {phi}");
        EnsureTowerLemmas();
        Proof inIf = _d.Syl(phiP, Bi2(ApplyId("lean-prop", S(("ph", phi)))));
        Proof r = pr.Apply("eleqtrrd", S(("ph", d.Ph), ("A", "(/)"), ("B", ite), ("C", Lhs(eqEq))), inIf, eqEq);
        return Lhs(eqEq) == goalTy ? r : pr.Apply("eleqtrd", S(("ph", d.Ph), ("A", "(/)"), ("B", Lhs(eqEq)), ("C", goalTy)), r, AlphaIn(d.Ph, Lhs(eqEq), goalTy));
    }

    /// <summary>
    /// ( d.Ph -> (/) e. ⟦Eq (∀ x, β x) f g⟧ ) under funext's binders (IntroPiProp), from its hypothesis ∀ x, f x = g x.
    /// The model's functions are ZFC functions on ⟦α⟧, so the two are equal when their values are (eqfnfvd). Lean's
    /// own proof of funext goes through Quot.sound and Quot.liftOn; the statement is the same, and here it needs
    /// neither. Where β is a family of propositions both sides are proofs, (/), and equal outright.
    /// </summary>
    private Proof FunextHolds(PCtx d, Expr body)
    {
        string goalTy = TrIn(d, body);
        if (Ops.Spine(_typing.Whnf(body), out List<Expr> ea) is not Const eqc || ea.Count != 3)
        {
            throw new Refused($"funext's statement isn't an equation: {goalTy}");
        }
        var texts = ea.Select(e => TrIn(d, e)).ToList();
        (Proof eqEq, _, _) = Unfold(d.Ph, Token(eqc.Name)!, texts, (i, dom) => Check(d, ea[i], i == 0 ? InferIn(d, ea[0]) : ea[0], dom));
        string ite = Rhs(eqEq);
        SyntaxTree n = pr.Parse("class", ite.Split(' '))!;
        if (n.Rule.Label != "cif")
        {
            throw new Refused($"{eqc.Name} doesn't unfold to a proposition: {ite}");
        }
        string phi = pr.Render(n.Children[0]);
        string f = texts[1], g = texts[2];
        Proof fg = f == g ? _d.Refl(d.Ph, f) : FunctionsEqual(d, texts[0], f, g, h => Check(d, h == f ? ea[1] : ea[2], ea[0], texts[0]));
        Proof phiP = phi == $"{f} = {g}" ? fg : phi == $"{g} = {f}" ? _d.Symm(fg)
            : pr.Parse("wff", phi.Split(' ')) is { Rule.Label: "wceq" } w
                ? EqualityOf(d.Ph, $"{f} = {g}", fg, pr.Render(w.Children[0]), pr.Render(w.Children[1]), eqc.Name)
                : throw new Refused($"{eqc.Name}'s condition is {phi}");
        EnsureTowerLemmas();
        Proof inIf = _d.Syl(phiP, Bi2(ApplyId("lean-prop", S(("ph", phi)))));
        Proof r = pr.Apply("eleqtrrd", S(("ph", d.Ph), ("A", "(/)"), ("B", ite), ("C", Lhs(eqEq))), inIf, eqEq);
        return Lhs(eqEq) == goalTy ? r : pr.Apply("eleqtrd", S(("ph", d.Ph), ("A", "(/)"), ("B", Lhs(eqEq)), ("C", goalTy)), r, AlphaIn(d.Ph, Lhs(eqEq), goalTy));
    }

    /// <summary>
    /// ( d.Ph -> f = g ) for two members of the function type ty, X_ z e. A B or ( B ^m A ), from a hypothesis of the
    /// context that their values are equal at every z in A: a Π-proposition (/) e. if ( A. z e. A … , 1o , (/) ) whose
    /// body, at z, is an equation between ( f ` z ) and ( g ` z ).
    /// </summary>
    private Proof FunctionsEqual(PCtx d, string ty, string f, string g, Func<string, Proof> isIn)
    {
        SyntaxTree tn = pr.Parse("class", ty.Split(' '))!;
        bool dep = tn.Rule.Label == "cixp";
        if (!dep && !(tn.Rule.Label == "co" && pr.Render(tn.Children[2]) == "^m"))
        {
            throw new Refused($"funext at a type that isn't a function type in the model: {ty}");
        }
        string dom = pr.Render(tn.Children[1]);
        var members = new Dictionary<string, Proof>();
        Proof Fn(string h)
        {
            Proof mem = members[h] = TryHyp(d, $"{h} e. {ty}") ?? HypAlpha(d, h, ty) ?? isIn(h);
            return _d.Syl(mem, dep
                ? pr.Apply("ixpfn", S(("F", h), ("x", pr.Render(tn.Children[0])), ("A", dom), ("B", pr.Render(tn.Children[2]))))
                : pr.Apply("elmapfn", S(("A", h), ("B", pr.Render(tn.Children[0])), ("C", dom))));
        }
        Proof fFn = Fn(f), gFn = Fn(g);
        string z = FreshFor(d.Ph, f, g, ty, string.Join(' ', d.Binders));
        PCtx e = EnterText(d, z, dom);
        string fz = $"( {f} ` {z} )", gz = $"( {g} ` {z} )";
        // The context's facts, carried into the binder's context (EnterText weakens each by the new hypothesis).
        foreach ((Proof here, string h) in Facts(e).Reverse())
        {
            if (!h.StartsWith("(/) e. if ( A. ", StringComparison.Ordinal))
            {
                continue;
            }
            Proof at;
            string psi;
            try
            {
                (at, psi) = TextApplyProp(e.Ph, here, h[7..], z, dm => TryHyp(e, $"{z} e. {dm}") ?? HypAlpha(e, z, dm) ?? throw new Refused($"{z} isn't in {dm}"));
            }
            catch (Refused ex)
            {
                Debug($"FunctionsEqual: {h}: at {z}: {ex.Message}");
                continue;
            }
            Debug($"FunctionsEqual: {h}: at {z}: {psi} (want {fz} and {gz})");
            // psi: (/) e. ( ( ( lean.Eq ` T ) ` ( f ` z ) ) ` ( g ` z ) ), or the two the other way round. Over a
            // proposition's proofs (funext.{0,1}: WellFounded.Nat.fix_eq, in mathlib's headline cone), a variable of the
            // domain is translated as the proof (/), so the values compared are at (/), and z is (/) (lean-pf0).
            string f0 = $"( {f} ` (/) )", g0 = $"( {g} ` (/) )";
            bool atZero = false;
            if (!psi.StartsWith("(/) e. ", StringComparison.Ordinal) || ConstApp(psi[7..]) is not (Name eqn, List<string> eargs) || eargs.Count != 3)
            {
                continue;
            }
            // The two values, up to one β-step and renamed bound variables: f and g may be function terms (funext in the
            // lowered tower, Families.cs), whose values at z the hypothesis states reduced.
            (Proof L, Proof R, bool Turned)? sides =
                ValueIs(e, fz, eargs[1]) is Proof l1 && ValueIs(e, gz, eargs[2]) is Proof r1 ? (l1, r1, false)
                : ValueIs(e, gz, eargs[1]) is Proof l2 && ValueIs(e, fz, eargs[2]) is Proof r2 ? (l2, r2, true) : ((Proof, Proof, bool)?)null;
            if (sides is null)
            {
                if (!(eargs[1] == f0 && eargs[2] == g0 || eargs[1] == g0 && eargs[2] == f0) || TryHyp(e, $"{dom} e. 2o") is null)
                {
                    continue;
                }
                atZero = true;
            }
            // At (/): (/) is in the domain (z is in it and is (/)), so the values at (/) are in the family's type there
            // (fvixp, or elmapi and ffvelcdmd for maps).
            Proof? zIs0 = null;
            if (atZero)
            {
                EnsurePf0();
                zIs0 = _d.Syl(_d.Jca(TryHyp(e, $"{dom} e. 2o")!.Value, TryHyp(e, $"{z} e. {dom}") ?? throw new Refused($"no {z} e. {dom}")),
                    pr.Apply("lean-pf0", S(("A", dom), ("B", z))));
            }
            Proof AtZeroIn(string h, string dm)
            {
                Proof zeroIn = pr.Apply("eqeltrrd", S(("ph", e.Ph), ("A", z), ("B", "(/)"), ("C", dom)), zIs0!.Value,
                    TryHyp(e, $"{z} e. {dom}") ?? throw new Refused($"no {z} e. {dom}"));
                Proof hIn = TryHyp(e, $"{h} e. {ty}") ?? HypAlpha(e, h, ty) ?? throw new Refused($"no hypothesis that {h} is in {ty}");
                string fam = pr.Render(tn.Children[dep ? 2 : 0]);
                if (dep)
                {
                    string bv = pr.Render(tn.Children[0]);
                    if (fam.Split(' ').Contains(bv) || fam != dm)
                    {
                        throw new Refused($"the family {fam} depends on {bv}");
                    }
                    Proof same = pr.Apply("a1i", S(("ph", $"{fam} = {fam}"), ("ps", $"{bv} = (/)")), pr.Apply("eqid", S(("A", fam))));
                    return _d.Syl(_d.Jca(hIn, zeroIn), pr.Apply("fvixp", S(("x", bv), ("C", "(/)"), ("B", fam), ("D", fam), ("F", h), ("A", dom)), same));
                }
                Proof isF = _d.Syl(hIn, pr.Apply("elmapi", S(("A", h), ("B", fam), ("C", dom))));
                return pr.Apply("ffvelcdmd", S(("ph", e.Ph), ("F", h), ("A", dom), ("B", fam), ("C", "(/)")), isF, zeroIn);
            }
            // A function term's value at z is in its type because the function is in the function type, which its Lean term
            // shows. The value's text alone may not: Nat.gcd's recursive call takes a proof that its argument is smaller,
            // and every proof's text is (/).
            Proof AtZ(string whole, string dm)
            {
                try
                {
                    string h = whole == fz ? f : g;
                    (Proof inT, string at1) = ApplyText(e.Ph, Weaken(members[h], $"{z} e. {dom}"), h, ty, z,
                        TryHyp(e, $"{z} e. {dom}") ?? throw new Refused($"no {z} e. {dom}"));
                    return Retype(e, whole, inT, at1, dm);
                }
                catch (Refused ex)
                {
                    Debug($"FunctionsEqual: {whole} in {dm} by its function: {ex.Message}");
                    return TextMem(e, whole, dm);
                }
            }
            (Proof eqAt, _, _) = Unfold(e.Ph, Token(eqn)!, eargs, (i, dm) =>
                TryHyp(e, $"{eargs[i]} e. {dm}") ?? HypAlpha(e, eargs[i], dm)
                ?? (sides is { } sd && i > 0 && Lhs(i == 1 ? sd.L : sd.R) is string whole && whole != eargs[i]
                    ? pr.Apply("eqeltrrd", S(("ph", e.Ph), ("A", whole), ("B", eargs[i]), ("C", dm)), i == 1 ? sd.L : sd.R, AtZ(whole, dm)) : (Proof?)null)
                ?? (atZero && eargs[i] == f0 ? AtZeroIn(f, dm) : atZero && eargs[i] == g0 ? AtZeroIn(g, dm) : TextMem(e, eargs[i], dm)));
            SyntaxTree it = pr.Parse("class", Rhs(eqAt).Split(' '))!;
            if (it.Rule.Label != "cif")
            {
                throw new Refused($"{eqn} doesn't unfold to a proposition: {Rhs(eqAt)}");
            }
            string cond = pr.Render(it.Children[0]);
            Proof inIf = pr.Apply("eleqtrd", S(("ph", e.Ph), ("A", "(/)"), ("B", psi[7..]), ("C", Rhs(eqAt))), at, eqAt);
            Proof holds = _d.Syl(inIf, Bi1(ApplyId("lean-prop", S(("ph", cond)))));
            Proof values;
            if (atZero)
            {
                Proof at0 = EqualityOf(e.Ph, cond, holds, f0, g0, eqn);
                Proof fAt = pr.Apply("fveq2d", S(("ph", e.Ph), ("A", z), ("B", "(/)"), ("F", f)), zIs0!.Value);
                Proof gAt = pr.Apply("fveq2d", S(("ph", e.Ph), ("A", z), ("B", "(/)"), ("F", g)), zIs0!.Value);
                values = _d.Trans(_d.Trans(fAt, at0), _d.Symm(gAt));
            }
            else
            {
                (Proof l, Proof r, bool turned) = sides!.Value;
                values = _d.Trans(_d.Trans(l, EqualityOf(e.Ph, cond, holds, eargs[1], eargs[2], eqn)), _d.Symm(r));
                values = turned ? _d.Symm(values) : values;
            }
            return pr.Apply("eqfnfvd", S(("ph", d.Ph), ("F", f), ("G", g), ("A", dom), ("x", z)), fFn, gFn, values);
        }
        Debug($"FunctionsEqual: none of {Facts(e).Count()} facts; context {d.Ph}");
        throw new Refused($"no hypothesis that {f} and {g} have the same values on {dom}");
    }

    /// <summary>( e.Ph -> value = text ), when text is value or what it reduces to at its head, up to bound variables' names.</summary>
    private Proof? ValueIs(PCtx e, string value, string text)
    {
        if (value == text)
        {
            return _d.Refl(e.Ph, value);
        }
        try
        {
            return BetaHead(e, value) is (Proof beta, string to) ? _d.Trans(beta, AlphaIn(e.Ph, to, text)) : AlphaIn(e.Ph, value, text);
        }
        catch (Refused)
        {
            return null;
        }
    }

    /// <summary>
    /// ( ph -> a = b ) from ( ph -> cond ), for cond the equation a = b or b = a, whose bound variables unfolding Eq may
    /// have renamed (two functions given as terms, at a value that is itself a function).
    /// </summary>
    private Proof EqualityOf(string ph, string cond, Proof holds, string a, string b, Name eqn)
    {
        if (cond == $"{a} = {b}")
        {
            return holds;
        }
        if (cond == $"{b} = {a}")
        {
            return _d.Symm(holds);
        }
        SyntaxTree w = pr.Parse("wff", cond.Split(' '))!;
        if (w.Rule.Label == "wceq")
        {
            string l = pr.Render(w.Children[0]), r = pr.Render(w.Children[1]);
            foreach ((string from, string to, bool turned) in new[] { (l, r, false), (r, l, true) })
            {
                try
                {
                    return _d.Trans(_d.Trans(AlphaIn(ph, a, from), turned ? _d.Symm(holds) : holds), AlphaIn(ph, to, b));
                }
                catch (Refused)
                {
                }
            }
        }
        throw new Refused($"{eqn}'s condition is {cond}");
    }

    /// <summary>( d.Ph -> Quot.mk r a = Quot.mk r b ), by lean-sound-k at a, b and the hypothesis r a b.</summary>
    private Proof QuotMkEq(PCtx d, Expr ma, Expr mb)
    {
        if (Ops.Spine(ma, out List<Expr> aa) is not Const mk || BaseName(mk.Name) != "Quot.mk" || aa.Count != 3
            || Ops.Spine(mb, out List<Expr> ba) is not Const mk2 || mk2.Name != mk.Name || ba.Count != 3)
        {
            throw new Refused("Quot.sound's sides aren't Quot.mk");
        }
        string label = QuotSoundLemma(mk.Name);
        List<Expr> doms = PiDomains(env.Find(mk.Name)!.Type, aa);
        var args = new List<(string, Expr, Expr)> { ("A", aa[0], doms[0]), ("B", aa[1], doms[1]), ("C", aa[2], doms[2]), ("D", ba[2], doms[2]) };
        return InstLemma(d, label, args);
    }

    /// <summary>
    /// lean-sound-k: |- ( ( ( ( ( ( U e. lean.-tower /\ A e. D0 ) /\ B e. D1 ) /\ C e. A ) /\ D e. A ) /\ (/) e. ( ( B ` C ) ` D ) )
    /// -> ( ( ( ( lean.Quot.mk.{k} ` U ) ` A ) ` B ) ` C ) = ( … ` D ) ). The pairs r relates are in the quotient's
    /// relation R, which contains them by definition (opabssxp, ssintrab), so C R D, and R being an equivalence
    /// relation (riiner, as for the computation rule) their classes are equal (erth).
    /// </summary>
    private string QuotSoundLemma(Name mkN)
    {
        string label = $"lean-sound-{LabelPart($"{mkN}")}";
        if (Has(label))
        {
            return label;
        }
        Define(mkN);
        string mk = Token(mkN)!;
        List<string> md = Domains(mk, ["A", "B", "C"], 3);
        if (md[2] != "A")
        {
            throw new Refused($"{mkN}'s third argument ranges over {md[2]}, not A");
        }
        string ph = Conj([UHyp, $"A e. {md[0]}", $"B e. {md[1]}", "C e. A", "D e. A", "(/) e. ( ( B ` C ) ` D )"]);
        Proof H(string ctx, string h) => Hyp(ctx, h) ?? throw new Refused($"no hypothesis {h}");
        (Proof eqC, _, _) = Unfold(ph, mk, ["A", "B", "C"], (i, dom) => H(ph, $"{"ABC"[i]} e. {dom}"));
        (Proof eqD, _, _) = Unfold(ph, mk, ["A", "B", "D"], (i, dom) => H(ph, $"{"ABD"[i]} e. {dom}"));
        string rel = $"( ( ( {QuotEqv} ` U ) ` A ) ` B )";
        if (Rhs(eqC) != $"[ C ] {rel}")
        {
            throw new Refused($"{mkN} unfolds to {Rhs(eqC)}, not [ C ] {rel}");
        }
        var (eqE, ebody, sq, sx, pw, Phi, _, r0, _, erR) = Eqv(ph, md[0], "C D", H);
        // r0 C_ R: r0 C_ ( A X. A ) (opabssxp), and r0 is inside every relation intersected (ssintrab).
        string sv = Kid("class", sx, "x"), phi = Kid("class", sx, "ph");
        Proof inSq = pr.Apply("opabssxp", S(("x", Kid("class", r0, "x")), ("y", Kid("class", r0, "y")), ("A", "A"), ("B", "A"),
            ("ph", Kid("wff", Kid("class", r0, "ph"), "ps"))));
        Proof each = pr.Apply("rgen", S(("x", sv), ("A", pw), ("ph", $"( {phi} -> {r0} C_ {sv} )")),
            _d.Lift($"{sv} e. {pw}", pr.Apply("simpl", S(("ph", $"{r0} C_ {sv}"), ("ps", $"{sv} Er A")))));
        Proof inInt = pr.Apply("mpbir", S(("ph", $"{r0} C_ |^| {sx}"), ("ps", $"A. {sv} e. {pw} ( {phi} -> {r0} C_ {sv} )")), each,
            pr.Apply("ssintrab", S(("A", r0), ("x", sv), ("B", pw), ("ph", phi))));
        Proof inE = pr.Apply("mpbi", S(("ph", $"( {r0} C_ {sq} /\\ {r0} C_ |^| {sx} )"), ("ps", $"{r0} C_ {ebody}")),
            pr.Apply("pm3.2i", S(("ph", $"{r0} C_ {sq}"), ("ps", $"{r0} C_ |^| {sx}")), inSq, inInt),
            pr.Apply("ssin", S(("A", r0), ("B", sq), ("C", $"|^| {sx}"))));
        Proof inR = pr.Apply("sseqtrrd", S(("ph", ph), ("A", r0), ("B", ebody), ("C", rel)), _d.Lift(ph, inE), eqE);
        // C r0 D, from C e. A, D e. A and the hypothesis (opelopabg, df-br).
        string b = Kid("class", r0, "x"), c = Kid("class", r0, "y"), body = Kid("class", r0, "ph");
        string mid = Subst(body, b, "C");
        Proof s1 = _d.Congruence("wff", Subst(body, b, "Z"), "Z", pr.Apply("id", S(("ph", $"{b} = C"))));
        Proof s2 = _d.Congruence("wff", Subst(mid, c, "Z"), "Z", pr.Apply("id", S(("ph", $"{c} = D"))));
        string fin = Subst(mid, c, "D");
        Proof ope = pr.Apply("opelopabg", S(("x", b), ("y", c), ("A", "C"), ("B", "D"), ("V", "A"), ("W", "A"), ("ph", body), ("ps", mid), ("ch", fin)),
            s1, s2);
        Proof cd = _d.Jca(H(ph, "C e. A"), H(ph, "D e. A"));
        Proof inR0 = pr.Apply("mpbird", S(("ph", ph), ("ps", $"<. C , D >. e. {r0}"), ("ch", fin)),
            _d.Jca(cd, H(ph, "(/) e. ( ( B ` C ) ` D )")), _d.Syl(cd, ope));
        Proof br0 = pr.Apply("sylibr", S(("ph", ph), ("ps", $"<. C , D >. e. {r0}"), ("ch", $"C {r0} D")), inR0, pr.Apply("df-br", S(("A", "C"), ("R", r0), ("B", "D"))));
        Proof brR = pr.Apply("mpd", S(("ph", ph), ("ps", $"C {r0} D"), ("ch", $"C {rel} D")), br0,
            pr.Apply("ssbrd", S(("ph", ph), ("A", r0), ("B", rel), ("C", "C"), ("D", "D")), inR));
        Proof cls = pr.Apply("mpbid", S(("ph", ph), ("ps", $"C {rel} D"), ("ch", $"[ C ] {rel} = [ D ] {rel}")), brR,
            pr.Apply("erth", S(("ph", ph), ("R", rel), ("X", "A"), ("A", "C"), ("B", "D")), erR, H(ph, "C e. A")));
        Proof r = _d.Trans(_d.Trans(eqC, cls), _d.Symm(eqD));
        EmitLemma(label, $"Quot.sound in the model: {mkN} r a = {mkN} r b when r a b.", r);
        return label;
    }

    /// <summary>The proof, if it proves the goal; else refused.</summary>
    private Proof Close(PCtx d, Proof p, string goal) =>
        _d.Split(p.Proves).X == goal ? p : throw new Refused($"the quotient's typing came out as {_d.Split(p.Proves).X}, not {goal}");

    /// <summary>
    /// For Q = ( ( ( lean.Quot.{k} ` U ) ` x ) ` y ): ( d.Ph -> Q = qs ), with x, and qs = ( x /. R ) (or x itself, at
    /// a proposition α).
    /// </summary>
    private (Proof Eq, string X, string Qs) QuotUnfold(PCtx d, string qty)
    {
        string qf1 = Kid("class", qty, "F");
        string x = Kid("class", qf1, "A"), y = Kid("class", qty, "A");
        string qtok = Kid("class", Kid("class", qf1, "F"), "F");
        (Proof eqQ, _, _) = Unfold(d.Ph, qtok, [x, y], (i, dom) => HypIn(d, $"{(i == 0 ? x : y)} e. {dom}"));
        return (eqQ, x, Rhs(eqQ));
    }
    /// <summary>
    /// The quotient's computation rule as a conversion step: Quot.lift f h (Quot.mk r a) ⟶ f a, by the rule proved as
    /// a lemma (lean-iota-Quot.lift.{k,l}, <see cref="QuotLiftIota(Name, Name)"/>), as a recursor at a constructor is.
    /// Null when the quotient argument isn't Quot.mk, or at level 0 (where Quot.mk or Quot.lift is a proof).
    /// </summary>
    private (Expr, Proof)? QuotIotaStep(PCtx c, Const head, List<Expr> args)
    {
        (Expr maj, Proof pm) = WhnfFull(c, args[5]);
        if (Ops.Spine(maj, out List<Expr> margs) is not Const mk || BaseName(mk.Name) != "Quot.mk" || margs.Count != 3)
        {
            return null;
        }
        string label = $"lean-iota-{LabelOf(head.Name)}";
        if (!Has(label))
        {
            try
            {
                var (stmt, proof, _) = QuotLiftIota(head.Name, mk.Name);
                EmitLemma(label, $"The computation rule of the quotient: {head.Name} f h ({mk.Name} r a) = f a.", (proof, stmt));
            }
            catch (Refused) when (_values.TryGetValue(Token(head.Name)!, out string? lv) && lv == "(/)" || _values.TryGetValue(Token(mk.Name)!, out string? mv) && mv == "(/)")
            {
                return null;
            }
        }
        Proof e1 = ArgCong(c, head, args, 5, pm);
        ConstInfo lci = env.Find(head.Name)!, mci = env.Find(mk.Name)!;
        List<Expr> ldoms = PiDomains(lci.Type, args.Take(5).ToList());
        List<Expr> mdoms = PiDomains(mci.Type, margs);
        var largs = new List<(string, Expr, Expr)>();
        for (int i = 0; i < 5; i++)
        {
            largs.Add((ClassVars[i], args[i], ldoms[i]));
        }
        largs.Add((ClassVars[5], margs[2], mdoms[2]));
        Proof iota = InstLemma(c, label, largs);
        Proof e2 = AppCong(c, iota, args.Skip(6));
        Proof joined = _d.Trans(_d.Trans(e1, AlphaIn(c.Ph, Rhs(e1), Lhs(e2))), e2);
        Expr reduct = t.MkApp(t.App(args[3], margs[2]), args.Skip(6));
        return (reduct, Reconcile(c, joined, reduct));
    }
}
