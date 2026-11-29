using TenetZfc.Metamath;
using Proof = (System.Collections.Generic.List<string> Proof, TenetZfc.Metamath.Expr Proves);

namespace TenetZfc;

/// <summary>
/// Induction on a proposition that isn't recursive, by cases: several constructors (Or), or one with fields (Exists),
/// with or without indices (Int.NonNeg): its recursor at a motive
/// into Prop, typed for the theorem translator (docs/milestone3.md, "Theorems across Init").
/// </summary>
public sealed partial class Model
{
    /// <summary>
    /// lean-ind-I for such a proposition I. Under the recursor's binders (params, motive M, minors, major t), the goal
    /// is (/) e. ( M ` (/) ): every proof is (/). The major premise makes I's condition hold, a disjunction of the
    /// constructors' cases, E. z1 e. D1 … ψ over their fields (ProveCase builds the same disjunction). In case j each
    /// field's proposition D_i holds, since z_i is in it (lean-pf), so minor premise j, a Π-proposition over the fields,
    /// applies at (/) for each, and gives ( M ` (/) ) (jaod over the cases, rexlimdva over the fields).
    /// </summary>
    private (string, string) PropCasesRecLemma(Const k, ConstInfo rec, ConstInfo ind, Name iname)
    {
        EnsureTowerLemmas();
        EnsurePf();
        var c = new PCtx { Ph = UHyp };
        Expr ty0 = _ops.InstantiateLevels(rec.Type, rec.LevelParams, k.Levels);
        string tyText = TrIn(c, ty0);
        int np = ind.NumParams, ni = ind.NumIndices, nm = rec.NumMinors, nb = np + rec.NumMotives + nm;
        string itok = Token(iname)!;
        Proof p = IntroPiProp(c, ty0, (d, body) =>
        {
            var vs = d.Binders.TakeLast(nb + ni + 1).ToList();
            string Ty(string v) => Conjuncts(d.Ph).First(x => x.StartsWith($"{v} e. ", StringComparison.Ordinal))[(v.Length + 4)..];
            string goal = $"(/) e. {TrIn(d, body)}";
            string pMajor = Ty(vs[^1]);
            Proof major = HypIn(d, $"(/) e. {pMajor}");
            var texts = d.Vars.Values.ToHashSet();
            // The parameters, then the indices (Int.NonNeg's integer): I's set at them is if ( cases , 1o , (/) ).
            var iargs = vs.Take(np).Concat(vs.Skip(nb).Take(ni)).Select(v => texts.Contains(v) ? v : "(/)").ToList();
            (Proof eqI, _, _) = Unfold(d.Ph, itok, iargs, (i, dom) => HypIn(d, $"{iargs[i]} e. {dom}"));
            Proof inIf = pr.Apply("eleqtrd", S(("ph", d.Ph), ("A", "(/)"), ("B", pMajor), ("C", Rhs(eqI))), major,
                AlphaIn(d.Ph, pMajor, Lhs(eqI)) is var a1 ? _d.Trans(a1, eqI) : eqI);
            SyntaxTree ifn = pr.Parse("class", Rhs(eqI).Split(' '))!;
            if (ifn.Rule.Label != "cif")
            {
                throw new Refused($"{iname} doesn't unfold to a proposition: {Rhs(eqI)}");
            }
            string cond = pr.Render(ifn.Children[0]);
            Proof holds = _d.Syl(inIf, Bi1(ApplyId("lean-prop", S(("ph", cond)))));

            // ( ctx -> ( w -> goal ) ) for case j, w = E. z1 e. D1 … ψ: down the fields, then minor j at (/) for each.
            Proof Case(string ctx, string w, int j, List<string> fields)
            {
                SyntaxTree n = pr.Parse("wff", w.Split(' '))!;
                if (n.Rule.Label == "wrex")
                {
                    string wbody = pr.Render(n.Children[0]), a = pr.Render(n.Children[1]), dom = pr.Render(n.Children[2]);
                    if (ctx.Split(' ').Contains(a) || goal.Split(' ').Contains(a))
                    {
                        string a2 = FreshFor(ctx, w, goal);
                        string w2 = $"E. {a2} e. {dom} {SubstFree(wbody, a, a2)}";
                        Proof eqv = _d.Lift(ctx, pr.Apply("mptru", S(("ph", $"( {w} <-> {w2} )")), Alpha("wff", w, w2)!.Value));
                        return pr.Apply("sylbid", S(("ph", ctx), ("ps", w), ("ch", w2), ("th", goal)), eqv, Case(ctx, w2, j, fields));
                    }
                    string ctx2 = $"( {ctx} /\\ {a} e. {dom} )";
                    Proof inner = Case(ctx2, wbody, j, [.. fields, a]);
                    return pr.Apply("rexlimdva", S(("ph", ctx), ("x", a), ("A", dom), ("ps", wbody), ("ch", goal)), inner);
                }
                // The fields are entered: apply minor j to (/) once per field.
                string minor = vs[np + 1 + j];
                string ty = Ty(minor);
                Proof m = WeakenTo(ctx, HypIn(d, $"(/) e. {ty}"));
                var asProof = new HashSet<string>();
                foreach (string f in fields)
                {
                    string fdom = Conjuncts(ctx).First(x => x.StartsWith($"{f} e. ", StringComparison.Ordinal))[(f.Length + 4)..];
                    if (fields.Any(g => asProof.Contains(g) && fdom.Split(' ').Contains(g)))
                    {
                        throw new Refused($"{iname}'s case {j} has a field whose proposition mentions a proof field: {fdom}");
                    }
                    // A proof field is applied as (/), which its proposition holds at; a data field (Exists.intro's
                    // witness) as itself, so the fields after it may mention it.
                    Proof? inh;
                    try
                    {
                        inh = Inhabited(ctx, f, fdom);
                    }
                    catch (Refused)
                    {
                        inh = null;
                    }
                    string arg = inh is null ? f : "(/)";
                    Proof argIn = inh ?? HypIn(new PCtx { Ph = ctx }, $"{f} e. {fdom}");
                    if (inh is not null)
                    {
                        asProof.Add(f);
                    }
                    (m, string inst) = TextApplyProp(ctx, m, ty, arg, dom => dom == fdom
                        ? argIn
                        : pr.Apply("eleqtrd", S(("ph", ctx), ("A", arg), ("B", fdom), ("C", dom)), argIn, AlphaIn(ctx, fdom, dom)));
                    ty = inst[7..];
                }
                string got = $"(/) e. {ty}";
                if (ni > 0)
                {
                    // With indices the case ends in equalities, index = the constructor's (Int.NonNeg.mk n: v = ofNat n):
                    // the minor premise holds at the constructor's indices, so rewrite the goal's along them.
                    return pr.Apply("ex", S(("ph", ctx), ("ps", w), ("ch", goal)), IndexedCase(ctx, w, m, ty, goal, iname));
                }
                Proof g = got == goal ? m : pr.Apply("eleqtrd", S(("ph", ctx), ("A", "(/)"), ("B", ty), ("C", goal[7..])), m, AlphaIn(ctx, ty, goal[7..]));
                return pr.Apply("a1d", S(("ph", ctx), ("ps", goal), ("ch", w)), g);
            }
            // ( d.Ph -> ( cond -> goal ) ) over the left-nested disjunction of the cases.
            Proof Cases(string w, int count)
            {
                if (count == 1)
                {
                    return Case(d.Ph, w, 0, []);
                }
                SyntaxTree n = pr.Parse("wff", w.Split(' '))!;
                if (n.Rule.Label != "wo")
                {
                    throw new Refused($"a proposition's cases aren't a disjunction: {w}");
                }
                string l = pr.Render(n.Children[0]), r = pr.Render(n.Children[1]);
                Proof left = count == 2 ? Case(d.Ph, l, 0, []) : Cases(l, count - 1);
                return pr.Apply("jaod", S(("ph", d.Ph), ("ps", l), ("ch", goal), ("th", r)), left, Case(d.Ph, r, count - 1, []));
            }
            return pr.Apply("mpd", S(("ph", d.Ph), ("ps", cond), ("ch", goal)), holds, Cases(cond, ind.Ctors.Length));
        });
        string label = $"lean-ind-{LabelPart($"{iname}")}";
        EmitLemma(label, $"Induction on {iname}: its recursor at a motive into Prop, by cases.", p);
        _propRec[k.Name] = (label, tyText);
        return (label, tyText);
    }

    /// <summary>
    /// ( ( ctx /\ w ) -> goal ) for a case of an indexed proposition whose fields are entered: w is the case's
    /// equalities, index = term (a conjunction of them), m is ( ctx -> (/) e. ty ), the minor premise applied to the
    /// fields, and ty is goal's class with each index replaced by its term. Each equality rewrites the goal's index
    /// (as SubstRecLemma does for Eq), and what is left is ty up to bound variables.
    /// </summary>
    private Proof IndexedCase(string ctx, string w, Proof m, string ty, string goal, Name iname)
    {
        string ctx2 = $"( {ctx} /\\ {w} )";
        var eqs = new List<Proof>();
        void Split(string x, Proof px)
        {
            SyntaxTree xn = pr.Parse("wff", x.Split(' '))!;
            if (xn.Rule.Label == "wa")
            {
                string l = pr.Render(xn.Children[0]), r = pr.Render(xn.Children[1]);
                Split(l, pr.Apply("simpld", S(("ph", ctx2), ("ps", l), ("ch", r)), px));
                Split(r, pr.Apply("simprd", S(("ph", ctx2), ("ps", l), ("ch", r)), px));
            }
            else if (xn.Rule.Label == "wceq")
            {
                eqs.Add(px);
            }
            else if (xn.Rule.Label != "wtru")
            {
                throw new Refused($"{iname}'s case doesn't end in equalities between its indices: {x}");
            }
        }
        Split(w, pr.Apply("simpr", S(("ph", ctx), ("ps", w))));
        string goalC = goal[7..];
        Proof cur = _d.Refl(ctx2, goalC);
        foreach (Proof e in eqs)
        {
            (string ix, _, _) = _d.Sides(_d.Split(e.Proves).X);
            if (ix.Contains(' '))
            {
                continue;   // not an index variable (an index the terms write as (/), a proof)
            }
            string hole = SubstFree(Rhs(cur), ix, "Z");
            if (hole.Split(' ').Contains("Z"))
            {
                cur = _d.Trans(cur, _d.Congruence("class", hole, "Z", e));
            }
        }
        Proof toMinor = _d.Trans(cur, AlphaIn(ctx2, Rhs(cur), ty));
        Proof m2 = pr.Apply("adantr", S(("ph", ctx), ("ps", $"(/) e. {ty}"), ("ch", w)), m);
        return pr.Apply("eleqtrrd", S(("ph", ctx2), ("A", "(/)"), ("B", ty), ("C", goalC)), m2, toMinor);
    }

    /// <summary>( ctx -> X ) from ( d.Ph -> X ), ctx being d.Ph with more conjuncts on the right.</summary>
    private Proof WeakenTo(string ctx, Proof p)
    {
        (string h, string x) = _d.Split(p.Proves);
        while (ctx != h)
        {
            SyntaxTree n = pr.Parse("wff", ctx.Split(' '))!;
            if (n.Rule.Label != "wa")
            {
                throw new Refused($"{h} isn't a part of {ctx}");
            }
            string l = pr.Render(n.Children[0]);
            p = WeakenTo(l, p);
            return pr.Apply("adantr", S(("ph", l), ("ps", x), ("ch", pr.Render(n.Children[1]))), p);
        }
        return p;
    }

    /// <summary>
    /// ( ctx -> (/) e. dom ) from ctx's a e. dom, dom a proposition: a hypothesis dom e. 2o (lean-pf), or dom itself
    /// if ( χ , 1o , (/) ) (elif0, lean-prop).
    /// </summary>
    private Proof Inhabited(string ctx, string a, string dom)
    {
        Proof aIn = Hyp(ctx, $"{a} e. {dom}") ?? throw new Refused($"no hypothesis {a} e. {dom}");
        if (Hyp(ctx, $"{dom} e. 2o") is Proof isProp)
        {
            EnsurePf();
            return _d.Syl(_d.Jca(isProp, aIn), pr.Apply("lean-pf", S(("A", dom), ("B", a))));
        }
        SyntaxTree dn = pr.Parse("class", dom.Split(' '))!;
        if (ConstApp(dom) is (Name, List<string> cargs) && cargs.Count > 0)
        {
            // An applied proposition former (Nat.le n m): a proposition by its typing lemma.
            Proof? isProp2;
            try
            {
                isProp2 = PropIn2o(new PCtx { Ph = ctx }, dom);
            }
            catch (Refused)
            {
                isProp2 = null;
            }
            if (isProp2 is Proof ip)
            {
                EnsurePf();
                return _d.Syl(_d.Jca(ip, aIn), pr.Apply("lean-pf", S(("A", dom), ("B", a))));
            }
        }
        if (dn.Rule.Label == "cfv")
        {
            // A predicate's value, ( P ` b ) with P e. ( 2o ^m D ) and b e. D: a proposition (elmapi, ffvelcdm).
            string pf = pr.Render(dn.Children[1]), b = pr.Render(dn.Children[0]);
            string? ph = Conjuncts(ctx).FirstOrDefault(x => x.StartsWith($"{pf} e. ( 2o ^m ", StringComparison.Ordinal));
            if (ph is not null)
            {
                string dd = ph[$"{pf} e. ( 2o ^m ".Length..^2];
                if (Hyp(ctx, $"{b} e. {dd}") is Proof bIn)
                {
                    Proof fm = _d.Syl(Hyp(ctx, ph)!.Value, pr.Apply("elmapi", S(("A", pf), ("B", "2o"), ("C", dd))));
                    Proof isProp2 = _d.Syl(_d.Jca(fm, bIn), pr.Apply("ffvelcdm", S(("F", pf), ("A", dd), ("B", "2o"), ("C", b))));
                    EnsurePf();
                    return _d.Syl(_d.Jca(isProp2, aIn), pr.Apply("lean-pf", S(("A", dom), ("B", a))));
                }
            }
        }
        if (dn.Rule.Label == "cif" && pr.Render(dn.Children[1]) == "1o" && pr.Render(dn.Children[2]) == "(/)")
        {
            string chi = pr.Render(dn.Children[0]);
            Proof c2 = _d.Syl(aIn, Bi1(pr.Apply("elif0", S(("A", a), ("ph", chi), ("B", "1o")))));
            Proof chiP = pr.Apply("simpld", S(("ph", ctx), ("ps", chi), ("ch", $"{a} e. 1o")), c2);
            EnsureTowerLemmas();
            return _d.Syl(chiP, Bi2(ApplyId("lean-prop", S(("ph", chi)))));
        }
        throw new Refused($"a proof field whose proposition the translator can't show is one: {dom}");
    }
}
