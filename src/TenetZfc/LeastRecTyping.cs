using TenetZfc.Metamath;
using Proof = (System.Collections.Generic.List<string> Proof, TenetZfc.Metamath.Expr Proves);

namespace TenetZfc;

/// <summary>
/// #48 step 5: the type of a recursor on a least fixed point (Acc.rec). With L the least set at the parameters and
///
///   Q = { t | ( I.rec params motive minor ( 1st ` t ) … (/) ) e. ( ( motive ` ( 1st ` t ) ) … ` (/) ) }
///
/// (the recursor at t's indices and the proof (/), in the motive there), lean-recty-I states L C_ Q. By the least
/// fixed point itself rather than frinsg: ( L i^i Q ) is closed under the step, so L C_ ( L i^i Q ). What the step adds
/// over ( L i^i Q ) is in L (monotone, L closed) and in Q: its premise over ( L i^i Q ) holds over L too (the
/// constructor's computation rule, step 4, applies), and at each of its binders the index is in Q, which types the
/// induction hypotheses; the minor premise's type does the rest.
/// </summary>
public sealed partial class Model
{
    private string LeastRecTyLemma(ConstInfo ind)
    {
        string label = $"lean-recty-{LabelOf(ind.Name)}";
        if (Has(label))
        {
            return label;
        }
        ConstInfo rec = env.Find(t.Str(ind.Name, "rec")) ?? throw new Refused($"{ind.Name}.rec is not in the export");
        if (rec.NumMotives != 1 || rec.NumMinors != 1 || ind.Ctors.Length != 1)
        {
            throw new Refused($"{ind.Name}: typing a least recursor with several motives or constructors isn't supported yet");
        }
        ConstInfo ctor = env.Find(ind.Ctors[0])!;
        string itok = Token(ind.Name)!, rtok = Token(rec.Name)!, ctok = Token(ctor.Name)!;
        string steptok = itok + ".-step", ltok = itok + ".-least";
        int np = ind.NumParams, nrec = np + 2, ni = ind.NumIndices, nf = ctor.NumFields;
        List<string> recArgs = ClassVarsFor(nrec, "more arguments than class variables");
        var ps = recArgs.Take(np).ToList();
        string motive = recArgs[np], minor = recArgs[np + 1];
        List<string> rdoms = Domains(rtok, recArgs, nrec);
        string ph = Conj(new[] { UHyp }.Concat(recArgs.Select((a, i) => $"{a} e. {rdoms[i]}")));
        EnsureTowerLemmas();
        EnsurePf();
        string iotaLabel = IotaLemma(ctor.Name);

        string packed = Tuple(new[] { "U" }.Concat(ps).ToList());
        string least = $"( {ltok} ` {packed} )";
        string RecAt(IEnumerable<string> idx, string major) => recArgs.Concat(idx).Append(major).Aggregate($"( {rtok} ` U )", (acc, a) => $"( {acc} ` {a} )");
        string MotiveAt(IEnumerable<string> idx, string major) => idx.Append(major).Aggregate(motive, (acc, a) => $"( {acc} ` {a} )");
        var taken = new HashSet<string>($"{ph} {least} {RecAt(ps, "(/)")}".Split(' '));
        string Pick() { string v = Enumerable.Reverse(QuantLetters).FirstOrDefault(x => !taken.Contains(x)) ?? FirstVar(x => !taken.Contains(x)); taken.Add(v); return v; }
        string tv = Pick();
        List<string> IdxOf(string tup) => Enumerable.Range(0, ni).Select(i => Field(tup, i)).ToList();
        string P(string at) => $"{RecAt(IdxOf(at), "(/)")} e. {MotiveAt(IdxOf(at), "(/)")}";
        string q = $"{{ {tv} | {P(tv)} }}";
        string lq = $"( {least} i^i {q} )";

        Proof leastSet = LeastIsSet(ph, ltok, packed);
        _known[(ph, least)] = leastSet;
        Proof lqSet = _d.Syl(leastSet, pr.Apply("inex1g", S(("A", least), ("B", q), ("V", "_V"))));
        _known[(ph, lq)] = lqSet;
        string avoid = $"{q} {tv} {ph}";   // the hypotheses' domains bind letters too (MemberOfParts wants the step's out of them)

        // What the step adds over ( L i^i Q ) is in L.
        (Proof eqW, string partsW) = StepAt(ph, steptok, packed, lq, avoid, renameFromAvoid: true);
        (_, string partsL) = StepAt(ph, steptok, packed, least, $"{avoid} {partsW}", renameFromAvoid: true);
        Proof partsLSubL = PartsOfLeastIn(ph, steptok, ltok, packed, least, partsL, leastSet);
        Proof lqSubL = _d.Lift(ph, pr.Apply("inss1", S(("A", least), ("B", q))));
        Proof inL = pr.Apply("sstrd", S(("ph", ph), ("A", partsW), ("B", partsL), ("C", least)), MonoParts(ph, partsW, partsL, lq, least, lqSubL), partsLSubL);

        // ... and in Q.
        string e = FreshFor(ph, partsW, avoid);
        Proof each = MemberOfParts(ph, partsW, q, e, (cx, tuple) =>
        {
            Proof holds = StepInQ(cx.Ph, tuple);
            return pr.Apply("elabd", S(("ph", cx.Ph), ("x", tv), ("A", tuple), ("V", "_V"), ("ps", P(tv)), ("ch", P(tuple))), Exists(cx.Ph, tuple), holds,
                _d.Congruence("wff", P("Z"), "Z", pr.Apply("id", S(("ph", $"{tv} = {tuple}")))));
        });
        Proof inQ = pr.Apply("ssrdv", S(("ph", ph), ("x", e), ("A", partsW), ("B", q)), each);
        Proof inLQ = pr.Apply("ssind", S(("ph", ph), ("A", partsW), ("B", least), ("C", q)), inL, inQ);
        Proof un = pr.Apply("unssd", S(("ph", ph), ("A", lq), ("B", partsW), ("C", lq)), pr.Apply("ssidd", S(("ph", ph), ("A", lq))), inLQ);
        Proof closed = pr.Apply("eqsstrd", S(("ph", ph), ("A", Lhs(eqW)), ("B", Rhs(eqW)), ("C", lq)), eqW, un);
        Proof lSub = LeastIn(ph, ltok, packed, lq, closed);
        Proof result = pr.Apply("sstrd", S(("ph", ph), ("A", least), ("B", lq), ("C", q)), lSub, _d.Lift(ph, pr.Apply("inss2", S(("A", least), ("B", q)))));
        EmitLemma(label, $"The recursor of {ind.Name} is in its motive at every member of its least set (#48 step 5).", result);
        return label;

        // ( ctx -> P' ), P ( tuple ) with its projections evaluated: the recursor at the tuple's indices and (/) is in the
        // motive there. ctx has the constructor's fields (the step's binders) over ( L i^i Q ).
        Proof StepInQ(string ctx, string tuple)
        {
            // The fields: the context's last nf binders, in order.
            var binders = Conjuncts(ctx).Take(nf).Reverse().Select(c =>
            {
                SyntaxTree w = pr.Parse("wff", c.Split(' '))!;
                return (Var: pr.Render(w.Children[0]), Dom: pr.Render(w.Children[1]), Hyp: c);
            }).ToList();
            var sc = NewScope();
            Expr cty = ctor.Type;
            var isProof = new List<bool>();
            for (int i = 0; i < np + nf; i++)
            {
                var b = (Binder)cty;
                Expr fv = t.FVar(_fresh++);
                sc.Types[((FVar)fv).Id] = b.Domain;
                if (i >= np)
                {
                    isProof.Add(_typing.IsProposition(b.Domain, sc.Types) == true);
                }
                cty = _ops.Instantiate(b.Body, [fv]);
            }
            var vals = binders.Select((bnd, k) => isProof[k] ? "(/)" : bnd.Var).ToList();

            // The premises over ( L i^i Q ) hold, (/) e. P (lean-pf).
            var premsLQ = new List<(Proof Holds, string Prem)>();
            for (int k = 0; k < nf; k++)
            {
                if (isProof[k])
                {
                    string prem = binders[k].Dom;
                    Proof h = _d.Syl(_d.Jca(PropIn2o(new PCtx { Ph = ctx }, prem), Hyp(ctx, binders[k].Hyp)!.Value), ApplyId("lean-pf", S(("A", prem), ("B", binders[k].Var))));
                    premsLQ.Add((h, prem));
                }
            }

            // The computation rule at these fields.
            var sub = new Dictionary<string, string> { ["U"] = "U" };
            foreach (string a in recArgs)
            {
                sub[a] = a;
            }
            for (int k = 0; k < nf; k++)
            {
                sub[ClassVarAt(nrec + k)] = vals[k];
            }
            Statement ist = pr.Database[iotaLabel];
            foreach (Statement fh in ist.Hyps.Where(h => h.Kind == 'f'))
            {
                sub.TryAdd(fh.Var!, fh.Var!);
            }
            Proof iotaI = ApplyApart(iotaLabel, sub, ctx);
            (string ante, string iotaEq) = _d.Split(iotaI.Proves);
            var hyps = Conjuncts(ante).Reverse().ToList();
            Proof Discharge(string h)
            {
                if (Hyp(ctx, h) is Proof p)
                {
                    return p;
                }
                if (h.StartsWith("(/) e. ", StringComparison.Ordinal))
                {
                    // A premise over L (through ⟦I …⟧): carried from ( L i^i Q ), a subset.
                    foreach (var (hl, prem) in premsLQ)
                    {
                        try
                        {
                            Proof imp = OverSets(ctx, prem, h[7..], lq, least, _d.Syl(Restrict(ctx, ph), lqSubL));
                            return pr.Apply("mpd", S(("ph", ctx), ("ps", $"(/) e. {prem}"), ("ch", h)), hl, imp);
                        }
                        catch (Refused ex)
                        {
                            Debug($"LeastRecTy: {ex.Message}");
                        }
                    }
                }
                SyntaxTree w = pr.Parse("wff", h.Split(' '))!;
                if (w.Rule.Label == "wcel")
                {
                    string x = pr.Render(w.Children[0]), dom = pr.Render(w.Children[1]);
                    var have = binders.FirstOrDefault(bd => bd.Var == x);
                    if (have.Hyp is not null)
                    {
                        Proof p0 = Hyp(ctx, have.Hyp)!.Value;
                        return pr.Apply("eleqtrd", S(("ph", ctx), ("A", x), ("B", have.Dom), ("C", dom)), p0, TextEq(ctx, have.Dom, dom));
                    }
                }
                throw new Refused($"LeastRecTy: can't discharge {h}");
            }
            Proof allH = hyps.Skip(1).Aggregate(Discharge(hyps[0]), (acc, h) => _d.Jca(acc, Discharge(h)));
            Proof iota = _d.Syl(allH, iotaI);   // ( ctx -> rec … ctorApp = rhs )
            string rhs = _d.Sides(iotaEq).R, lhs = _d.Sides(iotaEq).L;

            // The constructor applied is (/), so the recursor at (/) is rhs.
            var ctorArgs = ps.Concat(vals).ToList();
            string ctorApp = ctorArgs.Aggregate($"( {ctok} ` U )", (acc, a) => $"( {acc} ` {a} )");
            (Proof eqV, _, _) = Unfold(ctx, ctok, ctorArgs, (i, dom) => Discharge($"{ctorArgs[i]} e. {dom}"));
            List<string> idx = TupleFields(tuple, ni);
            string recAt0 = RecAt(idx, "(/)");
            Proof toCtor = _d.Congruence("class", RecAt(idx, "Z"), "Z", _d.Symm(eqV));   // rec … (/) = rec … ctorApp
            if (Rhs(toCtor) != lhs)
            {
                toCtor = _d.Trans(toCtor, AlphaIn(ctx, Rhs(toCtor), lhs));
            }
            Proof recEq = _d.Trans(toCtor, iota);   // ( ctx -> rec … (/) = rhs )

            // rhs is the minor premise at the fields and the induction hypotheses: in the motive at ctorApp.
            Proof m = Hyp(ctx, $"{minor} e. {rdoms[np + 1]}")!.Value;
            string f0 = minor, ty = rdoms[np + 1];
            SyntaxTree rn = pr.Parse("class", rhs.Split(' '))!;
            var applied = new List<string>();
            while (rn.Rule.Label == "cfv" && pr.Render(rn.Children[1]) != minor)
            {
                applied.Insert(0, pr.Render(rn.Children[0]));
                rn = rn.Children[1];
            }
            if (rn.Rule.Label != "cfv")
            {
                throw new Refused($"LeastRecTy: the rule's right side isn't the minor premise applied: {rhs}");
            }
            applied.Insert(0, pr.Render(rn.Children[0]));
            foreach (string a in applied)
            {
                string dom = DomainOf(ty);
                Proof aIn = a == "(/)" || binders.Any(bd => bd.Var == a) ? Discharge($"{a} e. {dom}") : MapIn(ctx, a, dom, premsLQ);
                (m, ty) = ApplyText(ctx, m, f0, ty, a, aIn);
                f0 = $"( {f0} ` {a} )";
            }
            if (f0 != rhs)
            {
                throw new Refused($"LeastRecTy: the minor premise applied came out as {f0}, not {rhs}");
            }
            // The type: the motive at the indices and the constructor applied, which is (/).
            string want = MotiveAt(idx, "(/)");
            Proof tyEq = CtorsToEmpty(ctx, ty, ctor, np + nf, ctorArgs, Discharge);
            if (Rhs(tyEq) != want)
            {
                tyEq = _d.Trans(tyEq, TextEq(ctx, Rhs(tyEq), want));
            }
            Proof rhsIn = pr.Apply("eleqtrd", S(("ph", ctx), ("A", rhs), ("B", ty), ("C", want)), m, tyEq);
            Proof recIn = pr.Apply("eqeltrd", S(("ph", ctx), ("A", recAt0), ("B", rhs), ("C", want)), recEq, rhsIn);
            // Back to P ( tuple ): its projections of the tuple, evaluated.
            Proof eqR = PairProjections(ctx, RecAt(IdxOf(tuple), "(/)")), eqM = PairProjections(ctx, MotiveAt(IdxOf(tuple), "(/)"));
            Proof bi = pr.Apply("eleq12d", S(("ph", ctx), ("A", Lhs(eqR)), ("B", Rhs(eqR)), ("C", Lhs(eqM)), ("D", Rhs(eqM))), eqR, eqM);
            Proof recIn2 = recIn;
            if (Rhs(eqR) != recAt0 || Rhs(eqM) != want)
            {
                Proof b2 = pr.Apply("eleq12d", S(("ph", ctx), ("A", recAt0), ("B", Rhs(eqR)), ("C", want), ("D", Rhs(eqM))), TextEq(ctx, recAt0, Rhs(eqR)), TextEq(ctx, want, Rhs(eqM)));
                recIn2 = pr.Apply("mpbid", S(("ph", ctx), ("ps", $"{recAt0} e. {want}"), ("ch", $"{Rhs(eqR)} e. {Rhs(eqM)}")), recIn, b2);
            }
            return pr.Apply("mpbird", S(("ph", ctx), ("ps", P(tuple)), ("ch", $"{Rhs(eqR)} e. {Rhs(eqM)}")), recIn2, bi);
        }

        // ( ctx -> map e. ty ): the induction hypotheses, ( zs |-> rec … e⃗ (/) ), each value in Q by the premise.
        Proof MapIn(string ctx, string map, string ty, List<(Proof Holds, string Prem)> premsLQ)
        {
            return MapMemText(ctx, map, ty, new List<(string, string)>(), (c2, body, tyBody, zs) =>
            {
                // body = rec … e⃗ (/): e⃗ in ( L i^i Q ) by a premise at zs, so in Q.
                if (ConstApp(body) is not (Name head, List<string> args) || Token(head) != rtok || args.Count != nrec + ni + 1)
                {
                    throw new Refused($"LeastRecTy: an induction hypothesis isn't the recursor applied: {body}");
                }
                var eidx = args.Skip(nrec).Take(ni).ToList();
                string et = Tuple(eidx);
                Proof? inLQ = null;
                foreach (var (hl, _) in premsLQ)
                {
                    try
                    {
                        inLQ = PremiseAt(c2, _d.Syl(Restrict(c2, ctx), hl), zs, et, lq);
                        break;
                    }
                    catch (Refused ex)
                    {
                        Debug($"LeastRecTy: {ex.Message}");
                    }
                }
                if (inLQ is not Proof pin)
                {
                    throw new Refused($"LeastRecTy: no premise puts {et} in {lq}");
                }
                Proof inQ2 = pr.Apply("elin2d", S(("ph", c2), ("X", et), ("A", least), ("B", q)), pin);
                Proof bi = _d.Syl(Exists(c2, et), pr.Apply("elabg", S(("x", tv), ("ph", P(tv)), ("ps", P(et)), ("A", et), ("V", "_V")),
                    _d.Congruence("wff", P("Z"), "Z", pr.Apply("id", S(("ph", $"{tv} = {et}"))))));
                Proof pet = pr.Apply("mpbid", S(("ph", c2), ("ps", $"{et} e. {q}"), ("ch", P(et))), inQ2, bi);
                Proof eqR = PairProjections(c2, RecAt(IdxOf(et), "(/)")), eqM = PairProjections(c2, MotiveAt(IdxOf(et), "(/)"));
                Proof bi2 = pr.Apply("eleq12d", S(("ph", c2), ("A", Lhs(eqR)), ("B", Rhs(eqR)), ("C", Lhs(eqM)), ("D", Rhs(eqM))), eqR, eqM);
                Proof here = pr.Apply("mpbid", S(("ph", c2), ("ps", P(et)), ("ch", $"{Rhs(eqR)} e. {Rhs(eqM)}")), pet, bi2);
                // To the body and its type as written (the major premise and its type's proof applications are (/)).
                Proof eb = TextEq(c2, Rhs(eqR), body), et2 = TextEq(c2, Rhs(eqM), ZeroApps(c2, tyBody).To);
                Proof h2 = pr.Apply("mpbid", S(("ph", c2), ("ps", $"{Rhs(eqR)} e. {Rhs(eqM)}"), ("ch", $"{body} e. {ZeroApps(c2, tyBody).To}")), here,
                    pr.Apply("eleq12d", S(("ph", c2), ("A", Rhs(eqR)), ("B", body), ("C", Rhs(eqM)), ("D", ZeroApps(c2, tyBody).To)), eb, et2));
                return pr.Apply("eleqtrrd", S(("ph", c2), ("A", body), ("B", ZeroApps(c2, tyBody).To), ("C", tyBody)), h2, ZeroApps(c2, tyBody).Eq);
            });
        }
    }

    /// <summary>( ctx -> a = b ) for two texts equal by the simplifier, (/) applied, and bound names.</summary>
    private Proof TextEq(string ctx, string a, string b)
    {
        if (a == b)
        {
            return _d.Refl(ctx, a);
        }
        (Proof za0, string a0) = ZeroApps(ctx, a);
        (Proof zb0, string b0) = ZeroApps(ctx, b);
        // The packed argument's projections too (Simp leaves those under binders).
        Proof za = _d.Trans(za0, PairProjections(ctx, a0)), zb = _d.Trans(zb0, PairProjections(ctx, b0));
        string a1 = Rhs(za), b1 = Rhs(zb);
        if (a1 == b1)
        {
            return _d.Trans(za, _d.Symm(zb));
        }
        Proof sa = Simp(ctx, a1) is Proof s1 ? _d.Trans(za, s1) : za;
        Proof sb = Simp(ctx, b1) is Proof s2 ? _d.Trans(zb, s2) : zb;
        return _d.Trans(_d.Trans(sa, AlphaIn(ctx, Rhs(sa), Rhs(sb))), _d.Symm(sb));
    }

    /// <summary>( ctx -> x = x' ), every ( (/) ` A ) in x replaced by (/) (0fv), innermost first.</summary>
    private (Proof Eq, string To) ZeroApps(string ctx, string x)
    {
        Proof acc = _d.Refl(ctx, x);
        for (int guard = 0; guard < 64; guard++)
        {
            string cur = Rhs(acc);
            string? found = null;
            void Walk(SyntaxTree n)
            {
                foreach (SyntaxTree c in n.Children)
                {
                    if (found is null)
                    {
                        Walk(c);
                    }
                }
                if (found is null && n.Rule.Label == "cfv" && pr.Render(n.Children[1]) == "(/)")
                {
                    found = pr.Render(n);
                }
            }
            Walk(pr.Parse("class", cur.Split(' '))!);
            if (found is not string term)
            {
                break;
            }
            string arg = Part(term, "A");
            string holed = (" " + cur + " ").Replace(" " + term + " ", " Z ").Trim();
            acc = _d.Trans(acc, _d.Congruence("class", holed, "Z", _d.Lift(ctx, pr.Apply("0fv", S(("A", arg))))));
        }
        return (acc, Rhs(acc));
    }

    /// <summary>( ctx -> ty = ty' ), each application of the constructor (all its arguments) in ty replaced by its value.</summary>
    private Proof CtorsToEmpty(string ctx, string ty, ConstInfo ctor, int arity, List<string> ctorArgs, Func<string, Proof> argIn)
    {
        Proof acc = _d.Refl(ctx, ty);
        string ctok = Token(ctor.Name)!;
        for (int guard = 0; guard < 16; guard++)
        {
            string cur = Rhs(acc);
            string? found = null;
            void Walk(SyntaxTree n)
            {
                if (found is not null)
                {
                    return;
                }
                if (n.Rule.Label == "cfv" && ConstApp(pr.Render(n)) is (Name h, List<string> a) && ReferenceEquals(h, ctor.Name) && a.Count == arity)
                {
                    found = pr.Render(n);
                    return;
                }
                foreach (SyntaxTree c in n.Children)
                {
                    Walk(c);
                }
            }
            Walk(pr.Parse("class", cur.Split(' '))!);
            if (found is not string term)
            {
                break;
            }
            var args = ConstApp(term)!.Value.Item2;
            (Proof eqV, _, _) = Unfold(ctx, ctok, args, (i, dom) => argIn($"{args[i]} e. {dom}"));
            string holed = (" " + cur + " ").Replace(" " + term + " ", " Z ").Trim();
            acc = _d.Trans(acc, _d.Congruence("class", holed, "Z", eqV));
        }
        return acc;
    }

    /// <summary>The domain of a function type X_ x e. D B or ( B ^m D ).</summary>
    private string DomainOf(string ty)
    {
        SyntaxTree n = pr.Parse("class", ty.Split(' '))!;
        return n.Rule.Label switch
        {
            "cixp" => pr.Render(n.Children[1]),
            "co" when pr.Render(n.Children[2]) == "^m" => pr.Render(n.Children[1]),
            _ => throw new Refused($"not a function type: {ty}"),
        };
    }

    /// <summary>
    /// ( ctx -> map e. ty ) for nested maps ( z1 e. D1 |-> … B ) and a type X_ z1 e. D1 … (or ^m), by text: mptelixpg
    /// (or fmpt, elmapd) level by level, the leaf given ( ctx' -> B e. T ) under the maps' variables zs.
    /// </summary>
    private Proof MapMemText(string ctx, string map, string ty, List<(string Var, string Dom)> zs, Func<string, string, string, List<(string Var, string Dom)>, Proof> leaf)
    {
        SyntaxTree l = pr.Parse("class", map.Split(' '))!;
        SyntaxTree n = pr.Parse("class", ty.Split(' '))!;
        bool dependent = n.Rule.Label == "cixp";
        if (l.Rule.Label != "cmpt" || !(dependent || n.Rule.Label == "co" && pr.Render(n.Children[2]) == "^m"))
        {
            return leaf(ctx, map, ty, zs);
        }
        string x = pr.Render(l.Children[0]), dom = pr.Render(l.Children[1]), body = pr.Render(l.Children[2]);
        if (ctx.Split(' ').Contains(x) || (dependent && BoundIn(pr.Render(n.Children[2])).Contains(x)))
        {
            string y = FreshFor(ctx, map, ty);
            string map2 = $"( {y} e. {dom} |-> {SubstFree(body, x, y)} )";
            Proof in2 = MapMemText(ctx, map2, ty, zs, leaf);
            return pr.Apply("eqeltrd", S(("ph", ctx), ("A", map), ("B", map2), ("C", ty)), AlphaIn(ctx, map, map2), in2);
        }
        string tdom = pr.Render(n.Children[1]);
        if (tdom != dom)
        {
            string ty2 = dependent ? $"X_ {pr.Render(n.Children[0])} e. {dom} {pr.Render(n.Children[2])}" : $"( {pr.Render(n.Children[0])} ^m {dom} )";
            Proof eqT = _d.Congruence("class", dependent ? $"X_ {pr.Render(n.Children[0])} e. Z {pr.Render(n.Children[2])}" : $"( {pr.Render(n.Children[0])} ^m Z )", "Z", TextEq(ctx, tdom, dom));
            Proof inner2 = MapMemText(ctx, map, ty2, zs, leaf);
            return pr.Apply("eleqtrrd", S(("ph", ctx), ("A", map), ("B", ty2), ("C", ty)), inner2, eqT);
        }
        string tyBody = dependent ? SubstFree(pr.Render(n.Children[2]), pr.Render(n.Children[0]), x) : pr.Render(n.Children[0]);
        string c2 = $"( {ctx} /\\ {x} e. {dom} )";
        Proof q = MapMemText(c2, body, tyBody, zs.Append((x, dom)).ToList(), leaf);
        Proof ral = pr.Apply("ralrimiva", S(("ph", ctx), ("ps", $"{body} e. {tyBody}"), ("x", x), ("A", dom)), q);
        if (dependent)
        {
            Proof bi = _d.Syl(Exists(ctx, dom), pr.Apply("mptelixpg", S(("x", x), ("I", dom), ("J", body), ("K", tyBody), ("V", "_V"))));
            string tyX = $"X_ {x} e. {dom} {tyBody}";
            Proof inX = pr.Apply("mpbird", S(("ph", ctx), ("ps", $"{map} e. {tyX}"), ("ch", $"A. {x} e. {dom} {body} e. {tyBody}")), ral, bi);
            return tyX == ty ? inX : pr.Apply("eleqtrd", S(("ph", ctx), ("A", map), ("B", tyX), ("C", ty)), inX, AlphaIn(ctx, tyX, ty));
        }
        Proof fmap = pr.Apply("fmpt", S(("x", x), ("A", dom), ("C", body), ("B", tyBody), ("F", map)), pr.Apply("eqid", S(("A", map))));
        Proof fn = pr.Apply("sylib", S(("ph", ctx), ("ps", $"A. {x} e. {dom} {body} e. {tyBody}"), ("ch", $"{map} : {dom} --> {tyBody}")), ral, fmap);
        Proof bi2 = pr.Apply("elmapd", S(("ph", ctx), ("A", tyBody), ("B", dom), ("C", map), ("V", "_V"), ("W", "_V")), Exists(ctx, tyBody), Exists(ctx, dom));
        return pr.Apply("mpbird", S(("ph", ctx), ("ps", $"{map} e. {ty}"), ("ch", $"{map} : {dom} --> {tyBody}")), fn, bi2);
    }

    /// <summary>
    /// ( c.Ph -> I.rec e. ⟦its type⟧ ) for a recursor on a least fixed point (#48 step 6): under its binders (params,
    /// motive, minor, indices, major), the major premise puts the index tuple in L (it is a member of ⟦I params e⃗⟧, an
    /// if ( … e. L , 1o , (/) )), lean-recty-I puts the tuple in Q, and the major premise is (/) (lean-pf0).
    /// </summary>
    private Proof LeastRecTyping(PCtx c, Name n, ConstInfo ci, ConstInfo ind, string text, string ty)
    {
        string rl = LeastRecTyLemma(ind);
        string rtok = Token(n)!, itok = Token(ind.Name)!;
        int np = ind.NumParams, nb = np + ci.NumMotives + ci.NumMinors, ni = ind.NumIndices;
        Proof unfold = DeltaEq(c.Ph, rtok);
        Proof inMap = MapMem(c, Rhs(unfold), ci.Type, ty, nb + ni + 1, (d, body, bodyLean, target) =>
        {
            var vs = d.Binders.TakeLast(nb + ni + 1).ToList();
            var others = vs.Take(nb).ToList();
            var idx = vs.Skip(nb).Take(ni).ToList();
            string maj = vs[^1];
            (Proof eqB, _, _) = Unfold(d.Ph, rtok, vs, (i, dom) => MemIn(d, vs[i], dom));
            string folded = Lhs(eqB);
            var sub = new Dictionary<string, string> { ["U"] = "U" };
            for (int i = 0; i < nb; i++)
            {
                sub[ClassVars[i]] = others[i];
            }
            Statement st = pr.Database[rl];
            foreach (Statement fh in st.Hyps.Where(h => h.Kind == 'f'))
            {
                sub.TryAdd(fh.Var!, fh.Var!);
            }
            Proof li = ApplyApart(rl, sub, d.Ph);
            (string ante, string ss) = _d.Split(li.Proves);
            var hs = Conjuncts(ante).Reverse().ToList();
            Proof allH = hs.Skip(1).Aggregate(HypIn(d, hs[0]), (acc, h) => _d.Jca(acc, HypIn(d, h)));
            Proof lSubQ = _d.Syl(allH, li);
            SyntaxTree sn = pr.Parse("wff", ss.Split(' '))!;
            var sv = sn.Rule.Hyps.Where(h => h.Kind == 'f').Select(h => h.Var!).ToList();
            string least = pr.Render(sn.Children[sv.IndexOf("A")]), q = pr.Render(sn.Children[sv.IndexOf("B")]);

            // The major premise: a member of ⟦I params e⃗⟧, so the tuple is in L, and the premise is (/).
            var ps = others.Take(np).ToList();
            (Proof eqI, _, _) = Unfold(d.Ph, itok, ps.Concat(idx).ToList(), (i, dom) => MemIn(d, ps.Concat(idx).ElementAt(i), dom));
            string iapp = Lhs(eqI), iff = Rhs(eqI);
            Proof majIn = MemIn(d, maj, iapp);
            Proof majIn2 = pr.Apply("eleqtrd", S(("ph", d.Ph), ("A", maj), ("B", iapp), ("C", iff)), majIn, eqI);
            EnsurePf();
            EnsurePf0();
            Proof in2o = UnivMem(d, iff, "2o");
            Proof zeroIn = _d.Syl(_d.Jca(in2o, majIn2), ApplyId("lean-pf", S(("A", iff), ("B", maj))));
            string cond = pr.Render(pr.Parse("class", iff.Split(' '))!.Children[0]);
            Proof condH = pr.Apply("mpbid", S(("ph", d.Ph), ("ps", $"(/) e. {iff}"), ("ch", cond)), zeroIn, _d.Lift(d.Ph, ApplyId("lean-prop", S(("ph", cond)))));
            Proof majIs0 = _d.Syl(_d.Jca(in2o, majIn2), pr.Apply("lean-pf0", S(("A", iff), ("B", maj))));
            string tup = Tuple(idx);
            SyntaxTree cn = pr.Parse("wff", cond.Split(' '))!;
            string condSet = pr.Render(cn.Children[1]);
            Proof tInL = condSet == least ? condH : pr.Apply("eleqtrd", S(("ph", d.Ph), ("A", tup), ("B", condSet), ("C", least)), condH, TextEq(d.Ph, condSet, least));
            Proof tInQ = pr.Apply("sseldd", S(("ph", d.Ph), ("A", least), ("B", q), ("C", tup)), lSubQ, tInL);

            // Q's condition at the tuple, its projections evaluated.
            SyntaxTree qn = pr.Parse("class", q.Split(' '))!;
            string qv = pr.Render(qn.Children[1]), qb = pr.Render(qn.Children[0]);
            string pt = Subst(qb, qv, tup);
            Proof bi = _d.Syl(Exists(d.Ph, tup), pr.Apply("elabg", S(("x", qv), ("ph", qb), ("ps", pt), ("A", tup), ("V", "_V")),
                _d.Congruence("wff", Subst(qb, qv, "Z"), "Z", pr.Apply("id", S(("ph", $"{qv} = {tup}"))))));
            Proof holds = pr.Apply("mpbid", S(("ph", d.Ph), ("ps", $"{tup} e. {q}"), ("ch", pt)), tInQ, bi);
            SyntaxTree pn = pr.Parse("wff", pt.Split(' '))!;
            string recT = pr.Render(pn.Children[0]), motT = pr.Render(pn.Children[1]);
            Proof eqR = PairProjections(d.Ph, recT), eqM = PairProjections(d.Ph, motT);
            // The major premise is (/): the folded recursor and the target, at (/).
            // The major premise is (/) (a proof may already be written (/) in the target, which then doesn't mention it).
            Proof AtZero(string text) => text.Split(' ').Contains(maj)
                ? _d.Congruence("class", SubstLast(text, maj, "Z"), "Z", majIs0) : _d.Refl(d.Ph, text);
            Proof eqF = AtZero(folded);   // folded = rec … (/)
            Proof eqT = AtZero(target);
            Proof e1 = _d.Trans(_d.Trans(eqF, TextEq(d.Ph, Rhs(eqF), Rhs(eqR))), _d.Symm(eqR));
            Proof e2 = _d.Trans(_d.Trans(eqT, TextEq(d.Ph, Rhs(eqT), Rhs(eqM))), _d.Symm(eqM));
            Proof bi2 = pr.Apply("eleq12d", S(("ph", d.Ph), ("A", folded), ("B", Lhs(eqR)), ("C", target), ("D", Lhs(eqM))), e1, e2);
            Proof foldedIn = pr.Apply("mpbird", S(("ph", d.Ph), ("ps", $"{folded} e. {target}"), ("ch", pt)), holds, bi2);
            return pr.Apply("eqeltrrd", S(("ph", d.Ph), ("A", folded), ("B", body), ("C", target)), eqB, foldedIn);
        });
        return pr.Apply("eqeltrd", S(("ph", c.Ph), ("A", text), ("B", Rhs(unfold)), ("C", ty)), unfold, inMap);
    }

    /// <summary>The text with its last occurrence of the token tok replaced (the major premise, applied last).</summary>
    private static string SubstLast(string s, string tok, string with)
    {
        var toks = s.Split(' ');
        int i = Array.LastIndexOf(toks, tok);
        if (i >= 0)
        {
            toks[i] = with;
        }
        return string.Join(' ', toks);
    }

    /// <summary>
    /// lean-ind-I for a least fixed point (Acc.rec at a motive into Prop, which is (/)): (/) e. ⟦its type⟧. Under its
    /// binders, lean-recty-I with the minor premise replaced by its witness (the map that is (/) everywhere, as
    /// PropRecLemma does) puts the recursor's value at the index tuple in the motive there, a proposition, which so
    /// holds (lean-pf); the major premise is (/).
    /// </summary>
    private (string Label, string Ty) LeastPropRecLemma(Const k, ConstInfo rec, ConstInfo ind, Name iname)
    {
        string rl = LeastRecTyLemma(ind);
        string itok = Token(iname)!;
        EnsureTowerLemmas();
        EnsurePf();
        var c = new PCtx { Ph = UHyp };
        Expr ty0 = _ops.InstantiateLevels(rec.Type, rec.LevelParams, k.Levels);
        string tyText = TrIn(c, ty0);
        int np = ind.NumParams, nb = np + 2, ni = ind.NumIndices;
        Proof p = IntroPiProp(c, ty0, (d, body) =>
        {
            var vs = d.Binders.TakeLast(nb + ni + 1).ToList();
            string motive = vs[np], minorVar = vs[np + 1], maj = vs[^1];
            var idx = vs.Skip(nb).Take(ni).ToList();
            var ps = vs.Take(np).ToList();
            Statement st = pr.Database[rl];
            (string lante, _) = _d.Split(st.Expr);
            var lhyps = Conjuncts(lante).Reverse().ToList();
            var sub = new Dictionary<string, string> { ["U"] = "U" };
            for (int i = 0; i < np; i++)
            {
                sub[ClassVars[i]] = vs[i];
            }
            sub[ClassVars[np]] = motive;
            string Inst(string text) => string.Join(' ', text.Split(' ').Select(tok => sub.TryGetValue(tok, out string? v) && pr.Parse("class", [tok]) is { Rule.Kind: 'f' } ? v : tok));
            var proofs = new List<Proof>();
            foreach (string h in lhyps)
            {
                string hv = h.Split(' ')[0];
                int ai = Array.IndexOf(ClassVars, hv);
                if (h == UHyp || ai < 0 || ai < np)
                {
                    proofs.Add(HypIn(d, Inst(h)));
                    continue;
                }
                string dom = Inst(h[(hv.Length + 4)..]);
                if (ai == np)
                {
                    string have = Conjuncts(d.Ph).First(x => x.StartsWith($"{motive} e. ", StringComparison.Ordinal))[(motive.Length + 4)..];
                    proofs.Add(Cumulate(d.Ph, motive, have, dom, HypIn(d, $"{motive} e. {have}")));
                    continue;
                }
                string holdsTy = Conjuncts(d.Ph).First(x => x.StartsWith($"{minorVar} e. ", StringComparison.Ordinal))[(minorVar.Length + 4)..];
                Proof holds = HypIn(d, $"(/) e. {holdsTy}");
                string w = Witness(dom, d.Ph);
                sub[hv] = w;
                proofs.Add(WitnessMem(d, w, dom, holds, holdsTy, motive, []));
            }
            Proof all = proofs.Skip(1).Aggregate(proofs[0], (acc, q) => _d.Jca(acc, q));
            foreach (Statement fh in st.Hyps.Where(h => h.Kind == 'f'))
            {
                sub.TryAdd(fh.Var!, fh.Var!);
            }
            Proof lSubQ = SylApart(all, ApplyApart(rl, sub, d.Ph));
            SyntaxTree sn = pr.Parse("wff", _d.Split(lSubQ.Proves).X.Split(' '))!;
            var sv = sn.Rule.Hyps.Where(h => h.Kind == 'f').Select(h => h.Var!).ToList();
            string least = pr.Render(sn.Children[sv.IndexOf("A")]), q = pr.Render(sn.Children[sv.IndexOf("B")]);

            // The major premise puts the index tuple in L.
            (Proof eqI, _, _) = Unfold(d.Ph, itok, ps.Concat(idx).ToList(), (i, dom) => MemIn(d, ps.Concat(idx).ElementAt(i), dom));
            string iapp = Lhs(eqI), iff = Rhs(eqI);
            Proof majIn = pr.Apply("eleqtrd", S(("ph", d.Ph), ("A", maj), ("B", iapp), ("C", iff)), MemIn(d, maj, iapp), eqI);
            Proof in2o = UnivMem(d, iff, "2o");
            Proof zeroIn = maj == "(/)" ? majIn : _d.Syl(_d.Jca(in2o, majIn), ApplyId("lean-pf", S(("A", iff), ("B", maj))));
            string cond = pr.Render(pr.Parse("class", iff.Split(' '))!.Children[0]);
            Proof condH = pr.Apply("mpbid", S(("ph", d.Ph), ("ps", $"(/) e. {iff}"), ("ch", cond)), zeroIn, _d.Lift(d.Ph, ApplyId("lean-prop", S(("ph", cond)))));
            string tup = Tuple(idx);
            string condSet = pr.Render(pr.Parse("wff", cond.Split(' '))!.Children[1]);
            Proof tInL = condSet == least ? condH : pr.Apply("eleqtrd", S(("ph", d.Ph), ("A", tup), ("B", condSet), ("C", least)), condH, TextEq(d.Ph, condSet, least));
            Proof tInQ = pr.Apply("sseldd", S(("ph", d.Ph), ("A", least), ("B", q), ("C", tup)), lSubQ, tInL);
            SyntaxTree qn = pr.Parse("class", q.Split(' '))!;
            string qv = pr.Render(qn.Children[1]), qb = pr.Render(qn.Children[0]);
            string pt = Subst(qb, qv, tup);
            Proof bi = _d.Syl(Exists(d.Ph, tup), pr.Apply("elabg", S(("x", qv), ("ph", qb), ("ps", pt), ("A", tup), ("V", "_V")),
                _d.Congruence("wff", Subst(qb, qv, "Z"), "Z", pr.Apply("id", S(("ph", $"{qv} = {tup}"))))));
            Proof inMt = pr.Apply("mpbid", S(("ph", d.Ph), ("ps", $"{tup} e. {q}"), ("ch", pt)), tInQ, bi);
            SyntaxTree pn = pr.Parse("wff", pt.Split(' '))!;
            string elem = pr.Render(pn.Children[0]), mt0 = pr.Render(pn.Children[1]);
            Proof eqM = PairProjections(d.Ph, mt0);
            string mt = Rhs(eqM);
            Proof inMt2 = pr.Apply("eleqtrd", S(("ph", d.Ph), ("A", elem), ("B", mt0), ("C", mt)), inMt, eqM);
            // The motive's value there is a proposition: the motive applied to the indices and (/).
            string mhave = Conjuncts(d.Ph).First(x => x.StartsWith($"{motive} e. ", StringComparison.Ordinal))[(motive.Length + 4)..];
            Proof m = HypIn(d, $"{motive} e. {mhave}");
            string f0 = motive, ty = mhave;
            foreach (string a in idx.Append("(/)"))
            {
                string dom = DomainOf(ty);
                Proof aIn = a == "(/)" ? pr.Apply("eleqtrrd", S(("ph", d.Ph), ("A", "(/)"), ("B", iapp), ("C", dom)), pr.Apply("eleqtrrd", S(("ph", d.Ph), ("A", "(/)"), ("B", iff), ("C", iapp)), zeroIn, eqI), TextEq(d.Ph, dom, iapp))
                    : MemIn(d, a, dom);
                (m, ty) = ApplyText(d.Ph, m, f0, ty, a, aIn);
                f0 = $"( {f0} ` {a} )";
            }
            Proof mtIn2o = ty == "2o" ? m : Cumulate(d.Ph, f0, ty, "2o", m);
            if (f0 != mt)
            {
                mtIn2o = pr.Apply("eqeltrrd", S(("ph", d.Ph), ("A", mt), ("B", f0), ("C", "2o")), TextEq(d.Ph, mt, f0), mtIn2o);
            }
            Proof r = _d.Syl(_d.Jca(mtIn2o, inMt2), pr.Apply("lean-pf", S(("A", mt), ("B", elem))));
            // The body as written: the motive at the indices and the major premise.
            string want = TrIn(d, body);
            if (want != mt)
            {
                Proof eqW = maj == "(/)" || !want.Split(' ').Contains(maj) ? TextEq(d.Ph, mt, want)
                    : _d.Trans(TextEq(d.Ph, mt, SubstLast(want, maj, "(/)")), _d.Symm(_d.Congruence("class", SubstLast(want, maj, "Z"), "Z",
                        _d.Syl(_d.Jca(in2o, majIn), pr.Apply("lean-pf0", S(("A", iff), ("B", maj)))))));
                r = pr.Apply("eleqtrd", S(("ph", d.Ph), ("A", "(/)"), ("B", mt), ("C", want)), r, eqW);
            }
            return r;
        });
        string label = $"lean-ind-{LabelOf(iname)}";
        EmitLemma(label, $"Induction on {iname}: its recursor at a motive into Prop (a least fixed point, #48).", p);
        return (label, tyText);
    }

    /// <summary>
    /// A lemma cited with its class variables substituted, through an alpha-variant of it (VariantLemma) when a
    /// substituted text's set variable is one the lemma binds, which the substitution would capture (as InstLemma).
    /// </summary>
    private Proof ApplyApart(string label, Dictionary<string, string> sub, string avoidText)
    {
        (string ante, string concl) = _d.Split(pr.Database[label].Expr);
        var bound = BoundIn(ante);
        bound.UnionWith(BoundIn(concl));
        var given = sub.Where(kv => kv.Key != kv.Value).SelectMany(kv => kv.Value.Split(' ')).Where(v => SetVars.Contains(v)).ToHashSet();
        var clash = given.Where(bound.Contains).ToHashSet();
        if (clash.Count == 0)
        {
            return pr.Apply(label, sub);
        }
        string variant = VariantLemma(label, clash, $"{string.Join(' ', sub.Values)} {avoidText}");
        var sub2 = pr.Database[variant].Hyps.Where(h => h.Kind == 'f').ToDictionary(h => h.Var!, h => h.Var!);
        foreach (var kv in sub.Where(kv => kv.Key != kv.Value && sub2.ContainsKey(kv.Key)))
        {
            sub2[kv.Key] = kv.Value;
        }
        return pr.Apply(variant, sub2);
    }

    /// <summary>( d.Ph -> a e. dom ): a hypothesis, up to bound names, or by the text's own membership (TextMem).</summary>
    private Proof MemIn(PCtx d, string a, string dom)
    {
        if ((TryHyp(d, $"{a} e. {dom}") ?? HypAlpha(d, a, dom)) is Proof p)
        {
            return p;
        }
        // A hypothesis or recorded membership of a, its domain the same up to bound names and projections.
        var known = Conjuncts(d.Ph).Select(c => (Text: c, P: (Proof?)null)).Concat(d.Mems.Values.Select(m => (Text: _d.Split(m.P.Proves).X, P: (Proof?)m.P)));
        foreach (var (text, mp) in known)
        {
            if (!text.StartsWith($"{a} e. ", StringComparison.Ordinal))
            {
                continue;
            }
            string have = text[(a.Length + 4)..];
            try
            {
                Proof hp = mp ?? Hyp(d.Ph, text)!.Value;
                return pr.Apply("eleqtrd", S(("ph", d.Ph), ("A", a), ("B", have), ("C", dom)), hp, TextEq(d.Ph, have, dom));
            }
            catch (Refused)
            {
            }
        }
        try
        {
            return TextMem(d, a, dom);
        }
        catch (Refused e)
        {
            throw new Refused($"no hypothesis {a} e. {dom} ({e.Message}); the context: {d.Ph}");
        }
    }

    /// <summary>
    /// ( d.Ph -> (/) e. target ) from ( d.Ph -> f e. ty ), ty a dependent product X_ y e. A … into propositions and
    /// target the proposition ⟦∀ y …, …⟧ it is the data of: at every point f's value is a member of a proposition, so
    /// it holds (lean-pf), and lean-prop folds each quantifier back.
    /// </summary>
    private Proof PropFromFn(PCtx d, string f, string ty, Proof fIn, string target, string motive)
    {
        SyntaxTree n = pr.Parse("class", ty.Split(' '))!;
        if (n.Rule.Label != "cixp")
        {
            // A value: a member of a proposition, which so holds.
            EnsurePf();
            Proof isProp;
            try
            {
                isProp = UnivMem(d, ty, "2o");
            }
            catch (Refused)
            {
                isProp = ValueIn2o(d, ty);   // a motive at (/), which needn't be in its domain
            }
            Proof holds = _d.Syl(_d.Jca(isProp, fIn), ApplyId("lean-pf", S(("A", ty), ("B", f))));
            return ty == target ? holds : pr.Apply("eleqtrd", S(("ph", d.Ph), ("A", "(/)"), ("B", ty), ("C", target)), holds, TextEq(d.Ph, ty, target));
        }
        SyntaxTree tn = pr.Parse("class", target.Split(' '))!;
        if (tn.Rule.Label != "cif" || tn.Children[0].Rule.Label != "wral")
        {
            throw new Refused($"PropFromFn: {target} isn't a universally quantified proposition (for {ty})");
        }
        SyntaxTree ral = tn.Children[0];
        string tx = pr.Render(ral.Children[1]), tbody = pr.Render(ral.Children[0]);
        string dom = pr.Render(n.Children[1]);
        string y = FreshFor(d.Ph, f, ty, target);
        string body = SubstFree(pr.Render(n.Children[2]), pr.Render(n.Children[0]), y);
        PCtx e = EnterText(d, y, dom);
        Proof fIn2 = Weaken(fIn, $"{y} e. {dom}");
        (Proof fy, string tyY) = ApplyText(e.Ph, fIn2, f, ty, y, Hyp(e.Ph, $"{y} e. {dom}")!.Value);
        string tb = SubstFree(tbody, tx, y);
        if (!tb.StartsWith("(/) e. ", StringComparison.Ordinal))
        {
            throw new Refused($"PropFromFn: {tbody} isn't a proposition held");
        }
        Proof inner = PropFromFn(e, $"( {f} ` {y} )", tyY, fy, tb[7..], motive);
        Proof all = pr.Apply("ralrimiva", S(("ph", d.Ph), ("ps", tb), ("x", y), ("A", dom)), inner);
        string allText = $"A. {y} e. {dom} {tb}";
        EnsureTowerLemmas();
        Proof folded = _d.Syl(all, Bi2(ApplyId("lean-prop", S(("ph", allText)))));
        string have = $"if ( {allText} , 1o , (/) )";
        return have == target ? folded : pr.Apply("eleqtrd", S(("ph", d.Ph), ("A", "(/)"), ("B", have), ("C", target)), folded, TextEq(d.Ph, have, target));
    }

    /// <summary>
    /// ( d.Ph -> ( F ` C ) e. 2o ) for F a function into 2o (its type, from the context, ( 2o ^m D )), at any C: in D,
    /// its value (ffvelcdm); outside it, (/) (fdm, ndmfv), which is in 2o too.
    /// </summary>
    private Proof ValueIn2o(PCtx d, string x)
    {
        SyntaxTree n = pr.Parse("class", x.Split(' '))!;
        if (n.Rule.Label != "cfv")
        {
            throw new Refused($"not a function's value: {x}");
        }
        string c = pr.Render(n.Children[0]), f = pr.Render(n.Children[1]);
        (Proof fIn, string fty) = TypeOfText(d, f);
        SyntaxTree tn = pr.Parse("class", fty.Split(' '))!;
        if (tn.Rule.Label != "co" || pr.Render(tn.Children[2]) != "^m" || pr.Render(tn.Children[0]) != "2o")
        {
            throw new Refused($"{f} isn't a function into 2o: {fty}");
        }
        string dom = pr.Render(tn.Children[1]);
        string ph = d.Ph, isF = $"{f} : {dom} --> 2o", val = $"( {f} ` {c} )";
        Proof fmap = _d.Syl(fIn, pr.Apply("elmapi", S(("A", f), ("B", "2o"), ("C", dom))));
        // In the domain.
        string c1 = $"( {ph} /\\ {c} e. {dom} )";
        Proof in1 = _d.Syl(_d.Jca(Weaken(fmap, $"{c} e. {dom}"), Hyp(c1, $"{c} e. {dom}")!.Value), pr.Apply("ffvelcdm", S(("F", f), ("A", dom), ("B", "2o"), ("C", c))));
        Proof yes = pr.Apply("ex", S(("ph", ph), ("ps", $"{c} e. {dom}"), ("ch", $"{val} e. 2o")), in1);
        // Outside it: (/).
        string c2 = $"( {ph} /\\ -. {c} e. {dom} )";
        Proof dm = _d.Syl(Weaken(fmap, $"-. {c} e. {dom}"), pr.Apply("fdm", S(("F", f), ("A", dom), ("B", "2o"))));
        Proof notDom = pr.Apply("mtbird", S(("ph", c2), ("ps", $"{c} e. dom {f}"), ("ch", $"{c} e. {dom}")), Hyp(c2, $"-. {c} e. {dom}")!.Value,
            pr.Apply("eleq2d", S(("ph", c2), ("A", $"dom {f}"), ("B", dom), ("C", c)), dm));
        Proof is0 = _d.Syl(notDom, pr.Apply("ndmfv", S(("A", c), ("F", f))));
        Proof zero2o = pr.Apply("eleqtrri", S(("A", "(/)"), ("B", "{ (/) , 1o }"), ("C", "2o")), pr.Apply("prid1", S(("A", "(/)"), ("B", "1o")), pr.Apply("0ex", S())), pr.Apply("df2o3", S()));
        Proof in2 = pr.Apply("eqeltrd", S(("ph", c2), ("A", val), ("B", "(/)"), ("C", "2o")), is0, _d.Lift(c2, zero2o));
        Proof no = pr.Apply("ex", S(("ph", ph), ("ps", $"-. {c} e. {dom}"), ("ch", $"{val} e. 2o")), in2);
        return pr.Apply("pm2.61d", S(("ph", ph), ("ps", $"{c} e. {dom}"), ("ch", $"{val} e. 2o")), yes, no);
    }

    /// <summary>( d.Ph -> f e. T ) for a context variable (its hypothesis) or an application of one (ApplyText).</summary>
    private (Proof, string) TypeOfText(PCtx d, string f)
    {
        string? h = Conjuncts(d.Ph).FirstOrDefault(c => c.StartsWith($"{f} e. ", StringComparison.Ordinal));
        if (h is not null)
        {
            return (Hyp(d.Ph, h)!.Value, h[(f.Length + 4)..]);
        }
        SyntaxTree n = pr.Parse("class", f.Split(' '))!;
        if (n.Rule.Label != "cfv")
        {
            throw new Refused($"no type for {f}");
        }
        string a = pr.Render(n.Children[0]), g = pr.Render(n.Children[1]);
        (Proof gIn, string gty) = TypeOfText(d, g);
        return ApplyText(d.Ph, gIn, g, gty, a, MemIn(d, a, DomainOf(gty)));
    }

    /// <summary>
    /// syl from ( ph -> A ) and ( A' -> B ), A' an alpha-variant of A (a lemma cited through VariantLemma, its
    /// hypotheses' binders renamed).
    /// </summary>
    private Proof SylApart(Proof all, Proof lemma)
    {
        string have = _d.Split(all.Proves).X, want = _d.Split(lemma.Proves).H;
        if (have != want)
        {
            Proof bi = pr.Apply("mptru", S(("ph", $"( {have} <-> {want} )")), Alpha("wff", have, want) ?? throw new Refused($"not alpha-equivalent: {have}  vs  {want}"));
            all = pr.Apply("sylib", S(("ph", _d.Split(all.Proves).H), ("ps", have), ("ch", want)), all, bi);
        }
        return _d.Syl(all, lemma);
    }
}
