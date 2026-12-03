using TenetZfc.Metamath;
using MmExpr = TenetZfc.Metamath.Expr;
using Proof = (System.Collections.Generic.List<string> Proof, TenetZfc.Metamath.Expr Proves);

namespace TenetZfc;

/// <summary>
/// #48 step 4: the computation rule of a recursor on a least fixed point (Acc.rec), as for other recursors a theorem
/// lean-iota-c:
///
///   I.rec params motive minor (c's indices) (c params fields) = minor fields' ( zs |-> I.rec params motive minor e⃗ (/) )
///
/// with each proof field (/) on the right. The recursor is ( frecs ( R , L , G ) ` t ), t the constructor's index tuple:
/// 1. t is in L, by the constructor (HoldsLeastCtor), its premise given as a hypothesis;
/// 2. frr2 unfolds the recursion once, with lean-least-fr (step 3) for Fr and exse for Se (L is a set);
/// 3. the case analysis is evaluated at t (ovmpog, the case map, the simplifier);
/// 4. each induction hypothesis ( ( F |` Pred ( R , L , t ) ) ` e⃗ ) is the recursor at e⃗: e⃗ is in L (the premise at
///    zs) and R-below t (R's own union, at the fields and zs), so fvres applies, under the maps over zs (mpteq2dva).
/// </summary>
public sealed partial class Model
{
    private (MmExpr Statement, List<string> Proof, string[] Distinct) LeastIota(ConstInfo ctor, ConstInfo ind, ConstInfo rec)
    {
        string itok = Token(ind.Name)!, ctok = Token(ctor.Name)!, rtok = Token(rec.Name)!;
        string steptok = itok + ".-step", ltok = itok + ".-least", casetok = itok + ".-case";
        int np = ind.NumParams, nrec = np + rec.NumMotives + rec.NumMinors, nf = ctor.NumFields, ni = ind.NumIndices;
        List<string> cv = ClassVarsFor(nrec + nf, "more arguments than class variables");
        List<string> recArgs = cv.Take(nrec).ToList(), ps = recArgs.Take(np).ToList(), fields = cv.Skip(nrec).Take(nf).ToList();
        List<string> ctorArgs = ps.Concat(fields).ToList();
        string v = ctorArgs.Aggregate($"( {ctok} ` U )", (acc, a) => $"( {acc} ` {a} )");
        EnsureTowerLemmas();
        EnsurePf();

        // Hypotheses: the recursor's arguments and the constructor's fields, each in its domain.
        var hyps = new List<string> { UHyp };
        List<string> rdoms = Domains(rtok, recArgs, nrec);
        hyps.AddRange(recArgs.Select((a, i) => $"{a} e. {rdoms[i]}"));
        List<string> cdoms = Domains(ctok, ctorArgs, np + nf);
        hyps.AddRange(fields.Select((a, i) => $"{a} e. {cdoms[np + i]}"));
        string ph = Conj(hyps);
        Proof Pick(string ctx, string h) => Hyp(ctx, h) ?? throw new Refused($"no hypothesis {h}");

        // The constructor's indices, over the fields; which fields are proofs.
        var sc = NewScope();
        Expr cty = ctor.Type;
        var isProof = new List<bool>();
        for (int i = 0; i < np + nf; i++)
        {
            var b = (Binder)cty;
            Expr fv = t.FVar(_fresh++);
            ulong id = ((FVar)fv).Id;
            sc.Types[id] = b.Domain;
            bool prf = i >= np && _typing.IsProposition(b.Domain, sc.Types) == true;
            sc.Vars[id] = i < np ? ps[i] : prf ? "(/)" : fields[i - np];
            if (i >= np)
            {
                isProof.Add(prf);
            }
            cty = _ops.Instantiate(b.Body, [fv]);
        }
        Ops.Spine(cty, out List<Expr> resArgs);
        List<string> idx = resArgs.Skip(np).Select(e => Tr(e, sc)).ToList();
        string tuple = Tuple(idx);

        // 1. t e. L: by the constructor, its proof fields' premises from their hypotheses (lean-pf).
        (Proof eqI, _, _) = Unfold(ph, itok, ps.Concat(idx).ToList(), (i, dom) => Pick(ph, $"{ps.Concat(idx).ElementAt(i)} e. {dom}"));
        string iff = Rhs(eqI);
        string cond = pr.Render(pr.Parse("class", iff.Split(' '))!.Children[0]);
        var facts = new List<Proof>();
        var d = new PCtx { Ph = ph };
        ulong k0 = 1;
        for (int i = 0; i < nf; i++)
        {
            if (isProof[i])
            {
                string dom = cdoms[np + i];
                facts.Add(_d.Syl(_d.Jca(PropIn2o(d, dom), Pick(ph, $"{fields[i]} e. {dom}")), ApplyId("lean-pf", S(("A", dom), ("B", fields[i])))));
                d.Binders.Add(fields[i]);
            }
            else
            {
                d.Vars[k0++] = fields[i];
                d.Binders.Add(fields[i]);
            }
        }
        int j = Array.FindIndex(ind.Ctors, c => ReferenceEquals(c, ctor.Name));
        Proof tInL = HoldsLeastCtor(d, ind, j, cond, facts);
        string least = pr.Render(pr.Parse("wff", cond.Split(' '))!.Children[1]);

        // The major premise is (/), in ⟦I params indices⟧.
        (Proof eqV, _, _) = Unfold(ph, ctok, ctorArgs, (i, dom) => Pick(ph, $"{ctorArgs[i]} e. {dom}"));
        Proof zeroIn = pr.Apply("mpbird", S(("ph", ph), ("ps", $"(/) e. {iff}"), ("ch", cond)), tInL, _d.Lift(ph, ApplyId("lean-prop", S(("ph", cond)))));
        Proof zeroInI = pr.Apply("eleqtrrd", S(("ph", ph), ("A", "(/)"), ("B", iff), ("C", Lhs(eqI))), zeroIn, eqI);
        Proof vIn = pr.Apply("eqeltrd", S(("ph", ph), ("A", v), ("B", Rhs(eqV)), ("C", Lhs(eqI))), eqV, zeroInI);

        // 2. frr2.
        var allArgs = recArgs.Concat(idx).Append(v).ToList();
        (Proof eqR, _, _) = Unfold(ph, rtok, allArgs, (i, dom) => i < nrec + ni ? Pick(ph, $"{allArgs[i]} e. {dom}") : vIn);
        string frApp = Rhs(eqR);
        string fr = Part(frApp, "F"), t0 = Part(frApp, "A");
        string rel = Part(fr, "R"), lset = Part(fr, "A"), caseApp = Part(fr, "F");
        Proof tIn = tInL;
        if (t0 != tuple || lset != least)
        {
            Proof bi = pr.Apply("eleq12d", S(("ph", ph), ("A", tuple), ("B", t0), ("C", least), ("D", lset)), AlphaIn(ph, tuple, t0), AlphaIn(ph, least, lset));
            tIn = pr.Apply("mpbid", S(("ph", ph), ("ps", $"{tuple} e. {least}"), ("ch", $"{t0} e. {lset}")), tInL, bi);
        }
        Proof frOk = FrAt(ph, ind.Name, ps, rel, lset);
        Proof lSet = Exists(ph, lset);
        Proof seOk = _d.Syl(lSet, pr.Apply("exse", S(("A", lset), ("V", "_V"), ("R", rel))));
        Proof frEq = pr.Apply("eqid", S(("A", fr)));
        Proof once = _d.Syl(_d.Jca(_d.Jca(frOk, seOk), tIn), pr.Apply("frr2", S(("R", rel), ("A", lset), ("G", caseApp), ("X", t0), ("F", fr)), frEq));
        string pred = $"Pred ( {rel} , {lset} , {t0} )";
        string g = $"( {fr} |` {pred} )";

        // 3. The case analysis at t (as RecursiveIota).
        string a0 = Part(caseApp, "x"), f0 = Part(caseApp, "y"), body0 = Part(caseApp, "C");
        var used = (fr + " " + t0 + " " + ph).Split(' ').ToHashSet();
        string a = FirstVar(x => !used.Contains(x) && x != a0 && x != f0);
        string f = FirstVar(x => !used.Contains(x) && x != a0 && x != f0 && x != a);
        var extraVars = new List<string> { a, f };
        string bodyA = Subst(body0, a0, a), body = Subst(bodyA, f0, f);
        string mpo = $"( {a} e. _V , {f} e. _V |-> {body} )";
        Proof ren2 = pr.Apply("cbvmpov", S(("x", a0), ("y", f0), ("z", a), ("w", f), ("A", "_V"), ("B", "_V"), ("C", body0), ("E", bodyA), ("D", body)),
            _d.Congruence("class", Subst(body0, a0, "Z"), "Z", pr.Apply("id", S(("ph", $"{a0} = {a}")))),
            _d.Congruence("class", Subst(bodyA, f0, "Z"), "Z", pr.Apply("id", S(("ph", $"{f0} = {f}")))));
        string atT = Subst(body, a, t0), atTg = Subst(atT, f, g);
        Proof toMpo = pr.Apply("oveqd", S(("ph", ph), ("A", caseApp), ("B", mpo), ("C", t0), ("D", g)), _d.Lift(ph, ren2));
        Proof h1 = _d.Congruence("class", Subst(body, a, "Z"), "Z", pr.Apply("id", S(("ph", $"{a} = {t0}"))));
        Proof h2 = _d.Congruence("class", Subst(atT, f, "Z"), "Z", pr.Apply("id", S(("ph", $"{f} = {g}"))));
        Proof frFn = _d.Syl(_d.Jca(frOk, seOk), pr.Apply("frr1", S(("R", rel), ("A", lset), ("G", caseApp), ("F", fr)), frEq));
        Proof frSet = _d.Syl(_d.Jca(frFn, lSet), pr.Apply("fnex", S(("F", fr), ("A", lset), ("B", "_V"))));
        Proof gSet = _d.Syl(frSet, pr.Apply("resexg", S(("A", fr), ("V", "_V"), ("B", pred))));
        _known[(ph, fr)] = frSet;
        _known[(ph, g)] = gSet;
        Proof ov = _d.Syl(pr.Apply("3jca", S(("ph", ph), ("ps", $"{t0} e. _V"), ("ch", $"{g} e. _V"), ("th", $"{atTg} e. _V")),
                Exists(ph, t0), gSet, Exists(ph, atTg)),
            pr.Apply("ovmpog", S(("x", a), ("y", f), ("A", t0), ("B", g), ("C", "_V"), ("D", "_V"), ("R", body), ("G", atT), ("S", atTg), ("F", mpo), ("H", "_V")),
                h1, h2, pr.Apply("eqid", S(("A", mpo)))));
        Proof cur = _d.Trans(_d.Trans(_d.Trans(eqR, once), toMpo), ov);
        cur = _d.Trans(cur, UnfoldRaw(ph, casetok, Part(atTg, "A")));
        if (Simp(ph, Rhs(cur)) is Proof simp)
        {
            cur = _d.Trans(cur, simp);
        }
        // The packed argument's projections, also under the case's maps (Projections leaves them: g binds letters).
        cur = _d.Trans(cur, PairProjections(ph, Rhs(cur)));
        if (Simp(ph, Rhs(cur)) is Proof simp2)
        {
            cur = _d.Trans(cur, simp2);
        }
        Debug($"LeastIota {ctor.Name}: the case analysis at t came out as {Rhs(cur)}");

        // 4. Each ( g ` e⃗ ) under the maps over zs: the recursor at e⃗.
        var premFacts = facts;
        Proof Rewrite(string ctx, string text, List<(string Var, string Dom)> zs)
        {
            SyntaxTree n = pr.Parse("class", text.Split(' '))!;
            if (!text.Contains(g, StringComparison.Ordinal))
            {
                return _d.Refl(ctx, text);
            }
            if (n.Rule.Label == "cfv" && pr.Render(n.Children[1]) == g)
            {
                return InductionHyp(ctx, pr.Render(n.Children[0]), zs);
            }
            if (n.Rule.Label == "cmpt")
            {
                string x = pr.Render(n.Children[0]), dom = pr.Render(n.Children[1]), bd = pr.Render(n.Children[2]);
                if (ctx.Split(' ').Contains(x))
                {
                    // mpteq2dva wants the map's variable out of the context: rename this map's alone (g, closed, has
                    // binders of its own that must stay as they are for the rewrite to find it).
                    string x2 = FreshFor(ctx, text);
                    string map2 = $"( {x2} e. {dom} |-> {SubstFree(bd, x, x2)} )";
                    Proof ren = AlphaIn(ctx, text, map2);
                    Proof rest = Rewrite(ctx, map2, zs);
                    return _d.Trans(ren, rest);
                }
                string c2 = $"( {ctx} /\\ {x} e. {dom} )";
                Proof inner = Rewrite(c2, bd, zs.Append((x, dom)).ToList());
                return pr.Apply("mpteq2dva", S(("ph", ctx), ("x", x), ("A", dom), ("B", bd), ("C", Rhs(inner))), inner);
            }
            if (n.Rule.Label == "cfv")
            {
                string arg = pr.Render(n.Children[0]), fn = pr.Render(n.Children[1]);
                Proof pf = Rewrite(ctx, fn, zs), pa = Rewrite(ctx, arg, zs);
                return pr.Apply("fveq12d", S(("ph", ctx), ("F", fn), ("G", Rhs(pf)), ("A", arg), ("B", Rhs(pa))), pf, pa);
            }
            throw new Refused($"LeastIota: can't rewrite the induction hypotheses in {text})");
        }

        // ( ctx -> ( g ` e ) = I.rec params motive minor e⃗ (/) ), e = <. e⃗ >. the premise's index at zs.
        Proof InductionHyp(string ctx, string e, List<(string Var, string Dom)> zs)
        {
            // e e. L: a premise, over L through ⟦I …⟧, instantiated at zs.
            Proof? eInL = null;
            foreach (Proof fact in premFacts)
            {
                try
                {
                    eInL = PremiseAt(ctx, _d.Syl(Restrict(ctx, ph), fact), zs, e, least);
                    break;
                }
                catch (Refused ex)
                {
                    Debug($"LeastIota: {ex.Message}");
                }
            }
            if (eInL is not Proof inL)
            {
                throw new Refused($"LeastIota: no premise puts {e} in {least}");
            }
            if (least != lset)
            {
                inL = pr.Apply("eleqtrd", S(("ph", ctx), ("A", e), ("B", least), ("C", lset)), inL, AlphaIn(ctx, least, lset));
            }
            // e R t: R's union at the fields and zs (ssiun2s, from the inside out).
            Proof eR = RelHolds(ctx, rel, e, t0, zs);
            Proof predBi = _d.Syl(_d.Jca(Exists(ctx, t0), inL), pr.Apply("elpredg", S(("X", t0), ("B", "_V"), ("Y", e), ("A", lset), ("R", rel))));
            Proof inPred = pr.Apply("mpbird", S(("ph", ctx), ("ps", $"{e} e. {pred}"), ("ch", $"{e} {rel} {t0}")), eR, predBi);
            Proof e1 = _d.Syl(inPred, pr.Apply("fvres", S(("A", e), ("B", pred), ("F", fr))));
            // ( F ` e ) is the recursor at e⃗ and (/).
            List<string> eIdx = TupleFields(e, ni);
            var backArgs = recArgs.Concat(eIdx).Append("(/)").ToList();
            Proof majorIn(string dom)
            {
                (Proof eqIe, _, _) = Unfold(ctx, itok, ps.Concat(eIdx).ToList(), (i, dm) => i < np ? Pick(ctx, $"{ps[i]} e. {dm}") : TextMem(new PCtx { Ph = ctx }, eIdx[i - np], dm));
                string iffE = Rhs(eqIe), condE = pr.Render(pr.Parse("class", iffE.Split(' '))!.Children[0]);
                string inE = $"{Tuple(eIdx)} e. {lset}";
                Proof cnd = condE == inE ? inL : pr.Apply("eleqtrd", S(("ph", ctx), ("A", Tuple(eIdx)), ("B", lset), ("C", pr.Render(pr.Parse("wff", condE.Split(' '))!.Children[1]))),
                    inL, AlphaIn(ctx, lset, pr.Render(pr.Parse("wff", condE.Split(' '))!.Children[1])));
                Proof z0 = pr.Apply("mpbird", S(("ph", ctx), ("ps", $"(/) e. {iffE}"), ("ch", condE)), cnd, _d.Lift(ctx, ApplyId("lean-prop", S(("ph", condE)))));
                Proof zI = pr.Apply("eleqtrrd", S(("ph", ctx), ("A", "(/)"), ("B", iffE), ("C", Lhs(eqIe))), z0, eqIe);
                return Lhs(eqIe) == dom ? zI : pr.Apply("eleqtrd", S(("ph", ctx), ("A", "(/)"), ("B", Lhs(eqIe)), ("C", dom)), zI, AlphaIn(ctx, Lhs(eqIe), dom));
            }
            (Proof back, _, _) = Unfold(ctx, rtok, backArgs, (i, dom) => i < nrec ? Pick(ctx, $"{recArgs[i]} e. {dom}")
                : i < nrec + ni ? TextMem(new PCtx { Ph = ctx }, backArgs[i], dom) : majorIn(dom));
            Proof fe = Rhs(back) == $"( {fr} ` {e} )" ? _d.Symm(back) : _d.Trans(AlphaIn(ctx, $"( {fr} ` {e} )", Rhs(back)), _d.Symm(back));
            return _d.Trans(e1, fe);
        }

        Proof rewritten = Rewrite(ph, Rhs(cur), []);
        cur = _d.Trans(cur, rewritten);
        if (Rhs(cur).Contains(" Pred ( ", StringComparison.Ordinal))
        {
            throw new Refused($"LeastIota: an induction hypothesis was left unrewritten: {Rhs(cur)}");
        }
        Debug($"LeastIota {ctor.Name}: {Rhs(cur)}");
        string[] dv = DistinctFor([itok, ctok, rtok, steptok, ltok, casetok], recArgs.Concat(fields));
        return (cur.Proves, cur.Proof, [string.Join(' ', $"{dv[0]} {string.Join(' ', extraVars)}".Split(' ', StringSplitOptions.RemoveEmptyEntries).Distinct())]);
    }

    /// <summary>The fields of a tuple <. e1 , <. e2 , … (/) >. >., n of them.</summary>
    private List<string> TupleFields(string e, int n)
    {
        var r = new List<string>();
        string cur = e;
        for (int i = 0; i < n; i++)
        {
            SyntaxTree m = pr.Parse("class", cur.Split(' '))!;
            if (m.Rule.Label != "cop")
            {
                throw new Refused($"not a tuple of {n}: {e}");
            }
            r.Add(pr.Render(m.Children[0]));
            cur = pr.Render(m.Children[1]);
        }
        return r;
    }

    /// <summary>
    /// ( ph -> R Fr L ), R the recursor's relation and L the least set at the parameters ps: lean-least-fr at the packed
    /// argument, its projections evaluated (the simplifier) and its bound names matched.
    /// </summary>
    private Proof FrAt(string ph, Name ind, List<string> ps, string rel, string lset)
    {
        string label = LeastFrLemma(ind);
        string packed = Tuple(new[] { "U" }.Concat(ps).ToList());
        Statement st = pr.Database[label];
        var sub = st.Hyps.Where(h => h.Kind == 'f').ToDictionary(h => h.Var!, h => h.Var!);
        sub["A"] = packed;
        Proof inst = pr.Apply(label, sub);
        Proof fr0 = _d.Syl(_d.Jca(Hyp(ph, UHyp)!.Value, Exists(ph, packed)), inst);
        // By the syntax rule's variable names (its children are in the order of its hypotheses: A before R).
        SyntaxTree w = pr.Parse("wff", _d.Split(fr0.Proves).X.Split(' '))!;
        var wv = w.Rule.Hyps.Where(h => h.Kind == 'f').Select(h => h.Var!).ToList();
        string relA = pr.Render(w.Children[wv.IndexOf("R")]), lA = pr.Render(w.Children[wv.IndexOf("A")]);
        Proof eqRel = Simp(ph, relA) is Proof sr ? sr : _d.Refl(ph, relA);
        if (Rhs(eqRel) != rel)
        {
            eqRel = _d.Trans(eqRel, AlphaIn(ph, Rhs(eqRel), rel));
        }
        Proof eqL = lA == lset ? _d.Refl(ph, lA) : (Simp(ph, lA) is Proof sl && Rhs(sl) == lset ? sl : AlphaIn(ph, lA, lset));
        // The congruences have no rule for Fr: freq1 and freq2.
        Proof bi1 = _d.Syl(eqRel, pr.Apply("freq1", S(("R", relA), ("S", rel), ("A", lA))));
        Proof bi2 = _d.Syl(eqL, pr.Apply("freq2", S(("A", lA), ("B", lset), ("R", rel))));
        Proof fr1 = pr.Apply("mpbid", S(("ph", ph), ("ps", $"{relA} Fr {lA}"), ("ch", $"{rel} Fr {lA}")), fr0, bi1);
        return pr.Apply("mpbid", S(("ph", ph), ("ps", $"{rel} Fr {lA}"), ("ch", $"{rel} Fr {lset}")), fr1, bi2);
    }

    /// <summary>
    /// ( ctx -> e e. L ), from ( ctx -> (/) e. P ), P a premise over L through ⟦I …⟧: its quantifiers instantiated at the
    /// variables zs (from the innermost maps of the context, in order; their hypotheses z e. dom in ctx), down to
    /// ⟦I params e⃗⟧, unfolded.
    /// </summary>
    private Proof PremiseAt(string ctx, Proof holds0, List<(string Var, string Dom)> zs, string e, string least)
    {
        string prem = _d.Split(holds0.Proves).X[7..];
        Proof holds = holds0;
        var avoidAll = new HashSet<string>($"{ctx} {prem} {e}".Split(' ').Where(x => SetVars.Contains(x)));
        string prem1 = RenameApart(prem, avoidAll);
        if (prem1 != prem)
        {
            holds = pr.Apply("eleqtrd", S(("ph", ctx), ("A", "(/)"), ("B", prem), ("C", prem1)), holds, AlphaIn(ctx, prem, prem1));
        }
        string cur = prem1;
        foreach (var (z, zdom) in zs.TakeLast(CountQuantifiers(prem1)))
        {
            SyntaxTree cn = pr.Parse("class", cur.Split(' '))!;
            SyntaxTree ral = cn.Children[0];
            string x = pr.Render(ral.Children[1]), dom = pr.Render(ral.Children[2]), body = pr.Render(ral.Children[0]);
            string all = pr.Render(ral);
            Proof allH = pr.Apply("mpbid", S(("ph", ctx), ("ps", $"(/) e. {cur}"), ("ch", all)), holds, _d.Lift(ctx, ApplyId("lean-prop", S(("ph", all)))));
            Proof zIn = Hyp(ctx, $"{z} e. {zdom}")!.Value;
            if (zdom != dom)
            {
                Proof eqd = Simp(ctx, zdom) is Proof sd ? sd : _d.Refl(ctx, zdom);
                if (Rhs(eqd) != dom)
                {
                    eqd = _d.Trans(eqd, AlphaIn(ctx, Rhs(eqd), dom));
                }
                zIn = pr.Apply("eleqtrd", S(("ph", ctx), ("A", z), ("B", zdom), ("C", dom)), zIn, eqd);
            }
            string bodyZ = SubstFree(body, x, z);
            Proof rsp = pr.Apply("rspcv", S(("x", x), ("A", z), ("B", dom), ("ph", body), ("ps", bodyZ)), SubstEq("wff", body, x, z));
            holds = pr.Apply("mpd", S(("ph", ctx), ("ps", all), ("ch", bodyZ)), allH, _d.Syl(zIn, rsp));
            if (!bodyZ.StartsWith("(/) e. ", StringComparison.Ordinal))
            {
                throw new Refused($"the premise's body isn't a proposition held: {bodyZ}");
            }
            cur = bodyZ[7..];
        }
        // The leaf: ⟦I params e⃗⟧ (or the step's family at e⃗), unfolded to if ( <. e⃗ >. e. L , 1o , (/) ).
        if (LeafIf(ctx, cur) is not (Proof eqA, _))
        {
            throw new Refused($"the premise's leaf isn't the proposition applied: {cur}");
        }
        string ifL = Rhs(eqA);
        string inL = pr.Render(pr.Parse("class", ifL.Split(' '))!.Children[0]);
        Proof inH = pr.Apply("mpbid", S(("ph", ctx), ("ps", $"(/) e. {ifL}"), ("ch", inL)),
            pr.Apply("eleqtrd", S(("ph", ctx), ("A", "(/)"), ("B", cur), ("C", ifL)), holds, eqA), _d.Lift(ctx, ApplyId("lean-prop", S(("ph", inL)))));
        SyntaxTree inn = pr.Parse("wff", inL.Split(' '))!;
        string idxP = pr.Render(inn.Children[0]), setP = pr.Render(inn.Children[1]);
        if (setP != least)
        {
            inH = pr.Apply("eleqtrd", S(("ph", ctx), ("A", idxP), ("B", setP), ("C", least)), inH, AlphaIn(ctx, setP, least));
        }
        if (idxP != e)
        {
            Proof eqE = Simp(ctx, e) is Proof se && Rhs(se) == idxP ? se : AlphaIn(ctx, e, idxP);
            inH = pr.Apply("eqeltrd", S(("ph", ctx), ("A", e), ("B", idxP), ("C", least)), eqE, inH);
        }
        return inH;
    }

    private int CountQuantifiers(string prem)
    {
        int n = 0;
        string cur = prem;
        while (pr.Parse("class", cur.Split(' ')) is SyntaxTree { Rule.Label: "cif" } cn && cn.Children[0].Rule.Label == "wral")
        {
            n++;
            string body = pr.Render(cn.Children[0].Children[0]);
            if (!body.StartsWith("(/) e. ", StringComparison.Ordinal))
            {
                break;
            }
            cur = body[7..];
        }
        return n;
    }

    /// <summary>
    /// ( ctx -> e R t ), R = U_ o e. D … ( U_ zs { &lt;. idx , res &gt;. } u. … ): a member of one of R's singletons, found
    /// by matching &lt;. e , t &gt;. against each one's pair (binders as pattern variables), then ssiun2s from the inside out.
    /// </summary>
    private Proof RelHolds(string ctx, string rel, string e, string t0, List<(string Var, string Dom)> zs)
    {
        string pair = $"<. {e} , {t0} >.";
        // R's binders renamed apart from the context and the pair.
        var avoid = new HashSet<string>($"{ctx} {pair}".Split(' ').Where(x => SetVars.Contains(x)));
        string relW = RenameApart(rel, avoid);
        Proof inW = InRel(ctx, relW, pair, new Dictionary<string, string>(), zs);
        Proof inR = pr.Apply("eleqtrrd", S(("ph", ctx), ("A", pair), ("B", relW), ("C", rel)), inW, AlphaIn(ctx, rel, relW));
        return pr.Apply("sylibr", S(("ph", ctx), ("ps", $"{pair} e. {rel}"), ("ch", $"{e} {rel} {t0}")), inR, pr.Apply("df-br", S(("A", e), ("B", t0), ("R", rel))));
    }

    /// <summary>( ctx -> pair e. part ), the binders met so far bound to their witnesses in sub.</summary>
    private Proof InRel(string ctx, string part, string pair, Dictionary<string, string> sub, List<(string Var, string Dom)> zs)
    {
        SyntaxTree n = pr.Parse("class", part.Split(' '))!;
        switch (n.Rule.Label)
        {
            case "cun":
                {
                    string l = pr.Render(n.Children[0]), r = pr.Render(n.Children[1]);
                    try
                    {
                        Proof pl = InRel(ctx, l, pair, new Dictionary<string, string>(sub), zs);
                        return _d.Syl(pl, pr.Apply("elun1", S(("A", pair), ("B", l), ("C", r))));
                    }
                    catch (Refused)
                    {
                        Proof prr = InRel(ctx, r, pair, new Dictionary<string, string>(sub), zs);
                        return _d.Syl(prr, pr.Apply("elun2", S(("A", pair), ("B", l), ("C", r))));
                    }
                }
            case "ciun":
                {
                    string x = pr.Render(n.Children[0]), dom = pr.Render(n.Children[1]), body = pr.Render(n.Children[2]);
                    // The witness: x's value read off the singleton's pair against ours.
                    // The witness: x's value read off the singleton's pair against ours; or, for a binder the pair doesn't
                    // mention (a premise's proof, hy : r y x), a variable of the context's maps over that domain.
                    string? w = Witness(body, x, pair);
                    Proof? wIn = null;
                    if (w is null)
                    {
                        foreach (var (z, zdom) in zs)
                        {
                            try
                            {
                                Proof eq = TextEq(ctx, zdom, dom);
                                wIn = pr.Apply("eleqtrd", S(("ph", ctx), ("A", z), ("B", zdom), ("C", dom)), Hyp(ctx, $"{z} e. {zdom}")!.Value, eq);
                                w = z;
                                break;
                            }
                            catch (Refused)
                            {
                            }
                        }
                    }
                    if (w is null)
                    {
                        throw new Refused($"no witness for {x} in {body} against {pair}");
                    }
                    string bodyW = SubstFree(body, x, w);
                    Proof inner = InRel(ctx, bodyW, pair, sub, zs);
                    wIn ??= TryHyp(new PCtx { Ph = ctx }, $"{w} e. {dom}") ?? HypAlpha(new PCtx { Ph = ctx }, w, dom) ?? TextMem(new PCtx { Ph = ctx }, w, dom);
                    Proof ss = _d.Syl(wIn.Value, pr.Apply("ssiun2s", S(("x", x), ("A", dom), ("B", body), ("C", w), ("D", bodyW)), SubstEq("class", body, x, w)));
                    return pr.Apply("sseldd", S(("ph", ctx), ("A", bodyW), ("B", part), ("C", pair)), ss, inner);
                }
            case "csn":
                {
                    string elem = pr.Render(n.Children[0]);
                    Proof eq = elem == pair ? _d.Refl(ctx, pair) : (Simp(ctx, elem) is Proof se && Rhs(se) == pair ? _d.Symm(se) : AlphaIn(ctx, pair, elem));
                    if (elem == pair)
                    {
                        return _d.Syl(Exists(ctx, pair), pr.Apply("snidg", S(("A", pair), ("V", "_V"))));
                    }
                    Proof inSnE = _d.Syl(Exists(ctx, elem), pr.Apply("snidg", S(("A", elem), ("V", "_V"))));
                    return pr.Apply("eqeltrd", S(("ph", ctx), ("A", pair), ("B", elem), ("C", part)), eq, inSnE);
                }
        }
        throw new Refused($"R isn't a union of pairs: {part}");
    }

    /// <summary>The value x takes when the pair under x's binder (in body's singleton) matches the given pair.</summary>
    private string? Witness(string body, string x, string pair)
    {
        SyntaxTree n = pr.Parse("class", body.Split(' '))!;
        while (n.Rule.Label is "ciun" or "cun")
        {
            n = n.Rule.Label == "ciun" ? n.Children[2] : n.Children[0];
        }
        if (n.Rule.Label != "csn")
        {
            return null;
        }
        return Match(pr.Parse("class", pr.Render(n.Children[0]).Split(' '))!, pr.Parse("class", pair.Split(' '))!, x);
    }

    private string? Match(SyntaxTree pat, SyntaxTree val, string x)
    {
        if (pat.Rule.Label == "cv" && pr.Render(pat) == x)
        {
            return pr.Render(val);
        }
        if (pat.Rule.Label != val.Rule.Label || pat.Children.Count != val.Children.Count)
        {
            return null;
        }
        for (int i = 0; i < pat.Children.Count; i++)
        {
            if (pat.Children[i].Rule.Kind == 'f')
            {
                continue;
            }
            if (Match(pat.Children[i], val.Children[i], x) is string w)
            {
                return w;
            }
        }
        return null;
    }

    /// <summary>
    /// ( ctx -> X = X' ), every ( 1st ` &lt;. a , b &gt;. ) and ( 2nd ` &lt;. a , b &gt;. ) in X evaluated (op1stg, op2ndg, by
    /// congruence), innermost first, a and b sets in ctx. For pairs of closed terms (a packed argument): the binders
    /// they sit under don't reach into them.
    /// </summary>
    private Proof PairProjections(string ctx, string x)
    {
        Proof acc = _d.Refl(ctx, x);
        for (int guard = 0; guard < 256; guard++)
        {
            string cur = Rhs(acc);
            (string Term, string Proj, string A, string B)? found = null;
            void Walk(SyntaxTree n)
            {
                foreach (SyntaxTree c in n.Children)
                {
                    if (found is null)
                    {
                        Walk(c);
                    }
                }
                if (found is null && n.Rule.Label == "cfv" && pr.Render(n.Children[1]) is "1st" or "2nd" && n.Children[0].Rule.Label == "cop")
                {
                    SyntaxTree op = n.Children[0];
                    found = (pr.Render(n), pr.Render(n.Children[1]), pr.Render(op.Children[0]), pr.Render(op.Children[1]));
                }
            }
            Walk(pr.Parse("class", cur.Split(' '))!);
            if (found is not (string term, string proj, string a, string b))
            {
                break;
            }
            Proof e1 = _d.Syl(_d.Jca(Exists(ctx, a), Exists(ctx, b)), pr.Apply(proj == "1st" ? "op1stg" : "op2ndg", S(("A", a), ("B", b), ("V", "_V"), ("W", "_V"))));
            string holed = (" " + cur + " ").Replace(" " + term + " ", " Z ").Trim();
            acc = _d.Trans(acc, _d.Congruence("class", holed, "Z", e1));
        }
        return acc;
    }
}
