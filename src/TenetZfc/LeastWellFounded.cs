using TenetZfc.Metamath;
using Proof = (System.Collections.Generic.List<string> Proof, TenetZfc.Metamath.Expr Proves);

namespace TenetZfc;

/// <summary>
/// #48 step 3: the recursor's relation is well-founded on the least set.
///
///   lean-least-fr-I: |- ( ( U e. … /\ A e. _V ) -> R_A Fr ( lean.I.-least ` A ) )
///
/// where R_A is the recursor's relation (<see cref="Model.LeastRelation"/>) with its parameters read from the packed
/// argument A, as the step reads them. By df-fr: take w C_ L, nonempty, and suppose every member of w has an
/// R-predecessor in w. Then L \ w is closed under the step: what the step adds over L \ w is in L (the step is
/// monotone and L is closed), and not in w, since an R-predecessor in w of such a tuple would be an index the
/// constructor's premise puts in L \ w. So L C_ ( L \ w ) (L is the least closed set), and w is empty (ssdifeq0).
/// </summary>
public sealed partial class Model
{
    /// <summary>lean-least-fr-I, for an inductive defined as a least fixed point with one constructor. Emitted once.</summary>
    public string LeastFrLemma(Name ind)
    {
        string tok = Token(ind) ?? throw new Refused($"{ind}: no token");
        string label = $"lean-least-fr-{LabelOf(ind)}";
        if (Has(label))
        {
            return label;
        }
        Define(ind);
        EnsureTowerLemmas();
        EnsurePf();
        string steptok = tok + ".-step", ltok = tok + ".-least";
        if (!_values.ContainsKey(steptok) || !_values.ContainsKey(ltok))
        {
            throw new Refused($"{ind} isn't a least fixed point in the model (no {steptok})");
        }
        ConstInfo info = env.Find(ind)!;
        if (info.Ctors.Length != 1)
        {
            throw new Refused($"{ind} has {info.Ctors.Length} constructors; its recursor's well-foundedness covers one");
        }
        ConstInfo ctor = env.Find(info.Ctors[0])!;

        // R at the packed argument A.
        const string p = "A";
        var sc = NewScope();
        Expr ty = info.Type;
        var pfv = new List<Expr>();
        var ps = Telescope(ref ty, info.NumParams, sc, pfv);
        var (rel0, outer, _) = LeastRelation(info, ctor, sc, pfv);
        string rel = Unpack(rel0, new[] { UniverseVar }.Concat(ps.Select(q => q.Var)).ToList(), p);

        string ph = $"( {UHyp} /\\ {p} e. _V )";
        string least = $"( {ltok} ` {p} )";
        Proof leastSet = LeastIsSet(ph, ltok, p);

        // df-fr's letters, and the context: w C_ L, w =/= (/), and every member of w has a predecessor in w (H).
        var taken = new HashSet<string>($"{rel} {least} {ph}".Split(' '));
        string Pick()
        {
            string v = FirstVar(x => !taken.Contains(x));
            taken.Add(v);
            return v;
        }
        string w = Pick(), y = Pick(), s = Pick(), s1 = Pick();
        string ph0 = $"( {w} C_ {least} /\\ {w} =/= (/) )";
        string goal = $"E. {y} e. {w} A. {s} e. {w} -. {s} {rel} {y}";
        string h = $"A. {y} e. {w} E. {s} e. {w} {s} {rel} {y}";
        string ctx1 = $"( {ph} /\\ {ph0} )", ctx3 = $"( {ctx1} /\\ {h} )";
        string lw = $"( {least} \\ {w} )", vw = $"( _V \\ {w} )";
        string avoid = $"{rel} {w} {y} {s} {s1}";

        Proof leastSet3 = _d.Syl(Restrict(ctx3, ph), leastSet);
        _known[(ctx3, least)] = leastSet3;
        Proof lwSet = _d.Syl(leastSet3, pr.Apply("difexg", S(("A", least), ("B", w), ("V", "_V"))));
        _known[(ctx3, lw)] = lwSet;

        // What the step adds over L \ w is in L: parts ( L \ w ) C_ parts ( L ) C_ L.
        (Proof eqW, string partsW) = StepAt(ctx3, steptok, p, lw, avoid, renameFromAvoid: true);
        (_, string partsL) = StepAt(ctx3, steptok, p, least, $"{avoid} {partsW}", renameFromAvoid: true);
        Proof partsLSubL = PartsOfLeastIn(ctx3, steptok, ltok, p, least, partsL, leastSet3);
        Proof difss = _d.Lift(ctx3, pr.Apply("difss", S(("A", least), ("B", w))));
        Proof mono = MonoParts(ctx3, partsW, partsL, lw, least, difss);
        Proof inL = pr.Apply("sstrd", S(("ph", ctx3), ("A", partsW), ("B", partsL), ("C", least)), mono, partsLSubL);

        // ... and outside w.
        string e = FreshFor(ctx3, partsW, avoid, s1);
        Proof each = MemberOfParts(ctx3, partsW, vw, e, (cx, tuple) => TupleOutside(cx.Ph, tuple, w, y, s, s1, rel, h, lw, outer.Count));
        Proof inV = pr.Apply("ssrdv", S(("ph", ctx3), ("x", e), ("A", partsW), ("B", vw)), each);
        Proof inBoth = pr.Apply("ssind", S(("ph", ctx3), ("A", partsW), ("B", least), ("C", vw)), inL, inV);
        Proof inLw = pr.Apply("sseqtrd", S(("ph", ctx3), ("A", partsW), ("B", $"( {least} i^i {vw} )"), ("C", lw)), inBoth,
            _d.Lift(ctx3, pr.Apply("invdif", S(("A", least), ("B", w)))));
        Proof un = pr.Apply("unssd", S(("ph", ctx3), ("A", lw), ("B", partsW), ("C", lw)), pr.Apply("ssidd", S(("ph", ctx3), ("A", lw))), inLw);
        Proof closed = pr.Apply("eqsstrd", S(("ph", ctx3), ("A", Lhs(eqW)), ("B", Rhs(eqW)), ("C", lw)), eqW, un);

        // So L C_ ( L \ w ), and w C_ L C_ ( L \ w ): w is empty.
        Proof lSub = LeastIn(ctx3, ltok, p, lw, closed);
        Proof wInL = _d.Syl(Hyp(ctx3, ph0)!.Value, pr.Apply("simpl", S(("ph", $"{w} C_ {least}"), ("ps", $"{w} =/= (/)"))));
        Proof wSub = pr.Apply("sstrd", S(("ph", ctx3), ("A", w), ("B", least), ("C", lw)), wInL, lSub);
        Proof empty = pr.Apply("sylib", S(("ph", ctx3), ("ps", $"{w} C_ {lw}"), ("ch", $"{w} = (/)")), wSub,
            pr.Apply("ssdifeq0", S(("A", w), ("B", least))));
        Proof hImp = pr.Apply("ex", S(("ph", ctx1), ("ps", h), ("ch", $"{w} = (/)")), empty);

        // -. goal -> H (ralnex, dfrex2), so -. goal -> w = (/), against w =/= (/).
        string notS = $"A. {s} e. {w} -. {s} {rel} {y}";
        Proof dfrex = pr.Apply("dfrex2", S(("x", s), ("A", w), ("ph", $"{s} {rel} {y}")));
        Proof hIff = pr.Apply("bitri", S(("ph", h), ("ps", $"A. {y} e. {w} -. {notS}"), ("ch", $"-. {goal}")),
            pr.Apply("ralbii", S(("ph", $"E. {s} e. {w} {s} {rel} {y}"), ("ps", $"-. {notS}"), ("x", y), ("A", w)), dfrex),
            pr.Apply("ralnex", S(("x", y), ("A", w), ("ph", notS))));
        Proof notGoalH = pr.Apply("biimpri", S(("ph", h), ("ps", $"-. {goal}")), hIff);
        Proof notGoalEmpty = pr.Apply("syl5", S(("ph", $"-. {goal}"), ("ps", h), ("ch", ctx1), ("th", $"{w} = (/)")), notGoalH, hImp);
        Proof ne = pr.Apply("neneqd", S(("ph", ctx1), ("A", w), ("B", "(/)")), _d.Syl(Hyp(ctx1, ph0)!.Value, pr.Apply("simpr", S(("ph", $"{w} C_ {least}"), ("ps", $"{w} =/= (/)")))));
        Proof found = pr.Apply("mt3d", S(("ph", ctx1), ("ch", $"{w} = (/)"), ("ps", goal)), ne, notGoalEmpty);

        // For every w; df-fr.
        Proof imp = pr.Apply("ex", S(("ph", ph), ("ps", ph0), ("ch", goal)), found);
        Proof all = pr.Apply("alrimiv", S(("ph", ph), ("ps", $"( {ph0} -> {goal} )"), ("x", w)), imp);
        Proof fr = pr.Apply("sylibr", S(("ph", ph), ("ps", $"A. {w} ( {ph0} -> {goal} )"), ("ch", $"{rel} Fr {least}")), all,
            pr.Apply("df-fr", S(("R", rel), ("A", least), ("x", w), ("y", y), ("z", s))));
        EmitLemma(label, $"The relation of {ind}'s recursor is well-founded on its least set (#48 step 3).", fr);
        return label;
    }

    /// <summary>
    /// ( ctx -> tuple e. ( _V \ w ) ), for a tuple the step adds over L \ w, given H (every member of w has an
    /// R-predecessor in w): a predecessor s1 of the tuple is an index the constructor's premise puts in L \ w
    /// (<see cref="PredecessorIn"/>), so not in w.
    /// </summary>
    private Proof TupleOutside(string ctx, string tuple, string w, string y, string s, string s1, string rel, string h, string lw, int nOuter)
    {
        string c4 = $"( {ctx} /\\ {tuple} e. {w} )";
        Proof tIn = Hyp(c4, $"{tuple} e. {w}")!.Value;
        Proof hH = Hyp(c4, h) ?? throw new Refused($"lean-least-fr: no {h} in {c4}");
        // H at the tuple: E. s e. w s R tuple, then with s1 for s (s is bound in H, which the context has).
        string body = $"E. {s} e. {w} {s} {rel} {y}";
        string atT = $"E. {s} e. {w} {s} {rel} {tuple}", atT1 = $"E. {s1} e. {w} {s1} {rel} {tuple}";
        Proof rsp = pr.Apply("rspcv", S(("x", y), ("A", tuple), ("B", w), ("ph", body), ("ps", atT)), SubstEq("wff", body, y, tuple));
        Proof some0 = pr.Apply("mpd", S(("ph", c4), ("ps", h), ("ch", atT)), hH, _d.Syl(tIn, rsp));
        Proof ren = pr.Apply("mptru", S(("ph", $"( {atT} <-> {atT1} )")), Alpha("wff", atT, atT1) ?? throw new Refused($"not alpha-equivalent: {atT}  vs  {atT1}"));
        Proof some = pr.Apply("sylib", S(("ph", c4), ("ps", atT), ("ch", atT1)), some0, ren);

        // No s1 in w is a predecessor: it would be in L \ w.
        string c5 = $"( {c4} /\\ {s1} e. {w} )", c6 = $"( {c5} /\\ {s1} {rel} {tuple} )";
        Proof sInLw = PredecessorIn(c6, s1, tuple, rel, lw, w, nOuter);
        Proof notInW = pr.Apply("eldifbd", S(("ph", c6), ("A", s1), ("B", Part(lw, "A")), ("C", w)), sInLw);
        Proof notR = pr.Apply("pm2.65da", S(("ph", c5), ("ps", $"{s1} {rel} {tuple}"), ("ch", $"{s1} e. {w}")), Hyp(c6, $"{s1} e. {w}")!.Value, notInW);
        Proof allNot = pr.Apply("ralrimiva", S(("ph", c4), ("ps", $"-. {s1} {rel} {tuple}"), ("x", s1), ("A", w)), notR);
        Proof none = _d.Syl(allNot, Bi1(pr.Apply("ralnex", S(("x", s1), ("A", w), ("ph", $"{s1} {rel} {tuple}")))));
        Proof notT = pr.Apply("pm2.65da", S(("ph", ctx), ("ps", $"{tuple} e. {w}"), ("ch", atT1)), some, none);

        Proof tSet = Exists(ctx, tuple);
        Proof both = _d.Jca(tSet, notT);
        return pr.Apply("mpbird", S(("ph", ctx), ("ps", $"{tuple} e. ( _V \\ {w} )"), ("ch", $"( {tuple} e. _V /\\ -. {tuple} e. {w} )")), both,
            _d.Lift(ctx, pr.Apply("eldif", S(("A", tuple), ("B", "_V"), ("C", w)))));
    }

    /// <summary>
    /// ( ctx -> s1 e. ( L \ w ) ), ctx having s1 R tuple, the tuple's fields (the step's binders over L \ w) and a
    /// proof of each recursive premise over L \ w. s1 R tuple: some outer fields o and premise binders zs give
    /// &lt;. s1 , tuple &gt;. = &lt;. idx ( o , zs ) , result ( o ) &gt;. (df-br, eliun, elsni, opthg). The result's
    /// fields are the tuple's (opthg again), so s1 is the premise's index at zs, which the premise puts in L \ w.
    /// </summary>
    private Proof PredecessorIn(string ctx, string s1, string tuple, string rel, string lw, string w, int nOuter)
    {
        string pair = $"<. {s1} , {tuple} >.", goal = $"{s1} e. {lw}";
        Proof inRel = pr.Apply("sylib", S(("ph", ctx), ("ps", $"{s1} {rel} {tuple}"), ("ch", $"{pair} e. {rel}")),
            Hyp(ctx, $"{s1} {rel} {tuple}")!.Value, pr.Apply("df-br", S(("A", s1), ("B", tuple), ("R", rel))));
        // The step's proofs of the recursive premises, over L \ w, in order.
        var premises = Conjuncts(ctx).Reverse()
            .Where(c => pr.Parse("wff", c.Split(' ')) is SyntaxTree { Rule.Label: "wcel" } n && pr.Render(n.Children[0]).Split(' ').Length == 1
                && pr.Render(n.Children[1]).Split(' ').Contains(w) && pr.Render(n.Children[1]).StartsWith("if ( ", StringComparison.Ordinal))
            .ToList();
        int leaf = 0;
        var binders = new List<(string Var, string Dom)>();

        Proof Walk(string c, string part)
        {
            SyntaxTree n = pr.Parse("class", part.Split(' '))!;
            switch (n.Rule.Label)
            {
                case "cun":
                    {
                        string l = pr.Render(n.Children[0]), r = pr.Render(n.Children[1]);
                        Proof either = pr.Apply("jaod", S(("ph", c), ("ps", $"{pair} e. {l}"), ("th", $"{pair} e. {r}"), ("ch", goal)), Walk(c, l), Walk(c, r));
                        return pr.Apply("biimtrid", S(("ph", $"{pair} e. {part}"), ("ps", $"( {pair} e. {l} \\/ {pair} e. {r} )"), ("ch", c), ("th", goal)),
                            pr.Apply("elun", S(("A", pair), ("B", l), ("C", r))), either);
                    }
                case "ciun":
                    {
                        string v = pr.Render(n.Children[0]), dom = pr.Render(n.Children[1]), body = pr.Render(n.Children[2]);
                        if (c.Split(' ').Contains(v) || pair.Split(' ').Contains(v) || lw.Split(' ').Contains(v))
                        {
                            throw new Refused($"lean-least-fr: R's bound variable {v} occurs in its context");
                        }
                        binders.Add((v, dom));
                        Proof inner = Walk($"( {c} /\\ {v} e. {dom} )", body);
                        binders.RemoveAt(binders.Count - 1);
                        Proof some = pr.Apply("rexlimdva", S(("ph", c), ("x", v), ("A", dom), ("ps", $"{pair} e. {body}"), ("ch", goal)), inner);
                        return pr.Apply("biimtrid", S(("ph", $"{pair} e. {part}"), ("ps", $"E. {v} e. {dom} {pair} e. {body}"), ("ch", c), ("th", goal)),
                            pr.Apply("eliun", S(("A", pair), ("x", v), ("B", dom), ("C", body))), some);
                    }
                case "csn":
                    {
                        string elem = pr.Render(n.Children[0]);
                        if (leaf >= premises.Count)
                        {
                            throw new Refused($"lean-least-fr: R has more premises than the step's tuple has proofs ({premises.Count}) in {ctx}");
                        }
                        string premHyp = premises[leaf++];
                        string c2 = $"( {c} /\\ {pair} = {elem} )";
                        Proof atLeaf = Leaf(c2, elem, premHyp, binders.Take(nOuter).ToList(), binders.Skip(nOuter).ToList());
                        Proof imp = pr.Apply("ex", S(("ph", c), ("ps", $"{pair} = {elem}"), ("ch", goal)), atLeaf);
                        return pr.Apply("syl5", S(("ph", $"{pair} e. {part}"), ("ps", $"{pair} = {elem}"), ("ch", c), ("th", goal)),
                            pr.Apply("elsni", S(("A", pair), ("B", elem))), imp);
                    }
            }
            throw new Refused($"lean-least-fr: R isn't a union of pairs: {part}");
        }

        Proof Leaf(string c, string elem, string premHyp, List<(string Var, string Dom)> os, List<(string Var, string Dom)> zs)
        {
            SyntaxTree en = pr.Parse("class", elem.Split(' '))!;
            string idx = pr.Render(en.Children[0]), result = pr.Render(en.Children[1]);
            Proof pairEq = Hyp(c, $"{pair} = {elem}")!.Value;
            Proof split = _d.Syl(_d.Jca(Exists(c, s1), Exists(c, tuple)),
                pr.Apply("opthg", S(("A", s1), ("B", tuple), ("C", idx), ("D", result), ("V", "_V"), ("W", "_V"))));
            Proof both = pr.Apply("mpbid", S(("ph", c), ("ps", $"{pair} = {elem}"), ("ch", $"( {s1} = {idx} /\\ {tuple} = {result} )")), pairEq, split);
            Proof sIdx = pr.Apply("simpld", S(("ph", c), ("ps", $"{s1} = {idx}"), ("ch", $"{tuple} = {result}")), both);
            Proof tRes = pr.Apply("simprd", S(("ph", c), ("ps", $"{s1} = {idx}"), ("ch", $"{tuple} = {result}")), both);

            // The result's fields: each outer field o is the tuple's field f (o = f).
            var eqs = new List<(string O, string F, Proof Eq)>();
            void Peel(string a, string b, Proof eq)   // eq: ( c -> a = b ), a the tuple's side
            {
                if (a == b)
                {
                    return;
                }
                SyntaxTree an = pr.Parse("class", a.Split(' '))!, bn = pr.Parse("class", b.Split(' '))!;
                if (bn.Rule.Label == "cv" && os.Any(o => o.Var == b))
                {
                    eqs.Add((b, a, _d.Symm(eq)));
                    return;
                }
                if (an.Rule.Label != "cop" || bn.Rule.Label != "cop")
                {
                    throw new Refused($"lean-least-fr: the result {b} isn't a tuple of the constructor's fields ({a})");
                }
                string a1 = pr.Render(an.Children[0]), a2 = pr.Render(an.Children[1]), b1 = pr.Render(bn.Children[0]), b2 = pr.Render(bn.Children[1]);
                Proof sp = _d.Syl(_d.Jca(Exists(c, a1), Exists(c, a2)),
                    pr.Apply("opthg", S(("A", a1), ("B", a2), ("C", b1), ("D", b2), ("V", "_V"), ("W", "_V"))));
                Proof bb = pr.Apply("mpbid", S(("ph", c), ("ps", $"{a} = {b}"), ("ch", $"( {a1} = {b1} /\\ {a2} = {b2} )")), eq, sp);
                Peel(a1, b1, pr.Apply("simpld", S(("ph", c), ("ps", $"{a1} = {b1}"), ("ch", $"{a2} = {b2}")), bb));
                Peel(a2, b2, pr.Apply("simprd", S(("ph", c), ("ps", $"{a1} = {b1}"), ("ch", $"{a2} = {b2}")), bb));
            }
            Peel(tuple, result, tRes);

            // A text over the outer fields, rewritten to the tuple's: ( c -> X = X[o := f] ).
            (Proof Eq, string To) ToFields(string x)
            {
                Proof acc = _d.Refl(c, x);
                string cur = x;
                foreach (var (o, f, eq) in eqs)
                {
                    if (!cur.Split(' ').Contains(o))
                    {
                        continue;
                    }
                    string next = SubstFree(cur, o, f);
                    acc = _d.Trans(acc, _d.Congruence("class", SubstFree(cur, o, "Z"), "Z", eq));
                    cur = next;
                }
                return (acc, cur);
            }

            // The premise holds over L \ w: (/) e. P (lean-pf), with P's binders renamed apart from everything.
            SyntaxTree ph = pr.Parse("wff", premHyp.Split(' '))!;
            string tv = pr.Render(ph.Children[0]), prem = pr.Render(ph.Children[1]);
            var pc = new PCtx { Ph = c };
            Proof holds = _d.Syl(_d.Jca(PropIn2o(pc, prem), Hyp(c, premHyp)!.Value), ApplyId("lean-pf", S(("A", prem), ("B", tv))));
            var avoidAll = new HashSet<string>($"{c} {prem}".Split(' ').Where(x => SetVars.Contains(x)));
            string prem1 = RenameApart(prem, avoidAll);
            if (prem1 != prem)
            {
                holds = pr.Apply("eleqtrd", S(("ph", c), ("A", "(/)"), ("B", prem), ("C", prem1)), holds, AlphaIn(c, prem, prem1));
            }

            // Instantiate the premise's quantifiers at zs, one by one.
            string cur = prem1;
            foreach (var (z, zdom) in zs)
            {
                SyntaxTree cn = pr.Parse("class", cur.Split(' '))!;
                if (cn.Rule.Label != "cif" || cn.Children[0].Rule.Label != "wral")
                {
                    throw new Refused($"lean-least-fr: the premise {cur} has fewer binders than R ({zs.Count})");
                }
                SyntaxTree ral = cn.Children[0];
                string x = pr.Render(ral.Children[1]), dom = pr.Render(ral.Children[2]), body = pr.Render(ral.Children[0]);
                string all = pr.Render(ral);
                Proof allH = pr.Apply("mpbid", S(("ph", c), ("ps", $"(/) e. {cur}"), ("ch", all)), holds, _d.Lift(c, ApplyId("lean-prop", S(("ph", all)))));
                // z e. dom: R's domain for z, its outer fields rewritten to the tuple's, is the premise's (up to bound names).
                (Proof domEq, string domF) = ToFields(zdom);
                Proof zIn = pr.Apply("eleqtrd", S(("ph", c), ("A", z), ("B", zdom), ("C", domF)), Hyp(c, $"{z} e. {zdom}")!.Value, domEq);
                if (domF != dom)
                {
                    zIn = pr.Apply("eleqtrd", S(("ph", c), ("A", z), ("B", domF), ("C", dom)), zIn, AlphaIn(c, domF, dom));
                }
                string bodyZ = SubstFree(body, x, z);
                Proof rsp = pr.Apply("rspcv", S(("x", x), ("A", z), ("B", dom), ("ph", body), ("ps", bodyZ)), SubstEq("wff", body, x, z));
                Proof bodyH = pr.Apply("mpd", S(("ph", c), ("ps", all), ("ch", bodyZ)), allH, _d.Syl(zIn, rsp));
                if (!bodyZ.StartsWith("(/) e. ", StringComparison.Ordinal))
                {
                    throw new Refused($"lean-least-fr: the premise's body isn't a proposition held: {bodyZ}");
                }
                cur = bodyZ[7..];
                holds = bodyH;
            }

            // The leaf: the family at the index, if ( idx e. ( L \ w ) , 1o , (/) ).
            if (BetaHead(pc, cur) is not (Proof eqB, string ifB) || pr.Parse("class", ifB.Split(' ')) is not SyntaxTree { Rule.Label: "cif" } fn)
            {
                throw new Refused($"lean-least-fr: the premise's leaf doesn't unfold to a proposition: {cur}");
            }
            string inB = pr.Render(fn.Children[0]);
            Proof inH = pr.Apply("mpbid", S(("ph", c), ("ps", $"(/) e. {ifB}"), ("ch", inB)),
                pr.Apply("eleqtrd", S(("ph", c), ("A", "(/)"), ("B", cur), ("C", ifB)), holds, eqB), _d.Lift(c, ApplyId("lean-prop", S(("ph", inB)))));
            SyntaxTree inn = pr.Parse("wff", inB.Split(' '))!;
            string idxP = pr.Render(inn.Children[0]), setP = pr.Render(inn.Children[1]);
            if (setP != lw)
            {
                inH = pr.Apply("eleqtrd", S(("ph", c), ("A", idxP), ("B", setP), ("C", lw)), inH, AlphaIn(c, setP, lw));
            }
            // s1 = idx ( o , zs ) = idx ( f , zs ), the premise's index.
            (Proof idxEq, string idxF) = ToFields(idx);
            Proof sEq = _d.Trans(sIdx, idxEq);
            if (idxF != idxP)
            {
                sEq = _d.Trans(sEq, AlphaIn(c, idxF, idxP));
            }
            return pr.Apply("eqeltrd", S(("ph", c), ("A", s1), ("B", idxP), ("C", lw)), sEq, inH);
        }

        // R's binders apart from the context, which mentions R itself (in H and s1 R tuple): rexlimdva wants them out.
        string relW = RenameApart(rel, new HashSet<string>(ctx.Split(' ').Where(x => SetVars.Contains(x))));
        Proof inRelW = pr.Apply("eleqtrd", S(("ph", ctx), ("A", pair), ("B", rel), ("C", relW)), inRel, AlphaIn(ctx, rel, relW));
        Proof walked = Walk(ctx, relW);
        return pr.Apply("mpd", S(("ph", ctx), ("ps", $"{pair} e. {relW}"), ("ch", goal)), inRelW, walked);
    }
}
