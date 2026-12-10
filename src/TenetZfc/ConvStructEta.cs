using TenetZfc.Metamath;
using Proof = (System.Collections.Generic.List<string> Proof, TenetZfc.Metamath.Expr Proves);

namespace TenetZfc;

/// <summary>
/// η for structures in the conversion (tasks2.md, item 7): S.mk params ( x.1 ) … ( x.n ) against x, as Lean's kernel
/// has it (BitVec.ofFin ( BitVec.toFin x ) is x). In the model a member X of a structure's set is its constructor's
/// tuple over some fields (the set is unions of that singleton), so the constructor at X's fields is X: lean-eta-S.
/// The constructor's arguments need only convert to x's projections, field by field.
/// </summary>
public sealed partial class Model
{
    /// <summary>
    /// lean-eta-S: |- ( ( ( U e. lean.-tower /\ A e. D1 ) … /\ X e. ⟦S A …⟧ ) -> ( … ( S.mk ` A ) … ` field_i ( X ) … ) = X ),
    /// by eliun down the structure's set to X = its tuple (elsni), where both sides are that tuple.
    /// </summary>
    private string StructEtaLemma(ConstInfo ind)
    {
        string label = $"lean-eta-{LabelOf(ind.Name)}";
        if (Has(label))
        {
            return label;
        }
        Define(ind.Name);
        ConstInfo ctor = env.Find(ind.Ctors[0])!;
        string itok = Token(ind.Name)!, ctok = Token(ctor.Name)!;
        int np = ind.NumParams, nf = ctor.NumFields;
        var ps = ClassVars.Take(np).ToList();
        string x = ClassVars[np];
        List<string> pdoms = Domains(itok, ps, np);
        string iapp = ps.Aggregate($"( {itok} ` U )", (acc, a) => $"( {acc} ` {a} )");
        string small = Conj(new[] { UHyp }.Concat(ps.Select((a, k) => $"{a} e. {pdoms[k]}")).Append($"{x} e. {iapp}"));
        (Proof eqT, _, _) = Unfold(small, itok, ps, (k, dom) => Hyp(small, $"{ps[k]} e. {dom}") ?? throw new Refused($"no hypothesis {ps[k]} e. {dom}"));
        string set = Rhs(eqT);
        Proof xIn = pr.Apply("eleqtrd", S(("ph", small), ("A", x), ("B", iapp), ("C", set)), Hyp(small, $"{x} e. {iapp}")!.Value, eqT);
        if (pr.Parse("class", set.Split(' '))!.Rule.Label == "cif")
        {
            throw new Refused($"{ind.Name} is a proposition: no η");
        }
        var fieldOf = Enumerable.Range(0, nf).Select(j => Field($"( 2nd ` {x} )", j)).ToList();
        // The constructor at X's fields, unfolded: each field is in its type by lean-proj-S-j.
        (Proof eqC, _, _) = Unfold(small, ctok, ps.Concat(fieldOf).ToList(), (k, dom) =>
        {
            if (k < np)
            {
                return Hyp(small, $"{ps[k]} e. {dom}") ?? throw new Refused($"no hypothesis {ps[k]} e. {dom}");
            }
            Proof pj = ApplyId(ProjLemma(ind, k - np), new Dictionary<string, string>());
            (string ante, string concl) = _d.Split(pj.Proves);
            string want = $"{fieldOf[k - np]} e. ";
            if (ante != small || !concl.StartsWith(want, StringComparison.Ordinal))
            {
                throw new Refused($"lean-proj-{LabelOf(ind.Name)}-{k - np} reads {concl}");
            }
            string have = concl[want.Length..];
            return have == dom ? pj
                : pr.Apply("eleqtrd", S(("ph", small), ("A", fieldOf[k - np]), ("B", have), ("C", dom)), pj, AlphaIn(small, have, dom));
        });
        string tup = Rhs(eqC);
        string goal = $"{tup} = {x}";
        // ( ctx -> ( X e. node -> goal ) ), down the unions to the singleton, as ProjLemma.
        Proof Descend(string ctx, string node)
        {
            SyntaxTree n = pr.Parse("class", node.Split(' '))!;
            if (n.Rule.Label == "ciun")
            {
                string a = pr.Render(n.Children[0]), dom = pr.Render(n.Children[1]), body = pr.Render(n.Children[2]);
                if (ctx.Split(' ').Contains(a) || goal.Split(' ').Contains(a))
                {
                    string a2 = FreshFor(ctx, node, goal);
                    string node2 = $"U_ {a2} e. {dom} {SubstFree(body, a, a2)}";
                    Proof bi = pr.Apply("eleq2d", S(("ph", ctx), ("A", node), ("B", node2), ("C", x)), AlphaIn(ctx, node, node2));
                    return pr.Apply("sylbid", S(("ph", ctx), ("ps", $"{x} e. {node}"), ("ch", $"{x} e. {node2}"), ("th", goal)), bi, Descend(ctx, node2));
                }
                string ctx2 = $"( {ctx} /\\ {a} e. {dom} )";
                Proof inner = Descend(ctx2, body);
                Proof lim = pr.Apply("rexlimdva", S(("ph", ctx), ("x", a), ("A", dom), ("ps", $"{x} e. {body}"), ("ch", goal)), inner);
                return pr.Apply("biimtrid", S(("ph", $"{x} e. {node}"), ("ps", $"E. {a} e. {dom} {x} e. {body}"), ("ch", ctx), ("th", goal)),
                    pr.Apply("eliun", S(("A", x), ("x", a), ("B", dom), ("C", body))), lim);
            }
            if (n.Rule.Label != "csn")
            {
                throw new Refused($"{ind.Name}'s set isn't unions of a singleton: {node}");
            }
            string tuple = pr.Render(n.Children[0]);
            string ctx3 = $"( {ctx} /\\ {x} e. {node} )";
            Proof isTuple = _d.Syl(Hyp(ctx3, $"{x} e. {node}")!.Value, pr.Apply("elsni", S(("A", x), ("B", tuple))));
            // The constructor's tuple at X's fields, with X its tuple: the simplifier reads the fields back.
            Proof cong = _d.Congruence("class", Subst(tup, x, "Z"), "Z", isTuple);
            Proof cur = Simp(ctx3, Rhs(cong)) is Proof sp ? _d.Trans(cong, sp) : cong;
            if (Rhs(cur) != tuple)
            {
                throw new Refused($"{ind.Name}'s constructor at a member's fields came out as {Rhs(cur)}, not {tuple}");
            }
            Proof done = _d.Trans(cur, _d.Symm(isTuple));
            return pr.Apply("ex", S(("ph", ctx), ("ps", $"{x} e. {node}"), ("ch", goal)), done);
        }
        Proof r0 = pr.Apply("mpd", S(("ph", small), ("ps", $"{x} e. {set}"), ("ch", goal)), xIn, Descend(small, set));
        EmitLemma(label, $"η for the structure {ind.Name}: its constructor at a member's fields is the member.", _d.Trans(eqC, r0));
        return label;
    }

    /// <summary>( ph -> ⟦a⟧ = ⟦b⟧ ) for a a structure's constructor applied and b of that structure, when a's fields
    /// convert to b's projections; null when a isn't such an application or they don't.</summary>
    private Proof? StructEta(PCtx c, Expr a, Expr b)
    {
        if (Ops.Spine(a, out List<Expr> args) is not Const k || env.Find(k.Name) is not { Kind: ConstKind.Constructor, Induct: Name iname } ctor
            || env.Find(iname) is not { Kind: ConstKind.Inductive, IsRec: false, NumIndices: 0, Ctors.Length: 1 } ind || IsProposition(ind))
        {
            return null;
        }
        int np = ind.NumParams, nf = ctor.NumFields;
        if (nf == 0 || args.Count != np + nf || (Ops.Spine(b, out _) is Const kb && ReferenceEquals(kb.Name, k.Name)))
        {
            return null;
        }
        try
        {
            if (IsProofIn(c, b))
            {
                return null;
            }
            string ta = TrIn(c, a), tb = TrIn(c, b);
            string head = TrIn(c, args.Take(np).Aggregate((Expr)k, (f, x) => t.App(f, x)));
            var fts = args.Skip(np).Select(f => TrIn(c, f)).ToList();
            string AppOf(IEnumerable<string> fs) => fs.Aggregate(head, (acc, f) => $"( {acc} ` {f} )");
            if (AppOf(fts) != ta)
            {
                return null;
            }
            // Each field against b's projection.
            Proof cur = _d.Refl(c.Ph, ta);
            for (int j = 0; j < nf; j++)
            {
                Proof ej = Conv(c, args[np + j], t.Proj(ind.Name, j, b));
                if (Lhs(ej) != fts[j])
                {
                    return null;
                }
                if (Rhs(ej) != fts[j])
                {
                    string pattern = AppOf(fts.Select((f, i) => i == j ? "Z" : f));
                    cur = _d.Trans(cur, _d.Congruence("class", pattern, "Z", ej));
                    fts[j] = Rhs(ej);
                }
            }
            // The constructor at b's projections is b (lean-eta-S), b being in the structure at a's parameters.
            Expr sTy = args.Take(np).Aggregate(t.Const(ind.Name, k.Levels), (f, x) => t.App(f, x));
            var largs = new List<(string, Expr, Expr)>();
            List<Expr> ps = args.Take(np).ToList();
            List<Expr> doms = PiDomains(ind.Type, ps);
            for (int i = 0; i < np; i++)
            {
                largs.Add((ClassVars[i], ps[i], doms[i]));
            }
            largs.Add((ClassVars[np], b, sTy));
            Proof eta = InstLemma(c, StructEtaLemma(ind), largs);
            if (Rhs(cur) != Lhs(eta))
            {
                // A proof field: the translation writes (/), lean-eta-S its projection (EraseProofFields).
                Proof er = EraseProofFields(c, ind, nf, b, largs, Lhs(eta));
                if (Rhs(er) != Lhs(eta))
                {
                    eta = _d.Trans(_d.Symm(er), eta);
                }
            }
            if (Rhs(cur) != Lhs(eta))
            {
                cur = _d.Trans(cur, AlphaIn(c.Ph, Rhs(cur), Lhs(eta)));
            }
            Proof r = _d.Trans(cur, eta);
            return Rhs(r) == tb ? r : _d.Trans(r, AlphaIn(c.Ph, Rhs(r), tb));
        }
        catch (Refused e)
        {
            Debug($"StructEta: {e.Message}");
            return null;
        }
    }
}
