using TenetZfc.Metamath;
using Proof = (System.Collections.Generic.List<string> Proof, TenetZfc.Metamath.Expr Proves);

namespace TenetZfc;

/// <summary>
/// The conversion steps of the theorem translator beyond beta and delta (docs/milestone3.md): iota (a recursor at a
/// constructor, by the constructor's computation rule), projections (a field of a constructor's tuple, by op1st and
/// op2nd), Nat literals (as Nat.zero and Nat.succ, through set.mm's isomorphism of ω and NN0), and cumulativity (a
/// motive into one level of the tower is a motive into the whole tower, as a recursor's motive is typed).
/// </summary>
public sealed partial class Model
{
    /// <summary>Weak head normal form on the Lean side only: beta, delta, zeta, iota (Nat literals too) and projections.</summary>
    private Expr LeanWhnf(Expr e)
    {
        for (int fuel = 0; fuel < 10_000; fuel++)
        {
            e = _typing.Whnf(e);
            Expr head = Ops.Spine(e, out List<Expr> args);
            if (head is Const k && env.Find(k.Name) is { Kind: ConstKind.Recursor } rci && args.Count > rci.MajorIdx)
            {
                Expr maj = LeanWhnf(args[rci.MajorIdx]);
                if (maj is NatLit lit)
                {
                    maj = lit.Value == 0 ? t.Const(t.Of("Nat.zero"), []) : t.App(t.Const(t.Of("Nat.succ"), []), t.Nat(lit.Value - 1));
                }
                if (Ops.Spine(maj, out List<Expr> margs) is Const ck && rci.Rules.FirstOrDefault(r => ReferenceEquals(r.Ctor, ck.Name)) is RecRule rule)
                {
                    ConstInfo cci = env.Find(ck.Name)!;
                    int nrec = rci.NumParams + rci.NumMotives + rci.NumMinors;
                    var inst = args.Take(nrec).Concat(margs.Skip(cci.NumParams)).ToList();
                    Expr rhs = _ops.InstantiateLevels(rule.Rhs, rci.LevelParams, k.Levels);
                    for (int i = 0; i < inst.Count && rhs is Binder { IsPi: false } lam; i++)
                    {
                        rhs = lam.Body;
                    }
                    e = t.MkApp(_ops.InstantiateRev(rhs, inst), args.Skip(rci.MajorIdx + 1));
                    continue;
                }
            }
            if (head is Const qk && args.Count >= 6 && BaseName(qk.Name) == "Quot.lift" && env.Find(qk.Name) is { Kind: ConstKind.Quot }
                && Ops.Spine(LeanWhnf(args[5]), out List<Expr> qargs) is Const qmk && BaseName(qmk.Name) == "Quot.mk" && qargs.Count == 3)
            {
                e = t.MkApp(t.App(args[3], qargs[2]), args.Skip(6));   // the quotient's computation rule
                continue;
            }
            if (head is Proj pj && Ops.Spine(LeanWhnf(pj.Struct), out List<Expr> sargs) is Const sk && env.Find(sk.Name) is { Kind: ConstKind.Constructor } sci)
            {
                e = t.MkApp(sargs[sci.NumParams + pj.Idx], args);
                continue;
            }
            return e;
        }
        throw new Refused("Lean-side normalization ran out of fuel");
    }

    /// <summary>Weak head normal form by the conversion steps, with ( ph -> ⟦e⟧ = ⟦e'⟧ ).</summary>
    private (Expr, Proof) WhnfFull(PCtx c, Expr e) => WhnfFull(c, e, out _);

    /// <summary>
    /// As above; stuck says a step met a literal too large to unfold (LiteralStuck), where the normal form so far is
    /// returned: still ( ph -> ⟦e⟧ = ⟦e'⟧ ), as Lean's kernel leaves a term it can't reduce further.
    /// </summary>
    private (Expr, Proof) WhnfFull(PCtx c, Expr e, out bool stuck)
    {
        using var prof = Prof.Time("WhnfFull");
        stuck = false;
        Proof cur = _d.Refl(c.Ph, TrIn(c, e));
        for (int i = 0; i < 2000; i++)
        {
            (Expr, Proof)? r;
            try
            {
                r = ConvStep(c, e);
            }
            catch (LiteralStuck ls)
            {
                Debug($"WhnfFull: stuck ({ls.Message})");
                stuck = true;
                return (e, cur);
            }
            if (r is not (Expr next, Proof step))
            {
                return (e, cur);
            }
            cur = _d.Trans(cur, step);
            e = next;
        }
        throw new Refused("weak head normalization ran out of fuel");
    }

    /// <summary>( ph -> ⟦head a0 … an⟧ = the same with argument i rewritten by ( ph -> ⟦ai⟧ = X ) ).</summary>
    private Proof ArgCong(PCtx c, Expr head, List<Expr> args, int i, Proof eq)
    {
        Proof cur = _d.Refl(c.Ph, TrIn(c, head));
        for (int k = 0; k < args.Count; k++)
        {
            string a = TrIn(c, args[k]);
            cur = k == i
                ? pr.Apply("fveq12d", S(("ph", c.Ph), ("F", Lhs(cur)), ("G", Rhs(cur)), ("A", a), ("B", Rhs(eq))), cur, eq)
                : pr.Apply("fveq1d", S(("ph", c.Ph), ("A", a), ("F", Lhs(cur)), ("G", Rhs(cur))), cur);
        }
        return cur;
    }

    /// <summary>A recursor at a constructor: the constructor's computation rule (lean-iota-c).</summary>
    private (Expr, Proof)? IotaStep(PCtx c, Expr e, Const head, ConstInfo rci, List<Expr> args)
    {
        int mi = rci.MajorIdx;
        (Expr maj, Proof pm) = WhnfFull(c, args[mi], out bool stuck);
        if (stuck && StructExpand(c, rci, args[mi]) is (Expr expandedArg, Proof pa))
        {
            // The major premise doesn't reduce to a constructor here (Poly.cancel's result, whose fuel is a literal
            // above 10), but the recursor is a structure's: η on the term as written, so its fields are the
            // projections of that term, as the other side of the conversion has them.
            Debug("IotaStep: η on the unreduced major premise");
            (maj, pm) = (expandedArg, pa);
        }
        if (maj is NatLit lit)
        {
            // Nat.rec at a literal above 10 (a fuel argument, as Poly.cancel's): the literal is Nat.succ of the one
            // before it by the Nat bridge, one step, so the recursion goes only as deep as it is used.
            (Expr ctorForm, Proof pl) = LitToCtor(c, lit.Value, allowBig: $"{head.Name}" == "Nat.rec");
            (maj, pm) = (ctorForm, _d.Trans(pm, pl));
        }
        if (maj is StrLit slit)
        {
            (Expr ctorForm, Proof pl) = StrToCtor(c, slit);
            (Expr whnf, Proof pw) = WhnfFull(c, ctorForm);
            (maj, pm) = (whnf, _d.Trans(_d.Trans(pm, pl), pw));
        }
        if ((Ops.Spine(maj, out _) is not Const ck0 || env.Find(ck0.Name) is not { Kind: ConstKind.Constructor })
            && StructExpand(c, rci, maj) is (Expr expanded, Proof pe))
        {
            // η for structures in iota, as Lean's kernel: the major premise as its constructor at its projections.
            (maj, pm) = (expanded, _d.Trans(pm, pe));
        }
        if (Ops.Spine(maj, out List<Expr> margs) is not Const ck || env.Find(ck.Name) is not { Kind: ConstKind.Constructor } cci)
        {
            return KStep(c, head, rci, args);
        }
        ConstInfo ind = env.Find(cci.Induct!)!;
        int np = ind.NumParams, nrec = np + rci.NumMotives + rci.NumMinors;
        // A recursor on a least fixed point (Acc.rec) takes the constructor's indices: its rule (LeastIota) states them
        // over the fields, and the major premise's type says the arguments' are those (up to the translation).
        if (ind.NumIndices > 0 && !_leastRecursors.Contains(Token(rci.Name) ?? ""))
        {
            throw new Refused($"iota for the indexed type {ind.Name} isn't supported yet");
        }
        if (ind.NumIndices > 0 && Rhs(pm) == "(/)")
        {
            // The major premise is a proof (Acc.intro x h), translated as (/), where the rule (LeastIota) states the
            // constructor's application. That application is (/) by the constructor's equation, so the two are equal.
            Define(ind.Name);
            var ctexts = margs.Select(a => TrIn(c, a)).ToList();
            List<Expr> cdoms = PiDomains(cci.Type, margs);
            (Proof eqV, _, _) = Unfold(c.Ph, Token(ck.Name)!, ctexts, (i, dom) => Check(c, margs[i], cdoms[i], dom));
            if (Rhs(eqV) == "(/)")
            {
                pm = _d.Trans(pm, _d.Symm(eqV));
            }
        }
        Proof e1 = ArgCong(c, head, args, mi, pm);
        var fields = margs.Skip(np).ToList();
        var largs = new List<(string, Expr, Expr)>();
        List<Expr> recDoms = PiDomains(rci.Type, args.Take(nrec).ToList());
        for (int i = 0; i < nrec; i++)
        {
            largs.Add((ClassVarAt(i), args[i], recDoms[i]));
        }
        List<Expr> fieldDoms = PiDomains(cci.Type, margs);
        for (int k = 0; k < fields.Count; k++)
        {
            largs.Add((ClassVarAt(nrec + k), fields[k], fieldDoms[np + k]));
        }
        Proof iota = InstLemma(c, IotaLemma(ck.Name), largs);
        Proof e2 = AppCong(c, iota, args.Skip(mi + 1));
        Proof joined = _d.Trans(_d.Trans(e1, AlphaIn(c.Ph, Rhs(e1), Lhs(e2))), e2);
        // Lean's side: the rule's right-hand side, its binders instantiated.
        RecRule rule = rci.Rules.FirstOrDefault(r => ReferenceEquals(r.Ctor, ck.Name)) ?? throw new Refused($"no computation rule for {ck.Name}");
        Expr rhs = _ops.InstantiateLevels(rule.Rhs, rci.LevelParams, head.Levels);
        var inst = args.Take(nrec).Concat(fields).ToList();
        int strip = 0;
        while (strip < inst.Count && rhs is Binder { IsPi: false } lam)
        {
            rhs = lam.Body;
            strip++;
        }
        if (strip != inst.Count)
        {
            throw new Refused($"{ck.Name}'s computation rule has fewer binders than arguments");
        }
        Expr reduct = t.MkApp(_ops.InstantiateRev(rhs, inst), args.Skip(mi + 1));
        return (reduct, Reconcile(c, joined, reduct));
    }

    /// <summary>
    /// A member of a structure (not in Prop) as its constructor at its projections, with ( ph -> ⟦x⟧ = ⟦S.mk … x.i …⟧ )
    /// by lean-eta-S (ConvStructEta.cs); null when the recursor isn't a structure's or the lemma doesn't apply.
    /// </summary>
    private (Expr, Proof)? StructExpand(PCtx c, ConstInfo rci, Expr x)
    {
        if (rci.Name is not StrName { Value: "rec" } rn || rci.Rules.Length != 1
            || env.Find(rn.Prefix) is not { Kind: ConstKind.Inductive, IsRec: false, NumIndices: 0, Ctors.Length: 1 } ind || IsProposition(ind))
        {
            return null;
        }
        try
        {
            Expr sTy = _typing.Whnf(InferIn(c, x));
            if (Ops.Spine(sTy, out List<Expr> ps) is not Const sc || !ReferenceEquals(env.Find(sc.Name), ind) || ps.Count != ind.NumParams)
            {
                return null;
            }
            ConstInfo ctor = env.Find(ind.Ctors[0])!;
            Expr app = t.MkApp(t.MkApp(t.Const(ctor.Name, sc.Levels), ps), Enumerable.Range(0, ctor.NumFields).Select(i => t.Proj(ind.Name, i, x)));
            var largs = new List<(string, Expr, Expr)>();
            List<Expr> doms = PiDomains(ind.Type, ps);
            for (int i = 0; i < ps.Count; i++)
            {
                largs.Add((ClassVars[i], ps[i], doms[i]));
            }
            largs.Add((ClassVars[ps.Count], x, sTy));
            Proof eta = _d.Symm(InstLemma(c, StructEtaLemma(ind), largs));   // ( ph -> ⟦x⟧ = mk at the fields )
            string want = TrIn(c, app);
            if (Rhs(eta) != want)
            {
                eta = _d.Trans(eta, EraseProofFields(c, ind, ctor.NumFields, x, largs, Rhs(eta)));
            }
            return (app, Rhs(eta) == want ? eta : _d.Trans(eta, AlphaIn(c.Ph, Rhs(eta), want)));
        }
        catch (Refused e)
        {
            Debug($"StructExpand: {e.Message}");
            return null;
        }
    }

    /// <summary>
    /// ( ph -> text = text' ), text' being text with each proof field of the structure member x, written as its
    /// projection ( 1st ` ( 2nd ` … x ) ) by lean-eta-S and lean-proj-S-j, replaced by (/): the field is in its
    /// proposition (lean-proj-S-j), and a member of a proposition is (/) (lean-pf0). The translation of a proof is
    /// (/), so this is what joins lean-eta-S to the translation of S.mk at x's projections (Subtype, Fin).
    /// </summary>
    private Proof EraseProofFields(PCtx c, ConstInfo ind, int nf, Expr x, List<(string, Expr, Expr)> largs, string text)
    {
        Proof cur = _d.Refl(c.Ph, text);
        for (int j = 0; j < nf; j++)
        {
            if (TrIn(c, t.Proj(ind.Name, j, x)) != "(/)")
            {
                continue;
            }
            Proof pj = InstLemma(c, ProjLemma(ind, j), largs);
            (_, string concl) = _d.Split(pj.Proves);
            SyntaxTree n = pr.Parse("wff", concl.Split(' '))!;
            if (n.Rule.Label != "wcel")
            {
                continue;
            }
            string f = pr.Render(n.Children[0]), ty = pr.Render(n.Children[1]), now = Rhs(cur);
            if (f == "(/)" || !now.Contains(f, StringComparison.Ordinal))
            {
                continue;
            }
            EnsurePf0();
            Proof isProp;
            try
            {
                isProp = UnivMem(c, ty, "2o");
            }
            catch (Refused)
            {
                // The field's proposition is a predicate parameter at an earlier field (Subtype's p at val).
                if (PropAtField(c, ind, j, largs, ty) is not Proof alt)
                {
                    throw;
                }
                isProp = alt;
            }
            Proof is0 = _d.Syl(_d.Jca(isProp, pj), pr.Apply("lean-pf0", S(("A", ty), ("B", f))));
            cur = _d.Trans(cur, _d.Congruence("class", now.Replace(f, "Z", StringComparison.Ordinal), "Z", is0));
        }
        return cur;
    }

    /// <summary>
    /// ( ph -> ( P ` F ) e. 2o ) for a proof field's type that is a parameter P of the structure, a predicate in
    /// ( 2o ^m D ), at an earlier field F, which is in D by lean-proj-S-k; null when the type isn't of that shape.
    /// </summary>
    private Proof? PropAtField(PCtx c, ConstInfo ind, int j, List<(string, Expr, Expr)> largs, string ty)
    {
        SyntaxTree n = pr.Parse("class", ty.Split(' '))!;
        if (n.Rule.Label != "cfv")
        {
            return null;
        }
        string arg = pr.Render(n.Children[0]), fn = pr.Render(n.Children[1]);
        const string pre = "( 2o ^m ";
        foreach ((_, Expr pe, _) in largs)
        {
            // The parameter may be a λ whose bound variable is written differently in the field's type.
            string pfn = TrIn(c, pe);
            Proof? same = null;
            if (pfn != fn)
            {
                if (pfn.Length != fn.Length)
                {
                    continue;
                }
                try
                {
                    same = AlphaIn(c.Ph, pfn, fn);
                }
                catch (Refused)
                {
                    continue;
                }
            }
            Typed m = MemOf(c, pe);
            if (!m.Ty.StartsWith(pre, StringComparison.Ordinal))
            {
                return null;
            }
            string dom = m.Ty[pre.Length..^2];
            for (int k = 0; k < j; k++)
            {
                Proof pk = InstLemma(c, ProjLemma(ind, k), largs);
                (_, string ck) = _d.Split(pk.Proves);
                if (ck != $"{arg} e. {dom}")
                {
                    continue;
                }
                Proof isF = _d.Syl(m.P, pr.Apply("elmapi", S(("A", pfn), ("B", "2o"), ("C", dom))));
                Proof at = pr.Apply("ffvelcdmd", S(("ph", c.Ph), ("F", pfn), ("A", dom), ("B", "2o"), ("C", arg)), isF, pk);
                if (same is null)
                {
                    return at;
                }
                Proof fv = pr.Apply("fveq1d", S(("ph", c.Ph), ("F", pfn), ("G", fn), ("A", arg)), same.Value);
                return pr.Apply("eqeltrrd", S(("ph", c.Ph), ("A", $"( {pfn} ` {arg} )"), ("B", $"( {fn} ` {arg} )"), ("C", "2o")), fv, at);
            }
        }
        return null;
    }

    /// <summary>
    /// Lean's K: the recursor of a proposition with one constructor and no fields (Eq, HEq, True) into data, on a
    /// major premise that isn't a constructor (a variable h : a = a, in cast and eq_of_heq), is its minor premise.
    /// In the model that recursor is defined as its minor premise at any major premise, so this is its definition.
    /// </summary>
    private (Expr, Proof)? KStep(PCtx c, Const head, ConstInfo rci, List<Expr> args)
    {
        if (rci.Name is not StrName { Value: "rec" } rn
            || env.Find(rn.Prefix) is not { Kind: ConstKind.Inductive, IsRec: false, Ctors.Length: 1 } ind
            || !IsProposition(ind) || env.Find(ind.Ctors[0]) is not { NumFields: 0 } || rci.NumMinors != 1)
        {
            return null;
        }
        try
        {
            Define(ind.Name);
            string rtok = Token(rci.Name)!;
            int mi = rci.MajorIdx;
            var upTo = args.Take(mi + 1).ToList();
            string lhsText = TrIn(c, t.MkApp(head, upTo));
            if (_intoPropOnly.Contains(rtok) || lhsText == "(/)")
            {
                return null;
            }
            var texts = upTo.Select(a => TrIn(c, a)).ToList();
            List<Expr> doms = PiDomains(rci.Type, upTo);
            (Proof eqV, _, _) = Unfold(c.Ph, rtok, texts, (i, dom) => Check(c, upTo[i], doms[i], dom));
            Proof start = Lhs(eqV) == lhsText ? eqV : _d.Trans(AlphaIn(c.Ph, lhsText, Lhs(eqV)), eqV);
            Proof all = AppCong(c, start, args.Skip(mi + 1));
            Expr reduct = t.MkApp(args[ind.NumParams + rci.NumMotives], args.Skip(mi + 1));
            return (reduct, Reconcile(c, all, reduct));
        }
        catch (Refused e)
        {
            Debug($"KStep: {e.Message}");
            return null;
        }
    }

    /// <summary>A projection out of a constructor's tuple: the field, by the constructor's equation and the simplifier.</summary>
    private (Expr, Proof)? ProjStep(PCtx c, Proj p, List<Expr> args)
    {
        (Expr s, Proof ps) = WhnfFull(c, p.Struct);
        if (Ops.Spine(s, out List<Expr> sargs) is not Const ck || env.Find(ck.Name) is not { Kind: ConstKind.Constructor } cci)
        {
            return null;
        }
        Define(ck.Name);
        string ctok = Token(ck.Name)!;
        List<Expr> doms = PiDomains(cci.Type, sargs);
        var texts = sargs.Select(a => TrIn(c, a)).ToList();
        (Proof eqV, _, _) = Unfold(c.Ph, ctok, texts, (i, dom) => Check(c, sargs[i], doms[i], dom));
        Proof sTuple = _d.Trans(_d.Trans(ps, AlphaIn(c.Ph, Rhs(ps), Lhs(eqV))), eqV);
        Proof cong = _d.Congruence("class", Field("( 2nd ` Z )", p.Idx), "Z", sTuple);
        Proof field = Simp(c.Ph, Rhs(cong)) is Proof sp ? _d.Trans(cong, sp) : cong;
        Proof all = AppCong(c, field, args);
        Expr reduct = t.MkApp(sargs[cci.NumParams + p.Idx], args);
        return (reduct, Reconcile(c, all, reduct));
    }

    // ---- Nat literals ---------------------------------------------------------------------------------------------

    private const string OfnumMap = "( rec ( ( y e. _V |-> ( y + 1 ) ) , 0 ) |` _om )";
    private const string LitMap = "( rec ( ( x e. _V |-> <. 1o , <. (/) , <. x , (/) >. >. >. ) , <. (/) , (/) >. ) |` _om )";

    /// <summary>|- OfnumMap : _om -1-1-onto-> ( ZZ>= ` 0 ), set.mm's isomorphism (om2uzf1oi).</summary>
    private Proof OfnumIso() => pr.Apply("om2uzf1oi", S(("C", "0"), ("G", OfnumMap), ("x", "y")), pr.Apply("0z", S()), pr.Apply("eqid", S(("A", OfnumMap))));

    /// <summary>|- ( lean.Nat.-ofnum ` N ) = ( `' OfnumMap ` N ).</summary>
    private Proof OfnumIs(string n) => pr.Apply("fveq1i", S(("F", "lean.Nat.-ofnum"), ("G", $"`' {OfnumMap}"), ("A", n)), Cite("df-lean.Nat.-ofnum"));

    /// <summary>|- N e. ( ZZ>= ` 0 ) for a numeral.</summary>
    private Proof NumeralUz(System.Numerics.BigInteger n) =>
        pr.Apply("eleqtri", S(("A", Decimal(n)), ("B", "NN0"), ("C", "( ZZ>= ` 0 )")), NumeralNn0(n), pr.Apply("nn0uz", S()));

    /// <summary>|- N e. NN0 for a numeral: a digit (0nn0 … 9nn0), or ; D d by deccl.</summary>
    private Proof NumeralNn0(System.Numerics.BigInteger n) => n <= 9
        ? pr.Apply($"{n}nn0", S())
        : pr.Apply("deccl", S(("A", Decimal(n / 10)), ("B", Decimal(n % 10))), NumeralNn0(n / 10), NumeralNn0(n % 10));

    /// <summary>|- ( `' OfnumMap ` N ) e. _om.</summary>
    private Proof OfnumOm(System.Numerics.BigInteger n)
    {
        Proof cnv = _d.Syl(pr.Apply("a1i", S(("ph", $"{OfnumMap} : _om -1-1-onto-> ( ZZ>= ` 0 )"), ("ps", "T.")), OfnumIso()), pr.Apply("f1ocnv", S(("F", OfnumMap), ("A", "_om"), ("B", "( ZZ>= ` 0 )"))));
        Proof f = _d.Syl(cnv, pr.Apply("f1of", S(("F", $"`' {OfnumMap}"), ("A", "( ZZ>= ` 0 )"), ("B", "_om"))));
        Proof fc = pr.Apply("mptru", S(("ph", $"`' {OfnumMap} : ( ZZ>= ` 0 ) --> _om")), f);
        Proof imp = pr.Apply("ffvelcdmi", S(("F", $"`' {OfnumMap}"), ("A", "( ZZ>= ` 0 )"), ("B", "_om"), ("C", Decimal(n))), fc);
        return pr.Apply("ax-mp", S(("ph", $"{Decimal(n)} e. ( ZZ>= ` 0 )"), ("ps", $"( `' {OfnumMap} ` {Decimal(n)} ) e. _om")), NumeralUz(n), imp);
    }

    /// <summary>|- ( `' OfnumMap ` N ) = O, with O = (/) for 0 and suc ( `' OfnumMap ` N-1 ) after.</summary>
    private (Proof, string) OfnumValue(int n)
    {
        Proof iso = OfnumIso();
        string g = OfnumMap;
        if (n == 0)
        {
            Proof g0 = pr.Apply("om2uz0i", S(("C", "0"), ("G", g), ("x", "y")), pr.Apply("0z", S()), pr.Apply("eqid", S(("A", g))));
            Proof imp = pr.Apply("f1ocnvfv", S(("F", g), ("A", "_om"), ("B", "( ZZ>= ` 0 )"), ("C", "(/)"), ("D", "0")));
            Proof both = pr.Apply("pm3.2i", S(("ph", $"{g} : _om -1-1-onto-> ( ZZ>= ` 0 )"), ("ps", "(/) e. _om")), iso, pr.Apply("peano1", S()));
            return (pr.Apply("ax-mp", S(("ph", $"( {g} ` (/) ) = 0"), ("ps", $"( `' {g} ` 0 ) = (/)")), g0, pr.Apply("ax-mp", S(("ph", $"( {g} : _om -1-1-onto-> ( ZZ>= ` 0 ) /\\ (/) e. _om )"), ("ps", $"( ( {g} ` (/) ) = 0 -> ( `' {g} ` 0 ) = (/) )")), both, imp)), "(/)");
        }
        string prev = Decimal(n - 1), cur = Decimal(n);
        string o = $"( `' {g} ` {prev} )";
        Proof oOm = OfnumOm(n - 1);
        // ( G ` suc o ) = ( ( G ` o ) + 1 ) = ( prev + 1 ) = cur.
        Proof sucEq = pr.Apply("ax-mp", S(("ph", $"{o} e. _om"), ("ps", $"( {g} ` suc {o} ) = ( ( {g} ` {o} ) + 1 )")), oOm,
            pr.Apply("om2uzsuci", S(("C", "0"), ("G", g), ("x", "y"), ("A", o)), pr.Apply("0z", S()), pr.Apply("eqid", S(("A", g)))));
        Proof back = pr.Apply("ax-mp", S(("ph", $"( {g} : _om -1-1-onto-> ( ZZ>= ` 0 ) /\\ {prev} e. ( ZZ>= ` 0 ) )"), ("ps", $"( {g} ` {o} ) = {prev}")),
            pr.Apply("pm3.2i", S(("ph", $"{g} : _om -1-1-onto-> ( ZZ>= ` 0 )"), ("ps", $"{prev} e. ( ZZ>= ` 0 )")), iso, NumeralUz(n - 1)),
            pr.Apply("f1ocnvfv2", S(("F", g), ("A", "_om"), ("B", "( ZZ>= ` 0 )"), ("C", prev))));
        Proof plus = pr.Apply("oveq1i", S(("A", $"( {g} ` {o} )"), ("B", prev), ("C", "1"), ("F", "+")), back);
        Proof step = pr.Apply($"{n - 1}p1e{(n == 10 ? "10" : n.ToString())}", S());
        Proof gsuc = pr.Apply("eqtri", S(("A", $"( {g} ` suc {o} )"), ("B", $"( ( {g} ` {o} ) + 1 )"), ("C", cur)), sucEq,
            pr.Apply("eqtri", S(("A", $"( ( {g} ` {o} ) + 1 )"), ("B", $"( {prev} + 1 )"), ("C", cur)), plus, step));
        Proof sucOm = pr.Apply("ax-mp", S(("ph", $"{o} e. _om"), ("ps", $"suc {o} e. _om")), oOm, pr.Apply("peano2", S(("A", o))));
        Proof both2 = pr.Apply("pm3.2i", S(("ph", $"{g} : _om -1-1-onto-> ( ZZ>= ` 0 )"), ("ps", $"suc {o} e. _om")), iso, sucOm);
        Proof imp2 = pr.Apply("f1ocnvfv", S(("F", g), ("A", "_om"), ("B", "( ZZ>= ` 0 )"), ("C", $"suc {o}"), ("D", cur)));
        Proof r = pr.Apply("ax-mp", S(("ph", $"( {g} ` suc {o} ) = {cur}"), ("ps", $"( `' {g} ` {cur} ) = suc {o}")), gsuc,
            pr.Apply("ax-mp", S(("ph", $"( {g} : _om -1-1-onto-> ( ZZ>= ` 0 ) /\\ suc {o} e. _om )"), ("ps", $"( ( {g} ` suc {o} ) = {cur} -> ( `' {g} ` {cur} ) = suc {o} )")), both2, imp2));
        return (r, $"suc {o}");
    }

    /// <summary>( ph -> ⟦n⟧ = ⟦Nat.zero⟧ ) or ( ph -> ⟦n⟧ = ⟦Nat.succ (n-1)⟧ ).</summary>
    private (Expr, Proof) LitToCtor(PCtx c, System.Numerics.BigInteger value, bool allowBig = false)
    {
        if (value > 10 && allowBig && !lowered && EnsureNatBridge() && pr.Database.Statements.ContainsKey("lean-nat-litsucc"))
        {
            // Past 10 the literal is the successor of the one before it by the Nat bridge (lean-nat-litsucc) and
            // set.mm's decimal arithmetic, not by walking the literal map.
            _arith ??= new DecimalArith(pr, pr.Database);
            string A = DecimalArith.Numeral(value - 1), C = DecimalArith.Numeral(value);
            Proof cf = pr.Apply("pm3.2i", S(("ph", $"{C} e. NN0"), ("ps", $"( {A} + 1 ) = {C}")), _arith.Nn0(value), _arith.Add(value - 1, 1));
            Proof hu = Hyp(c.Ph, UHyp) ?? throw new Refused($"no {UHyp}");
            Proof hyps = _d.Jca(_d.Jca(hu, _d.Lift(c.Ph, _arith.Nn0(value - 1))), _d.Lift(c.Ph, cf));
            Proof isSucc = _d.Symm(_d.Syl(hyps, pr.Apply("lean-nat-litsucc", S(("U", "U"), ("A", A), ("C", C)))));
            Expr form = t.App(t.Const(t.Of("Nat.succ"), []), t.Nat(value - 1));
            string want = TrIn(c, t.Nat(value)), to = TrIn(c, form);
            if (Lhs(isSucc) != want || Rhs(isSucc) != to)
            {
                throw new Refused("the bridge's literal isn't the model's");
            }
            return (form, isSucc);
        }
        int n = value <= 10 ? (int)value : throw new LiteralStuck("Nat literals above 10 aren't supported yet");
        Name zero = t.Of("Nat.zero"), succ = t.Of("Nat.succ");
        Define(zero);
        string lit = TrIn(c, t.Nat(value));
        // ⟦n⟧ = ( LitMap ` ( `' OfnumMap ` N ) )
        Proof l1 = pr.Apply("fveq1i", S(("F", "lean.Nat.-lit"), ("G", LitMap), ("A", $"( lean.Nat.-ofnum ` {Decimal(n)} )")), Cite("df-lean.Nat.-lit"));
        Proof l2 = pr.Apply("fveq2i", S(("F", LitMap), ("A", $"( lean.Nat.-ofnum ` {Decimal(n)} )"), ("B", $"( `' {OfnumMap} ` {Decimal(n)} )")), OfnumIs(Decimal(n)));
        (Proof ov, string o) = OfnumValue(n);
        Proof l3 = pr.Apply("fveq2i", S(("F", LitMap), ("A", $"( `' {OfnumMap} ` {Decimal(n)} )"), ("B", o)), ov);
        Proof toMap = pr.Apply("eqtri", S(("A", lit), ("B", $"( {LitMap} ` ( lean.Nat.-ofnum ` {Decimal(n)} ) )"), ("C", $"( {LitMap} ` {o} )")), l1,
            pr.Apply("eqtri", S(("A", $"( {LitMap} ` ( lean.Nat.-ofnum ` {Decimal(n)} ) )"), ("B", $"( {LitMap} ` ( `' {OfnumMap} ` {Decimal(n)} ) )"), ("C", $"( {LitMap} ` {o} )")), l2, l3));
        Proof lifted = _d.Lift(c.Ph, toMap);
        if (n == 0)
        {
            Proof z = pr.Apply("fr0g", S(("A", "<. (/) , (/) >."), ("B", "_V"), ("F", "( x e. _V |-> <. 1o , <. (/) , <. x , (/) >. >. >. )")));
            Proof zc = pr.Apply("ax-mp", S(("ph", "<. (/) , (/) >. e. _V"), ("ps", $"( {LitMap} ` (/) ) = <. (/) , (/) >.")), pr.Apply("opex", S(("A", "(/)"), ("B", "(/)"))), z);
            Proof toZero = _d.Trans(_d.Trans(lifted, _d.Lift(c.Ph, zc)), _d.Symm(DeltaEq(c.Ph, Token(zero)!)));
            return (t.Const(zero, []), toZero);
        }
        // ( LitMap ` suc o' ) = ( F ` ( LitMap ` o' ) ) = <. 1o , <. (/) , <. ( LitMap ` o' ) , (/) >. >. >.
        string o1 = o[4..];   // o = suc o'
        Proof frs = pr.Apply("ax-mp", S(("ph", $"{o1} e. _om"), ("ps", $"( {LitMap} ` suc {o1} ) = ( ( x e. _V |-> <. 1o , <. (/) , <. x , (/) >. >. >. ) ` ( {LitMap} ` {o1} ) )")),
            OfnumOm(n - 1), pr.Apply("frsuc", S(("A", "<. (/) , (/) >."), ("B", o1), ("F", "( x e. _V |-> <. 1o , <. (/) , <. x , (/) >. >. >. )"))));
        string inner = $"( {LitMap} ` {o1} )";
        string fmap = "( x e. _V |-> <. 1o , <. (/) , <. x , (/) >. >. >. )";
        Proof beta = Beta(c.Ph, pr.Apply("eqid", S(("A", fmap))), "x", "_V", "<. 1o , <. (/) , <. x , (/) >. >. >.", inner, Exists(c.Ph, inner), fmap);
        // ( LitMap ` o' ) is ⟦n-1⟧, back the same way.
        Expr prevLit = t.Nat(value - 1);
        string prevText = TrIn(c, prevLit);
        Proof q1 = pr.Apply("fveq1i", S(("F", "lean.Nat.-lit"), ("G", LitMap), ("A", $"( lean.Nat.-ofnum ` {Decimal(n - 1)} )")), Cite("df-lean.Nat.-lit"));
        Proof q2 = pr.Apply("fveq2i", S(("F", LitMap), ("A", $"( lean.Nat.-ofnum ` {Decimal(n - 1)} )"), ("B", o1)), OfnumIs(Decimal(n - 1)));
        Proof prevIs = pr.Apply("eqtri", S(("A", prevText), ("B", $"( {LitMap} ` ( lean.Nat.-ofnum ` {Decimal(n - 1)} ) )"), ("C", inner)), q1, q2);
        Proof tagIn = pr.Apply("eqtri", S(("A", $"( {LitMap} ` suc {o1} )"), ("B", $"( {fmap} ` {inner} )"), ("C", Rhs(beta))), frs, pr.Apply("mptru", S(("ph", $"( {fmap} ` {inner} ) = {Rhs(beta)}")), BetaT(fmap, inner)));
        Proof toTag = _d.Trans(lifted, _d.Lift(c.Ph, tagIn));
        // The tag over ( LitMap ` o' ) is the tag over ⟦n-1⟧, which is ⟦Nat.succ (n-1)⟧.
        Proof tagEq = _d.Congruence("class", "<. 1o , <. (/) , <. Z , (/) >. >. >.", "Z", _d.Lift(c.Ph, pr.Apply("eqcomi", S(("A", prevText), ("B", inner)), prevIs)));
        Expr ctorForm = t.App(t.Const(succ, []), prevLit);
        Define(succ);
        (Proof eqSucc, _, _) = Unfold(c.Ph, Token(succ)!, [prevText], (_, dom) => Check(c, prevLit, t.Const(t.Of("Nat"), []), dom));
        Proof r = _d.Trans(_d.Trans(toTag, tagEq), _d.Symm(eqSucc));
        return (ctorForm, r);
    }

    /// <summary>( T. -> ( F ` A ) = B[x := A] ) for F = ( x e. _V |-> B ).</summary>
    private Proof BetaT(string f, string a)
    {
        SyntaxTree m = pr.Parse("class", f.Split(' '))!;
        string x = pr.Render(m.Children[0]), body = pr.Render(m.Children[2]);
        return Beta("T.", pr.Apply("eqid", S(("A", f))), x, "_V", body, a, Exists("T.", a), f);
    }

    /// <summary>
    /// lean-litnat: |- ( ( U e. … /\ A e. _om ) -> ( LitMap ` A ) e. ⟦Nat⟧ ), by induction on ω (finds2): LitMap's value at
    /// (/) is ⟦Nat.zero⟧, and at suc j the tag over its value at j, which is ⟦Nat.succ⟧ of it. Every literal's numeral is
    /// a member of ω (OfnumOm), so this types literals of any size, where unfolding them one succ at a time can't.
    /// </summary>
    private void EnsureLitNat(string natText)
    {
        if (Has("lean-litnat"))
        {
            return;
        }
        Name zero = t.Of("Nat.zero"), succ = t.Of("Nat.succ");
        Define(zero);
        Define(succ);
        string ta = UHyp, k = "k", j = "j";
        string fmap = "( x e. _V |-> <. 1o , <. (/) , <. x , (/) >. >. >. )";
        string Phi(string at) => $"( {LitMap} ` {at} ) e. {natText}";
        Proof Sub(string to) => _d.Congruence("wff", Phi("Z"), "Z", pr.Apply("id", S(("ph", $"{k} = {to}"))));
        // The base: ( LitMap ` (/) ) = <. (/) , (/) >. = ⟦Nat.zero⟧.
        Proof z = pr.Apply("fr0g", S(("A", "<. (/) , (/) >."), ("B", "_V"), ("F", fmap)));
        Proof zc = pr.Apply("ax-mp", S(("ph", "<. (/) , (/) >. e. _V"), ("ps", $"( {LitMap} ` (/) ) = <. (/) , (/) >.")), pr.Apply("opex", S(("A", "(/)"), ("B", "(/)"))), z);
        var c0 = new PCtx { Ph = ta };
        Typed zIn = MemOf(c0, t.Const(zero, []));
        if (zIn.Ty != natText)
        {
            throw new Refused($"Nat.zero came out in {zIn.Ty}, not {natText}");
        }
        Proof toZero = _d.Trans(_d.Lift(ta, zc), _d.Symm(DeltaEq(ta, Token(zero)!)));
        Proof baseP = pr.Apply("eqeltrd", S(("ph", ta), ("A", $"( {LitMap} ` (/) )"), ("B", Rhs(toZero)), ("C", natText)), toZero, zIn.P);
        // The step: ( LitMap ` suc j ) = ( F ` ( LitMap ` j ) ) = tag = ( ( lean.Nat.succ ` U ) ` ( LitMap ` j ) ), in ⟦Nat⟧.
        string ctx3 = $"( ( {ta} /\\ {j} e. _om ) /\\ {Phi(j)} )";
        string inner = $"( {LitMap} ` {j} )";
        Proof jOm = Hyp(ctx3, $"{j} e. _om")!.Value;
        Proof frs = _d.Syl(jOm, pr.Apply("frsuc", S(("A", "<. (/) , (/) >."), ("B", j), ("F", fmap))));
        Proof beta = Beta(ctx3, pr.Apply("eqid", S(("A", fmap))), "x", "_V", "<. 1o , <. (/) , <. x , (/) >. >. >.", inner, Exists(ctx3, inner), fmap);
        Proof innerIn = Hyp(ctx3, Phi(j))!.Value;
        (Proof eqSucc, _, _) = Unfold(ctx3, Token(succ)!, [inner], (_, dom) => dom == natText ? innerIn : pr.Apply("eleqtrd", S(("ph", ctx3), ("A", inner), ("B", natText), ("C", dom)), innerIn, AlphaIn(ctx3, natText, dom)));
        if (Rhs(eqSucc) != Rhs(beta))
        {
            throw new Refused($"Nat.succ's value came out as {Rhs(eqSucc)}, not {Rhs(beta)}");
        }
        Proof sIn = ConstAppMem(new PCtx { Ph = ctx3 }, succ, [inner], natText);
        Proof toSucc = _d.Trans(_d.Trans(frs, beta), _d.Symm(eqSucc));
        Proof stepIn = pr.Apply("eqeltrd", S(("ph", ctx3), ("A", $"( {LitMap} ` suc {j} )"), ("B", Rhs(toSucc)), ("C", natText)), toSucc, sIn);
        Proof ex1 = pr.Apply("ex", S(("ph", $"( {ta} /\\ {j} e. _om )"), ("ps", Phi(j)), ("ch", Phi($"suc {j}"))), stepIn);
        Proof ex2 = pr.Apply("ex", S(("ph", ta), ("ps", $"{j} e. _om"), ("ch", $"( {Phi(j)} -> {Phi($"suc {j}")} )")), ex1);
        Proof stepP = pr.Apply("com12", S(("ph", ta), ("ps", $"{j} e. _om"), ("ch", $"( {Phi(j)} -> {Phi($"suc {j}")} )")), ex2);
        Proof every = pr.Apply("finds2", S(("x", k), ("y", j), ("ph", Phi(k)), ("ps", Phi("(/)")), ("ch", Phi(j)), ("th", Phi($"suc {j}")), ("ta", ta)),
            Sub("(/)"), Sub(j), Sub($"suc {j}"), baseP, stepP);
        Proof all = pr.Apply("ralrimiv", S(("ph", ta), ("x", k), ("A", "_om"), ("ps", Phi(k))),
            pr.Apply("com12", S(("ph", $"{k} e. _om"), ("ps", ta), ("ch", Phi(k))), every));
        // At a class A: rspcv.
        string ph0 = $"( {ta} /\\ A e. _om )";
        Proof allA = pr.Apply("adantr", S(("ph", ta), ("ps", $"A. {k} e. _om {Phi(k)}"), ("ch", "A e. _om")), all);
        Proof aOm = pr.Apply("simpr", S(("ph", ta), ("ps", "A e. _om")));
        Proof rsp = pr.Apply("rspcv", S(("x", k), ("A", "A"), ("B", "_om"), ("ph", Phi(k)), ("ps", Phi("A"))), Sub("A"));
        Proof r = pr.Apply("mpd", S(("ph", ph0), ("ps", $"A. {k} e. _om {Phi(k)}"), ("ch", Phi("A"))), allA, _d.Syl(aOm, rsp));
        EmitLemma("lean-litnat", "Every value of the literal map on _om is in Nat: Nat literals of any size are in Nat.", r);
    }

    /// <summary>( c.Ph -> ⟦n⟧ e. ⟦Nat⟧ ) for a literal of any size: ⟦n⟧ = ( LitMap ` ( `' OfnumMap ` N ) ), by lean-litnat.</summary>
    private Proof BigLitMem(PCtx c, System.Numerics.BigInteger value, string natText)
    {
        EnsureLitNat(natText);
        string lit = TrIn(c, t.Nat(value)), num = Decimal(value);
        string o = $"( `' {OfnumMap} ` {num} )";
        Proof l1 = pr.Apply("fveq1i", S(("F", "lean.Nat.-lit"), ("G", LitMap), ("A", $"( lean.Nat.-ofnum ` {num} )")), Cite("df-lean.Nat.-lit"));
        Proof l2 = pr.Apply("fveq2i", S(("F", LitMap), ("A", $"( lean.Nat.-ofnum ` {num} )"), ("B", o)), OfnumIs(num));
        Proof toMap = pr.Apply("eqtri", S(("A", lit), ("B", $"( {LitMap} ` ( lean.Nat.-ofnum ` {num} ) )"), ("C", $"( {LitMap} ` {o} )")), l1, l2);
        Proof inst = ApplyId("lean-litnat", S(("U", "U"), ("A", o)));
        Proof both = _d.Jca(Hyp(c.Ph, UHyp) ?? throw new Refused("no universe hypothesis"), _d.Lift(c.Ph, OfnumOm(value)));
        return pr.Apply("eqeltrd", S(("ph", c.Ph), ("A", lit), ("B", $"( {LitMap} ` {o} )"), ("C", natText)), _d.Lift(c.Ph, toMap), _d.Syl(both, inst));
    }

    /// <summary>A Nat literal is in Nat: as Nat.zero or Nat.succ of the literal before it, or past 10 by lean-litnat.</summary>
    private Typed LitMemImpl(PCtx c, NatLit lit)
    {
        if (lit.Value > 10)
        {
            Expr natE = t.Const(t.Of("Nat"), []);
            string nt = TrIn(c, natE);
            return new Typed(BigLitMem(c, lit.Value, nt), nt, natE);
        }
        Expr nat = t.Const(t.Of("Nat"), []);
        (Expr ctor, Proof eq) = LitToCtor(c, lit.Value);
        Typed m = MemOf(c, ctor);
        string natText = TrIn(c, nat);
        Proof inNat = m.Ty == natText ? m.P : throw new Refused($"a literal's constructor form is in {m.Ty}");
        Proof r = pr.Apply("eqeltrd", S(("ph", c.Ph), ("A", TrIn(c, lit)), ("B", TrIn(c, ctor)), ("C", natText)), eq, inNat);
        return new Typed(r, natText, nat);
    }

    /// <summary>
    /// A string literal as Lean's kernel expands it, String.ofList (String.mk) of the list of its characters, each
    /// Char.ofNat of its code point, with ( c.Ph -> ⟦"…"⟧ = ⟦that⟧ ): lean.String.-cons unfolded once per character,
    /// from the last. The constants are the instances at level 0, the ones the literal's translation uses.
    /// </summary>
    private (Expr, Proof) StrToCtor(PCtx c, StrLit lit)
    {
        Expr K(string n)
        {
            Name nm = t.Of(n);
            ConstInfo raw = env.Find(nm) ?? throw new Refused($"a string literal needs {n}");
            return env.InstanceOf is { } io ? t.Const(io(nm, raw.LevelParams.Select(_ => t.Zero).ToArray()), [])
                : t.Const(nm, raw.LevelParams.Select(_ => t.Zero).ToArray());
        }
        Expr ch = K("Char"), ofNat = K("Char.ofNat");
        Expr cons = t.App(K("List.cons"), ch), listE = t.App(K("List.nil"), ch);
        string litText = TrIn(c, lit);
        string strTok = Part(litText, "F");
        string cur = TrIn(c, listE);
        Proof eq = _d.Refl(c.Ph, cur);
        int[] codes = lit.Value.EnumerateRunes().Select(r => r.Value).ToArray();
        for (int i = codes.Length - 1; i >= 0; i--)
        {
            // cur is the literal's tail, eq : ( ph -> cur = ⟦listE⟧ ).
            Typed tail = MemOf(c, listE);
            string tailCtor = TrIn(c, listE);
            Proof TailIn(string dom)
            {
                Proof inTy = tail.Ty == dom ? tail.P
                    : pr.Apply("eleqtrd", S(("ph", c.Ph), ("A", tailCtor), ("B", tail.Ty), ("C", dom)), tail.P, AlphaIn(c.Ph, tail.Ty, dom));
                return pr.Apply("eqeltrd", S(("ph", c.Ph), ("A", cur), ("B", tailCtor), ("C", dom)), eq, inTy);
            }
            int code = codes[i];
            string app = $"( ( ( {StringCons} ` U ) ` {Decimal(code)} ) ` {cur} )";
            Proof unf = Unfold(c.Ph, StringCons, [Decimal(code), cur], (k, dom) => k == 0 ? _d.Lift(c.Ph, NumeralNn0(code)) : TailIn(dom)).Eq;
            if (Lhs(unf) != app)
            {
                throw new Refused($"a string literal's cons unfolds from {Lhs(unf)}, not {app}");
            }
            string r = Rhs(unf);   // ( ( cons ` ( ofNat ` lit ) ) ` cur )
            Proof inTail = _d.Congruence("class", $"( {Part(r, "F")} ` Z )", "Z", eq);
            eq = _d.Trans(unf, inTail);
            listE = t.MkApp(cons, [t.App(ofNat, t.Nat(code)), listE]);
            cur = app;
            if (Rhs(eq) != TrIn(c, listE))
            {
                throw new Refused($"a string literal's character list came out as {Rhs(eq)}, not {TrIn(c, listE)}");
            }
        }
        Name mk = env.Find(t.Of("String.ofList")) is not null ? t.Of("String.ofList") : t.Of("String.mk");
        Expr ctor = t.App(K($"{mk}"), listE);
        Proof whole = _d.Congruence("class", $"( {strTok} ` Z )", "Z", eq);
        if (Lhs(whole) != litText || Rhs(whole) != TrIn(c, ctor))
        {
            throw new Refused($"a string literal {litText} against its constructor form {TrIn(c, ctor)}: got {Lhs(whole)} = {Rhs(whole)}");
        }
        return (ctor, whole);
    }

    /// <summary>A string literal is in String: as its constructor form.</summary>
    private Typed StrMem(PCtx c, StrLit lit)
    {
        (Expr ctor, Proof eq) = StrToCtor(c, lit);
        Typed m = MemOf(c, ctor);
        Proof r = pr.Apply("eqeltrd", S(("ph", c.Ph), ("A", TrIn(c, lit)), ("B", TrIn(c, ctor)), ("C", m.Ty)), eq, m.P);
        return new Typed(r, m.Ty, m.LTy);
    }

    // ---- cumulativity -----------------------------------------------------------------------------------------

    /// <summary>( ph -> G C_ U. ran U ) for G a level of the tower, or 2o.</summary>
    private Proof SubOmega(string ph, string g)
    {
        if (g == "2o")
        {
            // 2o e. ( U ` (/) ), so 2o C_ ( U ` (/) ) C_ U. ran U.
            var c0 = new PCtx { Ph = ph };
            Proof two = UnivMem(c0, "2o", "( U ` (/) )");
            Proof ss = LevelTr(ph, "(/)");
            Proof twoSs = pr.Apply("mpd", S(("ph", ph), ("ps", "2o e. ( U ` (/) )"), ("ch", "2o C_ ( U ` (/) )")), two, _d.Syl(ss, pr.Apply("trss", S(("A", "( U ` (/) )"), ("B", "2o")))));
            return pr.Apply("sstrd", S(("ph", ph), ("A", "2o"), ("B", "( U ` (/) )"), ("C", "U. ran U")), twoSs, SubOmega(ph, "( U ` (/) )"));
        }
        SyntaxTree n = pr.Parse("class", g.Split(' '))!;
        string k = n.Rule.Label == "cfv" && pr.Render(n.Children[1]) == "U" ? pr.Render(n.Children[0]) : throw new Refused($"not a level of the tower: {g}");
        EnsureTowerLemmas();
        Proof tw = _d.Syl(Hyp(ph, UHyp)!.Value, ApplyId("lean-tw", S(("U", "U"))));
        Proof fn = _d.Syl(pr.Apply("simpld", S(("ph", ph), ("ps", $"U : _om --> {UClass}"), ("ch", "_om e. ( U ` (/) )")),
            pr.Apply("simpld", S(("ph", ph), ("ps", $"( U : _om --> {UClass} /\\ _om e. ( U ` (/) ) )"), ("ch", "A. n e. _om ( U ` n ) e. ( U ` suc n )")), tw)),
            pr.Apply("ffn", S(("F", "U"), ("A", "_om"), ("B", UClass))));
        Proof inRan = _d.Syl(_d.Jca(fn, OrdOm(ph, k)), pr.Apply("fnfvelrn", S(("F", "U"), ("A", "_om"), ("B", k))));
        return _d.Syl(inRan, pr.Apply("elssuni", S(("A", g), ("B", "ran U"))));
    }

    /// <summary>From ( ph -> X e. ( G ^m D ) ): ( ph -> X e. ( U. ran U ^m D ) ) (mapss).</summary>
    private Proof Cumulate(string ph, string x, string ty, string target, Proof inTy)
    {
        Proof ss = CumulateSub(ph, ty, target);
        Proof imp = pr.Apply("sseld", S(("ph", ph), ("A", ty), ("B", target), ("C", x)), ss);
        return pr.Apply("mpd", S(("ph", ph), ("ps", $"{x} e. {ty}"), ("ch", $"{x} e. {target}")), inTy, imp);
    }

    /// <summary>
    /// ( ph -> ty C_ target ): a function type into a smaller universe is in the same one into U. ran U (mapss), also
    /// pointwise under a dependent product over the same domain (ss2ixp), as a motive into Prop over a proposition's
    /// indices is (Acc.rec's, #48).
    /// </summary>
    private Proof CumulateSub(string ph, string ty, string target)
    {
        SyntaxTree n = pr.Parse("class", ty.Split(' '))!;
        SyntaxTree m = pr.Parse("class", target.Split(' '))!;
        if (n.Rule.Label == "cixp" && m.Rule.Label == "cixp" && pr.Render(n.Children[0]) == pr.Render(m.Children[0])
            && pr.Render(n.Children[1]) == pr.Render(m.Children[1]))
        {
            string z = pr.Render(n.Children[0]), dom = pr.Render(n.Children[1]), b = pr.Render(n.Children[2]), c = pr.Render(m.Children[2]);
            if (ph.Split(' ').Contains(z))
            {
                // ralrimiva wants the product's variable out of the context: rename it apart on both sides (cbvixpv).
                string z2 = FreshFor(ph, ty, target);
                string ty2 = $"X_ {z2} e. {dom} {SubstFree(b, z, z2)}", target2 = $"X_ {z2} e. {dom} {SubstFree(c, z, z2)}";
                Proof mid = CumulateSub(ph, ty2, target2);
                Proof left = pr.Apply("eqsstrd", S(("ph", ph), ("A", ty), ("B", ty2), ("C", target2)), AlphaIn(ph, ty, ty2), mid);
                return pr.Apply("sseqtrd", S(("ph", ph), ("A", ty), ("B", target2), ("C", target)), left, AlphaIn(ph, target2, target));
            }
            Proof inner = CumulateSub($"( {ph} /\\ {z} e. {dom} )", b, c);
            Proof all = pr.Apply("ralrimiva", S(("ph", ph), ("ps", $"{b} C_ {c}"), ("x", z), ("A", dom)), inner);
            return _d.Syl(all, pr.Apply("ss2ixp", S(("x", z), ("A", dom), ("B", b), ("C", c))));
        }
        if (n.Rule.Label != "co" || m.Rule.Label != "co" || pr.Render(n.Children[2]) != "^m" || pr.Render(m.Children[2]) != "^m"
            || pr.Render(m.Children[0]) != "U. ran U")
        {
            throw new Refused($"no cumulativity from {ty} to {target}");
        }
        string g = pr.Render(n.Children[0]), d = pr.Render(n.Children[1]);
        if (pr.Render(m.Children[1]) != d)
        {
            // The same domain up to bound names (PSigma's family, ( w e. Nat |-> Nat ) against ( t e. Nat |-> Nat )).
            string target2 = $"( U. ran U ^m {d} )";
            Proof eqD = AlphaIn(ph, target2, target);
            return pr.Apply("sseqtrd", S(("ph", ph), ("A", ty), ("B", target2), ("C", target)), CumulateSub(ph, ty, target2), eqD);
        }
        return _d.Syl(_d.Jca(Exists(ph, "U. ran U"), SubOmega(ph, g)), pr.Apply("mapss", S(("A", g), ("B", "U. ran U"), ("C", d), ("V", "_V"))));
    }
}
