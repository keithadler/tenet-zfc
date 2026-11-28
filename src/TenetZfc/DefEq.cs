using TenetZfc.Metamath;
using MmExpr = TenetZfc.Metamath.Expr;
using Proof = (System.Collections.Generic.List<string> Proof, TenetZfc.Metamath.Expr Proves);

namespace TenetZfc;

/// <summary>
/// Definitional equations as theorems of the model: for Lean terms l ≡ r over free variables a : T1, b : T2, …,
///
///   |- ( ( ( U e. lean.-tower /\ A e. ⟦T1⟧ ) /\ B e. ⟦T2⟧ ) … -> ⟦l⟧ = ⟦r⟧ )
///
/// proved by the theorem translator's conversion steps (beta, delta, iota, projections, congruence). This is how a
/// structurally recursive definition's computation rules (Nat.add's n + 0 = n and n + succ m = succ (n + m)) become
/// theorems in tower mode, where they hold; the bridge theorems (docs/bridges.md) then need no hypotheses.
/// </summary>
public sealed partial class Model
{
    /// <summary>
    /// ( hypotheses -> ⟦l⟧ = ⟦r⟧ ) for (l, r) = sides(the free variables), over binders of the given closed types,
    /// whose texts are A, B, C, …. Tower mode only, on a monomorphized environment.
    /// </summary>
    public (MmExpr Statement, List<string> Proof) ProveDefEq(IReadOnlyList<Expr> binderTypes, Func<IReadOnlyList<Expr>, (Expr L, Expr R)> sides) =>
        ProveDefEq(binderTypes.Select(b => (Func<IReadOnlyList<Expr>, Expr>)(_ => b)).ToList(), sides);

    /// <summary>
    /// As <see cref="ProveDefEq(IReadOnlyList{Expr}, Func{IReadOnlyList{Expr}, ValueTuple{Expr, Expr}})"/>, with each binder's
    /// type computed from the free variables before it (List.length's α : Type, then l : List α).
    /// </summary>
    public (MmExpr Statement, List<string> Proof) ProveDefEq(IReadOnlyList<Func<IReadOnlyList<Expr>, Expr>> binderTypes, Func<IReadOnlyList<Expr>, (Expr L, Expr R)> sides)
    {
        if (!tower)
        {
            throw new Refused("definitional equations are proved in tower mode only");
        }
        _typing.Reduce = LeanWhnf;
        EnsureTowerLemmas();
        var c = new PCtx { Ph = UHyp };
        var hyps = new List<string> { UHyp };
        var pending = new List<(ulong Id, string Hyp)>();
        var fvs = new List<Expr>();
        for (int k = 0; k < binderTypes.Count; k++)
        {
            Expr fv = t.FVar(_fresh++);
            ulong id = ((FVar)fv).Id;
            Expr ty = binderTypes[k](fvs);
            string dom = TrIn(c, ty);
            c.Types[id] = ty;
            c.Vars[id] = ClassVars[k];
            hyps.Add($"{ClassVars[k]} e. {dom}");
            pending.Add((id, $"{ClassVars[k]} e. {dom}"));
            c.Ph = Conj(hyps);
            fvs.Add(fv);
        }
        foreach (var (id, h) in pending)
        {
            c.Mems[id] = (Hyp(c.Ph, h)!.Value, h[(h.IndexOf(" e. ", StringComparison.Ordinal) + 4)..]);
        }
        var (l, r) = sides(fvs);
        Proof p = Conv(c, l, r);
        return (p.Proves, p.Proof);
    }
}

public sealed partial class TheoremTranslator
{
    public Terms Terms => _t;

    /// <summary>The model this translator proves through (tower mode, over the monomorphized environment).</summary>
    public Model Model => _model;

    /// <summary>The instance of a constant with every universe parameter at level 0, as a term.</summary>
    public Expr Const0(string name)
    {
        ConstInfo c = _mono.Env.Find(_t.Of(name)) ?? throw new Model.Refused($"{name} is not in the export");
        return _t.Const(_mono.Instance(c.Name, c.LevelParams.Select(_ => _t.Zero).ToArray()), []);
    }

    /// <summary>The instance of a constant at the given universe levels, as a term (monomorphized on demand).</summary>
    public Expr ConstAt(string name, params Level[] us)
    {
        ConstInfo c = _mono.Env.Find(_t.Of(name)) ?? throw new Model.Refused($"{name} is not in the export");
        return _t.Const(_mono.Instance(c.Name, us), []);
    }

    /// <summary>The value of a definition in the monomorphized environment, if it has one.</summary>
    public Expr? ValueOf(Name name) => _mono.Env.Find(name)?.Value;

    /// <summary>The number of parameters of a constructor in the monomorphized environment, or -1.</summary>
    public int CtorParams(Name name) => _mono.Env.Find(name) is { Kind: ConstKind.Constructor } c ? c.NumParams : -1;

    /// <summary>The type of a constant's instance with every universe parameter at level 0.</summary>
    public Expr Type0(string name) => _mono.Env.Find(((Const)Const0(name)).Name)!.Type;

    /// <summary>( hypotheses -> ⟦l⟧ = ⟦r⟧ ) for a definitional equation, as <see cref="Model.ProveDefEq"/>.</summary>
    public (MmExpr Statement, List<string> Proof) ProveDefEq(IReadOnlyList<Expr> binderTypes, Func<IReadOnlyList<Expr>, (Expr L, Expr R)> sides) =>
        _model.ProveDefEq(binderTypes, sides);

    /// <summary>As <see cref="Model.ProveDefEq(IReadOnlyList{Func{IReadOnlyList{Expr}, Expr}}, Func{IReadOnlyList{Expr}, ValueTuple{Expr, Expr}})"/>: dependent binder types.</summary>
    public (MmExpr Statement, List<string> Proof) ProveDefEq(IReadOnlyList<Func<IReadOnlyList<Expr>, Expr>> binderTypes, Func<IReadOnlyList<Expr>, (Expr L, Expr R)> sides) =>
        _model.ProveDefEq(binderTypes, sides);
}

public sealed partial class Model
{
    /// <summary>|- a = b for two class texts that differ only in the names of their bound variables (Alpha.cs).</summary>
    public Proof AlphaEq(string a, string b) => AlphaClosed(a, b);

    /// <summary>
    /// A context over the given free variables (placeholders a caller substitutes into its terms), each with its text: a
    /// class variable, or a set variable that the caller binds (an enclosing ∀ or ∃). The hypotheses are
    /// ( ( U e. lean.-tower /\ X1 e. ⟦T1⟧ ) /\ … ), left-nested, in order. A set variable is kept out of new binders.
    /// </summary>
    private PCtx NamedContext(IReadOnlyList<(Expr Fv, string Name, Expr Type)> vars)
    {
        if (!tower)
        {
            throw new Refused("contexts over named variables are tower mode only");
        }
        _typing.Reduce = LeanWhnf;
        EnsureTowerLemmas();
        var c = new PCtx { Ph = UHyp };
        var hyps = new List<string> { UHyp };
        var pending = new List<(ulong Id, string Hyp)>();
        foreach (var (fv, name, ty) in vars)
        {
            ulong id = ((FVar)fv).Id;
            string dom = TrIn(c, ty);
            c.Types[id] = ty;
            c.Vars[id] = name;
            if (SetVarSet.Contains(name))
            {
                c.Binders.Add(name);
            }
            hyps.Add($"{name} e. {dom}");
            pending.Add((id, $"{name} e. {dom}"));
            c.Ph = Conj(hyps);
        }
        foreach (var (id, h) in pending)
        {
            c.Mems[id] = (Hyp(c.Ph, h)!.Value, h[(h.IndexOf(" e. ", StringComparison.Ordinal) + 4)..]);
        }
        return c;
    }

    /// <summary>The hypotheses of <see cref="NamedContext"/>: ( ( U e. lean.-tower /\ X1 e. ⟦T1⟧ ) /\ … ).</summary>
    public string ContextText(IReadOnlyList<(Expr Fv, string Name, Expr Type)> vars) => NamedContext(vars).Ph;

    /// <summary>⟦e⟧ in a context of named variables (<see cref="NamedContext"/>), with <paramref name="avoid"/> kept out of new binders too.</summary>
    public string Translate(IReadOnlyList<(Expr Fv, string Name, Expr Type)> vars, Expr e, IEnumerable<string>? avoid = null)
    {
        PCtx c = NamedContext(vars);
        c.Binders.AddRange(avoid ?? []);
        return TrIn(c, e);
    }

    /// <summary>( hypotheses -> ⟦l⟧ = ⟦r⟧ ) for definitionally equal l and r, in a context of named variables.</summary>
    public Proof ProveDefEqIn(IReadOnlyList<(Expr Fv, string Name, Expr Type)> vars, Expr l, Expr r, IEnumerable<string>? avoid = null)
    {
        PCtx c = NamedContext(vars);
        c.Binders.AddRange(avoid ?? []);
        return Conv(c, l, r);
    }

    /// <summary>( hypotheses -> ⟦p⟧ e. 2o ) for a proposition p, in a context of named variables.</summary>
    public Proof ProveIsPropIn(IReadOnlyList<(Expr Fv, string Name, Expr Type)> vars, Expr p, IEnumerable<string>? avoid = null)
    {
        PCtx c = NamedContext(vars);
        c.Binders.AddRange(avoid ?? []);
        return Check(c, p, InferIn(c, p), "2o");
    }

    /// <summary>( hypotheses -> ⟦e⟧ e. ⟦T⟧ ) for a term e of type T, in a context of named variables.</summary>
    public Proof ProveMemIn(IReadOnlyList<(Expr Fv, string Name, Expr Type)> vars, Expr e)
    {
        PCtx c = NamedContext(vars);
        return MemOf(c, e).P;
    }

    /// <summary>The weak head normal form of a Lean term, by the kernel's reductions (delta, beta, iota, projections).</summary>
    public Expr WhnfLean(Expr e)
    {
        _typing.Reduce = LeanWhnf;
        return _typing.Whnf(e);
    }
}
