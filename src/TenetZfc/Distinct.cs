namespace TenetZfc.Metamath;

/// <summary>
/// The distinct-variable conditions a flat proof needs: replay it, and for each assertion it applies, each of the
/// assertion's $d pairs, instantiated, gives every pair of variables in the two substituted expressions. A blanket
/// $d over all variables would be simpler, but it would also constrain every later use of the theorem (a lemma whose
/// class variable is later instantiated with a term that binds z can't carry $d z A).
/// </summary>
public static class DistinctVars
{
    /// <summary>The pairs, each ordered, or a failure when the proof needs a variable distinct from itself.</summary>
    public static List<(string, string)> Required(Database db, IReadOnlyList<string> proof)
    {
        using var prof = Prof.Time("Required");
        var stack = new List<string[]>();
        var need = new HashSet<(string, string)>();
        var isVar = new Dictionary<string, bool>(ReferenceEqualityComparer.Instance);
        bool IsVar(string s)
        {
            if (!isVar.TryGetValue(s, out bool v))
            {
                isVar[s] = v = db.FloatOf(s) is not null && !db.IsConstant(s);
            }
            return v;
        }
        foreach (string label in proof)
        {
            if (SharedProofs.IsRef(label))
            {
                // A shared subproof: its conclusion, and the pairs it needs, computed once for every use.
                int id = SharedProofs.IdOf(label);
                stack.Add(db.Shared.Statement(id));
                foreach (var pair in db.Shared.DistinctOf(id, body => Required(db, body)))
                {
                    need.Add(pair);
                }
                continue;
            }
            Statement st = db[label];
            if (st.Kind is 'f' or 'e')
            {
                stack.Add([.. st.Expr.Symbols.Prepend(st.Expr.Type)]);
                continue;
            }
            int n = st.Hyps.Count;
            if (stack.Count < n)
            {
                throw new InvalidOperationException($"{label}: the proof stack underflows");
            }
            var args = stack.GetRange(stack.Count - n, n);
            stack.RemoveRange(stack.Count - n, n);
            var sub = new Dictionary<string, string[]>();
            for (int i = 0; i < n; i++)
            {
                if (st.Hyps[i].Kind == 'f')
                {
                    sub[st.Hyps[i].Var!] = args[i];   // its typecode first
                }
            }
            for (int i = 0; i < n; i++)
            {
                // The essential hypotheses must match exactly: this replay is also a check of the proof.
                if (st.Hyps[i].Kind == 'e')
                {
                    Expr hyp = st.Hyps[i].Expr;
                    if (args[i][0] != hyp.Type || !Instances.Is(hyp.Symbols, sub, args[i], 1))
                    {
                        throw new InvalidOperationException($"{label}: hypothesis {st.Hyps[i].Label} needs {string.Join(' ', Instances.Of(hyp.Type, hyp.Symbols, sub, 1))}, got {string.Join(' ', args[i])}");
                    }
                }
            }
            var varsOf = new Dictionary<string, List<string>>();
            List<string> Vars(string v)
            {
                if (!varsOf.TryGetValue(v, out List<string>? vs))
                {
                    varsOf[v] = vs = sub[v].Skip(1).Where(IsVar).Distinct().ToList();
                }
                return vs;
            }
            foreach ((string a, string b) in st.Distinct)
            {
                foreach (string x in Vars(a))
                {
                    foreach (string y in Vars(b))
                    {
                        if (x == y)
                        {
                            throw new InvalidOperationException($"{label} needs {a} and {b} distinct, but both contain {x}: {a} = {string.Join(' ', sub[a].Skip(1))} ; {b} = {string.Join(' ', sub[b].Skip(1))} ; proving {string.Join(' ', Instances.Of(null, st.Expr.Symbols, sub, 1))}");
                        }
                        need.Add(string.CompareOrdinal(x, y) < 0 ? (x, y) : (y, x));
                    }
                }
            }
            stack.Add(Instances.Of(st.Expr.Type, st.Expr.Symbols, sub, 1));
        }
        return need.OrderBy(p => p.Item1, StringComparer.Ordinal).ThenBy(p => p.Item2, StringComparer.Ordinal).ToList();
    }
}
