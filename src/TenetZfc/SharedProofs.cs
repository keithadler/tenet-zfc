using System.Globalization;

namespace TenetZfc.Metamath;

/// <summary>
/// Subproofs shared between proofs, as Lean's kernel shares terms: a proof step <c>@n</c> stands for the whole subproof
/// number n, built once. A proof is then a DAG rather than a flat list, so a typing step that repeats a large type
/// (its syntax proof, or the same membership proved twice) costs one step wherever it is used, not its full size.
///
/// The prover makes these when <see cref="Prover.Sharing"/> is on. Nothing outside reads a shared step: proofs are
/// written compressed straight from the DAG (<see cref="CompressedProof.Compress"/>), or expanded first
/// (<see cref="Expand"/>). A subproof only refers to subproofs made before it, so numbers order them topologically.
/// </summary>
public sealed class SharedProofs
{
    // Each subproof's steps, packed the same way as its conclusion (Pack): a label as its token number times two, a
    // shared step @n as n times two plus one, 7 bits a byte. As 8-byte references they were the store's largest part,
    // about 4.4 GB of the 554 million steps that Lean.Grind.CommRing.Expr.toPoly_k_eq_toPoly's typing kept when it ran
    // out of a 12 GB heap (memory probe, 20 Dec 2026).
    private readonly List<byte[]> _body = new();
    // The step @n for each subproof, made once, so unpacking a body makes no new strings.
    private readonly List<string> _ref = new();
    // Each subproof's conclusion's typecode; its symbols are kept only in a cache of bounded size (below) and rebuilt
    // from its steps when asked again. Kept for good, packed, they were most of the store: 3 billion symbols, 3.4 GB, when
    // the headline's typing of Lean.Grind.CommRing.Expr.denote_toPoly ran out of a 13 GB heap (21 Dec 2026).
    private readonly List<string> _provesType = new();
    // Recent conclusions, packed (Encode), oldest first out once they hold more than ConclusionCache symbols. Without a
    // database to read the steps against (a store made on its own) every conclusion stays.
    private readonly Dictionary<int, byte[]> _proves = new();
    private readonly Queue<int> _provesOrder = new();
    private long _symbols;
    private readonly Func<string, Statement>? _statement;

    /// <summary>A store whose conclusions all stay: nothing to rebuild them against.</summary>
    public SharedProofs()
    {
    }

    /// <summary>A store for proofs against a database, whose statements (by label) rebuild a conclusion from its steps.</summary>
    public SharedProofs(Func<string, Statement> statement) => _statement = statement;
    private readonly List<long> _size = new();
    private readonly Dictionary<byte[], int> _intern = new(new BytesComparer());

    /// <summary>How many conclusion symbols the cache keeps, about a byte or two each, before it drops the oldest.</summary>
    public long ConclusionCache { get; set; } = 64_000_000;

    /// <summary>Equal packed step lists, compared byte for byte (equal steps pack to equal bytes).</summary>
    private sealed class BytesComparer : IEqualityComparer<byte[]>
    {
        public bool Equals(byte[]? a, byte[]? b) => a!.AsSpan().SequenceEqual(b);

        public int GetHashCode(byte[] a)
        {
            var h = new HashCode();
            h.AddBytes(a);
            return h.ToHashCode();
        }
    }

    public static bool IsRef(string step) => step.Length > 1 && step[0] == '@';

    public static int IdOf(string step) => int.Parse(step.AsSpan(1), NumberStyles.None, CultureInfo.InvariantCulture);

    public int Count => _body.Count;

    /// <summary>Forget every subproof (a memory report, after the output is written).</summary>
    public void Clear()
    {
        _body.Clear();
        _ref.Clear();
        _proves.Clear();
        _provesOrder.Clear();
        _provesType.Clear();
        _symbols = 0;
        _size.Clear();
        _intern.Clear();
        _body.TrimExcess();
        _ref.TrimExcess();
        _proves.TrimExcess();
        _provesOrder.TrimExcess();
        _provesType.TrimExcess();
        _size.TrimExcess();
        _intern.TrimExcess();
    }

    /// <summary>What the store holds, for a memory report (TENET_MEMPROBE): subproofs, their steps, their statements' symbols.</summary>
    public string Stats()
    {
        long steps = 0, stepBytes = 0, bytes = 0;
        foreach (byte[] b in _body)
        {
            steps += Count7(b);
            stepBytes += b.Length;
        }
        foreach (byte[] p in _proves.Values)
        {
            bytes += p.Length;
        }
        return $"{_body.Count} subproofs, {steps} steps ({stepBytes} bytes), {_proves.Count} conclusions cached ({_symbols} symbols, {bytes} bytes)";
    }

    /// <summary>Subproof <paramref name="id"/>'s steps, unpacked.</summary>
    public string[] Body(int id)
    {
        byte[] p = _body[id];
        var r = new string[Count7(p)];
        int k = 0;
        foreach (uint v in Unpack(p))
        {
            r[k++] = (v & 1) != 0 ? _ref[(int)(v >> 1)] : Tokens.Name((int)(v >> 1));
        }
        return r;
    }

    /// <summary>The shared steps subproof <paramref name="id"/> uses, as numbers, without unpacking its labels.</summary>
    private IEnumerable<int> Refs(int id)
    {
        foreach (uint v in Unpack(_body[id]))
        {
            if ((v & 1) != 0)
            {
                yield return (int)(v >> 1);
            }
        }
    }

    private static int Count7(byte[] p)
    {
        int n = 0;
        foreach (byte b in p)
        {
            if (b < 0x80)
            {
                n++;
            }
        }
        return n;
    }

    private static IEnumerable<uint> Unpack(byte[] p)
    {
        uint v = 0;
        int shift = 0;
        foreach (byte b in p)
        {
            v |= (uint)(b & 0x7F) << shift;
            if (b < 0x80)
            {
                yield return v;
                v = 0;
                shift = 0;
            }
            else
            {
                shift += 7;
            }
        }
    }

    private static void Put(List<byte> w, uint v)
    {
        while (v >= 0x80)
        {
            w.Add((byte)(v | 0x80));
            v >>= 7;
        }
        w.Add((byte)v);
    }

    public Expr Proves(int id) => new(_provesType[id], Symbols(id));

    /// <summary>The conclusion of subproof <paramref name="id"/> as one array, its typecode first (for a replay's stack).</summary>
    public string[] Statement(int id)
    {
        string[] syms = Symbols(id);
        var r = new string[syms.Length + 1];
        r[0] = _provesType[id];
        Array.Copy(syms, 0, r, 1, syms.Length);
        return r;
    }

    private string[] Symbols(int id)
    {
        byte[] p = Packed(id);
        int n = 0;
        foreach (byte b in p)
        {
            if (b < 0x80)
            {
                n++;
            }
        }
        var r = new string[n];
        int k = 0, v = 0, shift = 0;
        foreach (byte b in p)
        {
            v |= (b & 0x7F) << shift;
            if (b < 0x80)
            {
                r[k++] = Tokens.Name(v);
                v = 0;
                shift = 0;
            }
            else
            {
                shift += 7;
            }
        }
        return r;
    }

    private static byte[] Encode(IReadOnlyList<string> syms)
    {
        var w = new List<byte>(syms.Count * 2);
        foreach (string s in syms)
        {
            Put(w, (uint)Tokens.Id(s));
        }
        return [.. w];
    }

    private static byte[] Encode(IReadOnlyList<int> ids)
    {
        var w = new List<byte>(ids.Count * 2);
        foreach (int v in ids)
        {
            Put(w, (uint)v);
        }
        return [.. w];
    }

    private static int[] Ids(byte[] p)
    {
        var r = new int[Count7(p)];
        int k = 0;
        foreach (uint v in Unpack(p))
        {
            r[k++] = (int)v;
        }
        return r;
    }

    // Into the cache, the oldest out past ConclusionCache symbols (when they can be rebuilt).
    private void Keep(int id, byte[] packed)
    {
        if (!_proves.TryAdd(id, packed))
        {
            return;
        }
        _provesOrder.Enqueue(id);
        _symbols += Count7(packed);
        while (_statement is not null && _symbols > ConclusionCache && _provesOrder.TryDequeue(out int old))
        {
            if (_proves.Remove(old, out byte[]? b))
            {
                _symbols -= Count7(b);
            }
        }
    }

    // Subproof id's conclusion, packed: from the cache, or rebuilt from its steps.
    private byte[] Packed(int id)
    {
        if (_proves.TryGetValue(id, out byte[]? p))
        {
            return p;
        }
        if (_statement is null)
        {
            throw new KeyNotFoundException($"shared subproof @{id} has no conclusion");
        }
        // Those it uses whose conclusions aren't cached, rebuilt in increasing order (each after those it uses), held
        // here until all are done so the cache can't drop one still needed.
        var need = new HashSet<int> { id };
        var todo = new Stack<int>();
        todo.Push(id);
        while (todo.Count > 0)
        {
            foreach (int k in Refs(todo.Pop()))
            {
                if (!_proves.ContainsKey(k) && need.Add(k))
                {
                    todo.Push(k);
                }
            }
        }
        var fresh = new Dictionary<int, int[]>();
        foreach (int k in need.Order())
        {
            fresh[k] = Replay(k, r => fresh.TryGetValue(r, out int[]? v) ? v : Ids(_proves[r]));
        }
        byte[] result = Encode(fresh[id]);
        foreach (int k in need.Order())
        {
            Keep(k, k == id ? result : Encode(fresh[k]));
        }
        return result;
    }

    // Replays subproof k's steps on a stack of expressions (symbol numbers, no typecode), as Metamath does without the
    // checks: each assertion takes its hypotheses off the stack and leaves its conclusion, its variables substituted.
    private int[] Replay(int k, Func<int, int[]> shared)
    {
        var stack = new List<int[]>();
        foreach (uint v in Unpack(_body[k]))
        {
            if ((v & 1) != 0)
            {
                stack.Add(shared((int)(v >> 1)));
                continue;
            }
            Statement st = _statement!(Tokens.Name((int)(v >> 1)));
            if (st.Kind is 'f' or 'e')
            {
                stack.Add([.. st.Expr.Symbols.Select(Tokens.Id)]);
                continue;
            }
            int n = st.Hyps.Count;
            if (stack.Count < n)
            {
                throw new InvalidOperationException($"shared subproof @{k}: {st.Label} needs {n} hypotheses, the stack has {stack.Count}");
            }
            var sub = new Dictionary<string, int[]>();
            for (int i = 0; i < n; i++)
            {
                if (st.Hyps[i].Kind == 'f')
                {
                    sub[st.Hyps[i].Var!] = stack[stack.Count - n + i];
                }
            }
            stack.RemoveRange(stack.Count - n, n);
            var r = new List<int>();
            foreach (string sym in st.Expr.Symbols)
            {
                if (sub.TryGetValue(sym, out int[]? x))
                {
                    r.AddRange(x);
                }
                else
                {
                    r.Add(Tokens.Id(sym));
                }
            }
            stack.Add([.. r]);
        }
        if (stack.Count != 1)
        {
            throw new InvalidOperationException($"shared subproof @{k} leaves {stack.Count} expressions");
        }
        return stack[0];
    }

    /// <summary>A step standing for this proof of this expression. Equal proofs get the same step.</summary>
    public string Add(List<string> proof, Expr proves)
    {
        var w = new List<byte>(proof.Count * 2);
        foreach (string s in proof)
        {
            Put(w, IsRef(s) ? ((uint)IdOf(s) << 1) | 1 : (uint)Tokens.Id(s) << 1);
        }
        byte[] key = [.. w];
        if (_intern.TryGetValue(key, out int known))
        {
            return _ref[known];
        }
        string r = "@" + _body.Count.ToString(CultureInfo.InvariantCulture);
        _intern[key] = _body.Count;
        _body.Add(key);
        _ref.Add(r);
        _provesType.Add(proves.Type);
        Keep(_body.Count - 1, Encode(proves.Symbols));
        _size.Add(Size(proof));
        return r;
    }

    /// <summary>The proof's length written flat, every shared step expanded.</summary>
    public long Size(IEnumerable<string> proof)
    {
        long n = 0;
        foreach (string s in proof)
        {
            n += IsRef(s) ? _size[IdOf(s)] : 1;
        }
        return n;
    }

    public static bool AnyRef(IEnumerable<string> proof) => proof.Any(IsRef);

    /// <summary>The proof written flat, every shared step expanded.</summary>
    public List<string> Expand(IEnumerable<string> proof)
    {
        var r = new List<string>();
        var todo = new Stack<IEnumerator<string>>();
        todo.Push(proof.GetEnumerator());
        while (todo.Count > 0)
        {
            IEnumerator<string> e = todo.Peek();
            if (!e.MoveNext())
            {
                todo.Pop();
                continue;
            }
            if (IsRef(e.Current))
            {
                todo.Push(((IEnumerable<string>)Body(IdOf(e.Current))).GetEnumerator());
            }
            else
            {
                r.Add(e.Current);
            }
        }
        return r;
    }

    /// <summary>The shared subproofs a proof reaches, directly or through others, in increasing order (each after those it uses).</summary>
    public List<int> Reachable(IEnumerable<string> proof)
    {
        var seen = new HashSet<int>();
        var todo = new Stack<int>();
        foreach (string s in proof)
        {
            if (IsRef(s) && seen.Add(IdOf(s)))
            {
                todo.Push(IdOf(s));
            }
        }
        while (todo.Count > 0)
        {
            foreach (int k in Refs(todo.Pop()))
            {
                if (seen.Add(k))
                {
                    todo.Push(k);
                }
            }
        }
        var r = seen.ToList();
        r.Sort();
        return r;
    }

    /// <summary>The labels a proof uses anywhere, shared subproofs included.</summary>
    public HashSet<string> Labels(IEnumerable<string> proof)
    {
        var r = new HashSet<string>();
        foreach (string s in proof)
        {
            if (!IsRef(s))
            {
                r.Add(s);
            }
        }
        foreach (int id in Reachable(proof))
        {
            foreach (string s in Body(id))
            {
                if (!IsRef(s))
                {
                    r.Add(s);
                }
            }
        }
        return r;
    }

    /// <summary>
    /// The proof with labels replaced as the map says, inside shared subproofs too (copied where they change), and
    /// variables in their conclusions as <paramref name="vars"/> says: a consistent renaming of variables.
    /// </summary>
    public List<string> Rename(IReadOnlyList<string> proof, IReadOnlyDictionary<string, string> labels, IReadOnlyDictionary<string, string> vars)
    {
        var moved = new Dictionary<int, string>();
        string Map(string s) => IsRef(s) ? (moved.TryGetValue(IdOf(s), out string? m) ? m : s) : labels.TryGetValue(s, out string? l) ? l : s;
        foreach (int id in Reachable(proof))
        {
            string[] body = Body(id);
            var nb = body.Select(Map).ToList();
            if (!nb.SequenceEqual(body))
            {
                Expr e = Proves(id);
                moved[id] = Add(nb, new Expr(e.Type, e.Symbols.Select(v => vars.TryGetValue(v, out string? w) ? w : v).ToList()));
            }
        }
        return proof.Select(Map).ToList();
    }

    // ---- distinct-variable conditions, per shared subproof ----------------------------------------------------------

    private readonly Dictionary<int, (string, string)[]> _distinct = new();

    /// <summary>The $d pairs a shared subproof needs (and its hypotheses checked), computed once.</summary>
    internal IReadOnlyList<(string, string)> DistinctOf(int id, Func<IReadOnlyList<string>, List<(string, string)>> required)
    {
        if (_distinct.TryGetValue(id, out var known))
        {
            return known;
        }
        // Those it uses that aren't known yet, in increasing order, so that the computation below never recurses deeply.
        var seen = new HashSet<int> { id };
        var todo = new Stack<int>();
        todo.Push(id);
        while (todo.Count > 0)
        {
            foreach (int k in Refs(todo.Pop()))
            {
                if (!_distinct.ContainsKey(k) && seen.Add(k))
                {
                    todo.Push(k);
                }
            }
        }
        seen.Remove(id);
        foreach (int k in seen.Order())
        {
            _distinct[k] = [.. required(Body(k))];
        }
        return _distinct[id] = [.. required(Body(id))];
    }
}
