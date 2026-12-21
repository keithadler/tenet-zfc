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
    // Each subproof's conclusion, as its typecode and its symbols' numbers (Tokens.Id) written 7 bits a byte: one or two
    // bytes a symbol, not an 8-byte reference. The conclusions were most of the store, 6.5 GB of the 8.5 GB that
    // Lean.Omega.IntList.dot_set_left's typing kept (809 million symbols; typing probe, 14 Dec 2026).
    private readonly List<string> _provesType = new();
    private readonly List<byte[]> _proves = new();
    private long _symbols;
    private readonly List<long> _size = new();
    private readonly Dictionary<byte[], int> _intern = new(new BytesComparer());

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
        _provesType.Clear();
        _symbols = 0;
        _size.Clear();
        _intern.Clear();
        _body.TrimExcess();
        _ref.TrimExcess();
        _proves.TrimExcess();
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
        foreach (byte[] p in _proves)
        {
            bytes += p.Length;
        }
        return $"{_body.Count} subproofs, {steps} steps ({stepBytes} bytes), {_symbols} statement symbols ({bytes} bytes)";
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
        byte[] p = _proves[id];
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
        _proves.Add(Encode(proves.Symbols));
        _symbols += proves.Symbols.Count;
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
