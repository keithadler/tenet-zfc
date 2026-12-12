using System.Numerics;
using TenetZfc.Metamath;
using Proof = (System.Collections.Generic.List<string> Proof, TenetZfc.Metamath.Expr Proves);

namespace TenetZfc;

/// <summary>
/// Arithmetic on set.mm's decimal numerals of any size, as set.mm proofs: |- ( A + B ) = C, |- ( A x. B ) = C and
/// |- ( A ^ N ) = C, where A, B, N and C are numerals (a digit, or ; A B for 10 A + B). It is what a Lean kernel does
/// in one step on Nat literals (GMP), written out with set.mm's own decimal theorems: the digit tables (6p5e11,
/// 9t9e81), decadd and decaddc for sums, decmul1c and decmul2c for products, numexp2x and numexpp1 for powers (by
/// squaring, so 2 ^ 64 is 7 multiplications). Each result is proved once and kept.
/// </summary>
public sealed class DecimalArith(Prover pr, Database db)
{
    private readonly Dictionary<(char Op, BigInteger A, BigInteger B), Proof> _done = new();

    /// <summary>⟦n⟧: set.mm's decimal numeral.</summary>
    public static string Numeral(BigInteger n) => n < 10 ? n.ToString() : $"; {Numeral(n / 10)} {n % 10}";

    private static Dictionary<string, string> S(params (string Var, string Value)[] xs) => xs.ToDictionary(x => x.Var, x => x.Value);

    private Proof Cite(string label) => ([label], db[label].Expr);

    /// <summary>|- ⟦n⟧ e. NN0.</summary>
    public Proof Nn0(BigInteger n) => n <= 9
        ? Cite($"{n}nn0")
        : pr.Apply("deccl", S(("A", Numeral(n / 10)), ("B", Numeral(n % 10))), Nn0(n / 10), Nn0(n % 10));

    /// <summary>|- ⟦n⟧ e. CC.</summary>
    private Proof Cc(BigInteger n) => pr.Apply("nn0cni", S(("A", Numeral(n))), Nn0(n));

    private Proof Trans(Proof ab, Proof bc)
    {
        (string a, string b) = Sides(ab);
        (_, string c) = Sides(bc);
        return pr.Apply("eqtri", S(("A", a), ("B", b), ("C", c)), ab, bc);
    }

    /// <summary>The two sides of |- X = Y where Y is a numeral: Y is the longest numeral the statement ends in.</summary>
    private static (string Lhs, string Rhs) Sides(Proof p)
    {
        IReadOnlyList<string> s = p.Proves.Symbols;
        // A numeral in prefix form: read it from each = and take the one that ends the statement.
        for (int i = 0; i < s.Count; i++)
        {
            if (s[i] == "=" && Balanced(s, 0, i) && Balanced(s, i + 1, s.Count))
            {
                return (string.Join(' ', s.Take(i)), string.Join(' ', s.Skip(i + 1)));
            }
        }
        throw new InvalidOperationException($"not an equation: {p.Proves}");
    }

    /// <summary>Whether s[from..to) is one class: parentheses balance and every ; has its two arguments.</summary>
    private static bool Balanced(IReadOnlyList<string> s, int from, int to)
    {
        int need = 1, depth = 0;
        for (int i = from; i < to; i++)
        {
            if (depth == 0 && need == 0)
            {
                return false;
            }
            switch (s[i])
            {
                case "(":
                    if (depth == 0)
                    {
                        need--;
                    }
                    depth++;
                    break;
                case ")":
                    depth--;
                    break;
                case ";" when depth == 0:
                    need++;
                    break;
                default:
                    if (depth == 0)
                    {
                        need--;
                    }
                    break;
            }
        }
        return depth == 0 && need == 0;
    }

    /// <summary>|- ( X op C ) = ( Y op C ) from |- X = Y.</summary>
    private Proof Left(Proof xy, string op, string c)
    {
        (string x, string y) = Sides(xy);
        return pr.Apply("oveq1i", S(("A", x), ("B", y), ("F", op), ("C", c)), xy);
    }

    /// <summary>|- ⟦d⟧ = ; 0 ⟦d⟧ after |- X = ⟦d⟧, for a digit d: the form a carry of 0 takes in decmul1c and decmul2c.</summary>
    private Proof Padded(Proof p, BigInteger d) => Trans(p, pr.Apply("dec0h", S(("A", Numeral(d))), Nn0(d)));

    /// <summary>|- ( ⟦a⟧ + ⟦b⟧ ) = ⟦a + b⟧.</summary>
    public Proof Add(BigInteger a, BigInteger b)
    {
        if (a < 0 || b < 0)
        {
            throw new ArgumentOutOfRangeException(nameof(a));
        }
        if (_done.TryGetValue(('+', a, b), out Proof have))
        {
            return have;
        }
        string A = Numeral(a), B = Numeral(b);
        Proof r;
        if (b == 0)
        {
            r = pr.Apply("addridi", S(("A", A)), Cc(a));
        }
        else if (a == 0)
        {
            r = pr.Apply("addlidi", S(("A", B)), Cc(b));
        }
        else if (a <= 9 && b <= 9 && a >= b)
        {
            r = Cite($"{a}p{b}e{a + b}");
        }
        else if (a <= 9)
        {
            // A digit on the left of a larger number: ( A + B ) = ( B + A ).
            r = Trans(pr.Apply("addcomi", S(("A", A), ("B", B)), Cc(a), Cc(b)), Add(b, a));
        }
        else if (b <= 9)
        {
            BigInteger hi = a / 10, lo = a % 10, sum = lo + b;
            Proof m = pr.Apply("eqid", S(("A", A)));
            r = sum <= 9
                ? pr.Apply("decaddi", S(("A", Numeral(hi)), ("B", Numeral(lo)), ("N", B), ("M", A), ("C", Numeral(sum))),
                    Nn0(hi), Nn0(lo), Nn0(b), m, Add(lo, b))
                : pr.Apply("decaddci", S(("A", Numeral(hi)), ("B", Numeral(lo)), ("N", B), ("M", A), ("D", Numeral(hi + 1)), ("C", Numeral(sum - 10))),
                    Nn0(hi), Nn0(lo), Nn0(b), m, Add(hi, 1), Nn0(sum - 10), Add(lo, b));
        }
        else
        {
            BigInteger ah = a / 10, al = a % 10, bh = b / 10, bl = b % 10, sum = al + bl;
            Proof m = pr.Apply("eqid", S(("A", A))), n = pr.Apply("eqid", S(("A", B)));
            if (sum <= 9)
            {
                r = pr.Apply("decadd", S(("A", Numeral(ah)), ("B", Numeral(al)), ("C", Numeral(bh)), ("D", Numeral(bl)), ("M", A), ("N", B),
                        ("E", Numeral(ah + bh)), ("F", Numeral(sum))),
                    Nn0(ah), Nn0(al), Nn0(bh), Nn0(bl), m, n, Add(ah, bh), Add(al, bl));
            }
            else
            {
                Proof e = Trans(Left(Add(ah, bh), "+", "1"), Add(ah + bh, 1));
                r = pr.Apply("decaddc", S(("A", Numeral(ah)), ("B", Numeral(al)), ("C", Numeral(bh)), ("D", Numeral(bl)), ("M", A), ("N", B),
                        ("E", Numeral(ah + bh + 1)), ("F", Numeral(sum - 10))),
                    Nn0(ah), Nn0(al), Nn0(bh), Nn0(bl), m, n, e, Nn0(sum - 10), Add(al, bl));
            }
        }
        return _done[('+', a, b)] = r;
    }

    /// <summary>|- ( ( ⟦a⟧ + ⟦b⟧ ) + 1 ) = ⟦a + b + 1⟧.</summary>
    public Proof AddPlusOne(BigInteger a, BigInteger b) => Trans(Left(Add(a, b), "+", "1"), Add(a + b, 1));

    /// <summary>|- ( ( ⟦a⟧ x. ⟦b⟧ ) + ⟦c⟧ ) = ⟦a b + c⟧.</summary>
    public Proof MulPlus(BigInteger a, BigInteger b, BigInteger c) => Trans(Left(Mul(a, b), "+", Numeral(c)), Add(a * b, c));

    /// <summary>|- ( ⟦a⟧ x. ⟦b⟧ ) = ⟦a b⟧.</summary>
    public Proof Mul(BigInteger a, BigInteger b)
    {
        if (a < 0 || b < 0)
        {
            throw new ArgumentOutOfRangeException(nameof(a));
        }
        if (_done.TryGetValue(('*', a, b), out Proof have))
        {
            return have;
        }
        string A = Numeral(a), B = Numeral(b);
        Proof r;
        if (b == 0)
        {
            r = pr.Apply("mul01i", S(("A", A)), Cc(a));
        }
        else if (a == 0)
        {
            r = pr.Apply("mul02i", S(("A", B)), Cc(b));
        }
        else if (b == 1)
        {
            r = pr.Apply("mulridi", S(("A", A)), Cc(a));
        }
        else if (a == 1)
        {
            r = pr.Apply("mullidi", S(("A", B)), Cc(b));
        }
        else if (a <= 9 && b <= 9)
        {
            r = a >= b
                ? Cite($"{a}t{b}e{a * b}")
                : Trans(pr.Apply("mulcomi", S(("A", A), ("B", B)), Cc(a), Cc(b)), Mul(b, a));
        }
        else if (b <= 9)
        {
            // ; H L x. P, a digit at a time: L x. P = ; E D, and ( H x. P ) + E = C.
            BigInteger hi = a / 10, lo = a % 10, low = lo * b, e = low / 10, d = low % 10, c = hi * b + e;
            Proof lowP = Mul(lo, b);
            Proof cP = Trans(Left(Mul(hi, b), "+", Numeral(e)), Add(hi * b, e));
            r = pr.Apply("decmul1c", S(("P", B), ("A", Numeral(hi)), ("B", Numeral(lo)), ("N", A), ("D", Numeral(d)), ("E", Numeral(e)), ("C", Numeral(c))),
                Nn0(b), Nn0(hi), Nn0(lo), pr.Apply("eqid", S(("A", A))), Nn0(d), Nn0(e), cP, low <= 9 ? Padded(lowP, d) : lowP);
        }
        else
        {
            // P x. ; H L: P x. L = ; E D with E of any size, and ( P x. H ) + E = C.
            BigInteger hi = b / 10, lo = b % 10, low = a * lo, e = low / 10, d = low % 10, c = a * hi + e;
            Proof lowP = Mul(a, lo);
            Proof cP = Trans(Left(Mul(a, hi), "+", Numeral(e)), Add(a * hi, e));
            r = pr.Apply("decmul2c", S(("P", A), ("A", Numeral(hi)), ("B", Numeral(lo)), ("N", B), ("D", Numeral(d)), ("E", Numeral(e)), ("C", Numeral(c))),
                Nn0(a), Nn0(hi), Nn0(lo), pr.Apply("eqid", S(("A", B))), Nn0(d), Nn0(e), cP, low <= 9 ? Padded(lowP, d) : lowP);
        }
        return _done[('*', a, b)] = r;
    }

    /// <summary>|- ( ⟦a⟧ ^ ⟦n⟧ ) = ⟦a ^ n⟧, by squaring.</summary>
    public Proof Pow(BigInteger a, BigInteger n)
    {
        if (a < 0 || n < 0)
        {
            throw new ArgumentOutOfRangeException(nameof(a));
        }
        if (_done.TryGetValue(('^', a, n), out Proof have))
        {
            return have;
        }
        string A = Numeral(a), N = Numeral(n);
        Proof r;
        if (n == 0)
        {
            r = pr.Apply("numexp0", S(("A", A)), Nn0(a));
        }
        else if (n == 1)
        {
            r = pr.Apply("numexp1", S(("A", A)), Nn0(a));
        }
        else if (n.IsEven)
        {
            BigInteger m = n / 2, d = BigInteger.Pow(a, (int)m);
            r = pr.Apply("numexp2x", S(("A", A), ("M", Numeral(m)), ("N", N), ("D", Numeral(d)), ("C", Numeral(d * d))),
                Nn0(a), Nn0(m), Mul(2, m), Pow(a, m), Mul(d, d));
        }
        else
        {
            BigInteger m = n - 1, d = BigInteger.Pow(a, (int)m);
            Proof c = Trans(Left(Pow(a, m), "x.", A), Mul(d, a));
            r = pr.Apply("numexpp1", S(("A", A), ("M", Numeral(m)), ("N", N), ("C", Numeral(d * a))),
                Nn0(a), Nn0(m), Add(m, 1), c);
        }
        return _done[('^', a, n)] = r;
    }
}
