using TenetZfc.Metamath;
using Xunit;
using MExpr = TenetZfc.Metamath.Expr;

namespace TenetZfc.Tests;

/// <summary>
/// The shared-subproof store keeps each conclusion as its symbols' numbers, a byte or two a symbol (SharedProofs.cs):
/// what it gives back is what it was given, symbol for symbol, for numbers of any size.
/// </summary>
public class SharedProofsTests
{
    [Fact]
    public void AConclusionComesBackAsItWasStored()
    {
        var sh = new SharedProofs();
        var e = MExpr.Of("|- ( ( lean.Nat ` U ) e. ( U ` (/) ) /\\ A = A )");
        string step = sh.Add(["a", "b", "c"], e);
        int id = SharedProofs.IdOf(step);
        Assert.Equal(e, sh.Proves(id));
        Assert.Equal(new[] { "|-" }.Concat(e.Symbols), sh.Statement(id));
        Assert.Same(Tokens.Intern("lean.Nat"), sh.Proves(id).Symbols[2]);
    }

    [Fact]
    public void SymbolsNumberedPastOneAndTwoBytesComeBack()
    {
        // Enough new symbols that their numbers need two and three bytes, and the number table grows several times.
        var syms = Enumerable.Range(0, 20_000).Select(i => $"test-sym-{i}-{Guid.NewGuid():N}").ToList();
        var sh = new SharedProofs();
        var e = new MExpr("|-", syms);
        int id = SharedProofs.IdOf(sh.Add(["x"], e));
        Assert.Equal(syms, sh.Proves(id).Symbols);
        Assert.True(Tokens.Id(syms[^1]) >= 1 << 14);
    }

    [Fact]
    public void EqualSymbolsHaveOneNumber()
    {
        Assert.Equal(Tokens.Id("wceq"), Tokens.Id(new string("wceq".ToCharArray())));
        Assert.Equal("wceq", Tokens.Name(Tokens.Id("wceq")));
    }
}
