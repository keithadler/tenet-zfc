using System.Runtime.CompilerServices;
using Xunit;

namespace TenetZfc.Tests;

/// <summary>
/// The hash-consing tables (Terms.cs): equal terms are one object while either is in use, and a term nothing refers to
/// is not kept alive by the table. Before the tables held terms weakly, typing one omega lemma kept 51.7 million
/// applications alive for the rest of the run.
/// </summary>
public class TermsTests
{
    [Fact]
    public void EqualTermsAreOneObject()
    {
        var t = new Terms();
        Expr f = t.Const(t.Of("Nat.succ"), []);
        Expr a = t.App(f, t.Nat(3));
        Expr b = t.App(t.Const(t.Of("Nat.succ"), []), t.Nat(3));
        Assert.Same(a, b);
        Expr p = t.Binding(true, t.Of("x"), default, f, t.BVar(0));
        Assert.Same(p, t.Binding(true, t.Of("y"), default, t.Const(t.Of("Nat.succ"), []), t.BVar(0)));
        Assert.Same(t.FVar(7), t.FVar(7));
    }

    [Fact]
    public void ATermNothingRefersToIsCollected()
    {
        var t = new Terms();
        Expr f = t.Const(t.Of("Nat.succ"), []);
        (WeakReference app, WeakReference binder) = Make(t, f);
        GC.Collect();
        GC.WaitForPendingFinalizers();
        GC.Collect();
        Assert.False(app.IsAlive);
        Assert.False(binder.IsAlive);
        // Made again, it is a term like any other, and shared again.
        Expr again = t.App(f, t.Nat(123456789));
        Assert.Same(again, t.App(f, t.Nat(123456789)));
    }

    [Fact]
    public void ATableOfDeadTermsIsSweptAsItGrows()
    {
        var t = new Terms();
        Expr f = t.Const(t.Of("Nat.succ"), []);
        MakeMany(t, f, 1 << 20);
        GC.Collect();
        GC.WaitForPendingFinalizers();
        GC.Collect();
        // The next million entries pass the sweep's threshold, and the dead ones are gone.
        Expr keep = t.App(f, t.Nat(-1 + (1 << 21)));
        MakeMany(t, f, 1 << 20, from: 1 << 20);
        Assert.Contains(" apps", t.Stats());
        int apps = int.Parse(t.Stats().Split(", ")[1].Split(' ')[0]);
        Assert.True(apps < 1 << 21, $"{apps} application entries kept after a sweep");
        GC.KeepAlive(keep);
    }

    [MethodImpl(MethodImplOptions.NoInlining)]
    private static (WeakReference, WeakReference) Make(Terms t, Expr f)
    {
        Expr a = t.App(f, t.Nat(123456789));
        Expr b = t.Binding(false, t.Of("x"), default, a, t.BVar(0));
        return (new WeakReference(a), new WeakReference(b));
    }

    [MethodImpl(MethodImplOptions.NoInlining)]
    private static void MakeMany(Terms t, Expr f, int n, int from = 0)
    {
        for (int i = from; i < from + n; i++)
        {
            t.App(f, t.FVar((ulong)i));
        }
    }
}
