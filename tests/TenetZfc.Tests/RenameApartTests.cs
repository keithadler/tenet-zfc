using System.Diagnostics;
using System.Reflection;
using TenetZfc.Metamath;
using Xunit;
using Env = TenetZfc.Environment;
using Proof = (System.Collections.Generic.List<string> Proof, TenetZfc.Metamath.Expr Proves);

namespace TenetZfc.Tests;

/// <summary>
/// Renaming binders apart in a text with many binders side by side, as Lean.Grind.CommRing.Expr.toPoly_k_eq_toPoly's
/// Expr.add case has (22,819 tokens): each renamed binder's new variable need only avoid its own scope, so siblings
/// share one. Before, every renamed binder took a variable no other had, and 600 of them used up the model's 526
/// ("more set variables needed than the model declares"). The renamed text's equality with the original is checked by
/// both verifiers and mmj2.
/// </summary>
public class RenameApartTests(Xunit.Abstractions.ITestOutputHelper output)
{
    private static string Fixture(string name) => Path.Combine(AppContext.BaseDirectory, "fixtures", name);
    private static string? SetMm => System.Environment.GetEnvironmentVariable("TENET_ZFC_SETMM");

    /// <summary>A balanced union of n copies of ( x e. A |-> x ).</summary>
    private static string Unions(int n) => n == 1 ? "( x e. A |-> x )" : $"( {Unions(n / 2)} u. {Unions(n - n / 2)} )";

    [VerifierFact("TENET_ZFC_SETMM", "TENET_ZFC_METAMATH", "TENET_ZFC_MMVERIFY", "TENET_ZFC_JAVA", "TENET_ZFC_MMJ2")]
    public void SiblingBindersShareTheirFreshVariable()
    {
        if (SetMm is null)
        {
            return;
        }
        var sw = Stopwatch.StartNew();
        var t = new Terms();
        Env env = Reader.ReadExport(t, Fixture("setvars.ndjson"));
        var pr = new Prover(Database.Read(Path.Combine(SetMm, "set.mm")));
        var m = new Model(t, env, pr, tower: false);
        const BindingFlags flags = BindingFlags.NonPublic | BindingFlags.Instance;
        MethodInfo rename = typeof(Model).GetMethod("RenameApart", flags)!;
        MethodInfo alpha = typeof(Model).GetMethod("AlphaClosed", flags)!;

        string text = Unions(600);
        string renamed;
        try
        {
            renamed = (string)rename.Invoke(m, [text, new HashSet<string> { "x" }, Array.Empty<string>()])!;
        }
        catch (TargetInvocationException e) when (e.InnerException is not null)
        {
            throw e.InnerException;
        }
        output.WriteLine($"renamed {sw.ElapsedMilliseconds}ms");
        var tokens = renamed.Split(' ');
        Assert.DoesNotContain("x", tokens);
        Assert.Equal(600, tokens.Count(s => s == "|->"));
        // One fresh variable for all 600 binders: y, the first letter after x.
        Assert.Equal(new[] { "y" }, tokens.Where(s => s.Length > 0 && char.IsLower(s[0]) && s != "e." && s != "u.").Distinct());

        var p = (Proof)alpha.Invoke(m, [text, renamed])!;
        Assert.Equal($"|- {text} = {renamed}", p.Proves.ToString());
        output.WriteLine($"alpha {sw.ElapsedMilliseconds}ms, {p.Proof.Count} steps");

        var w = new Writer("set.mm", "tenet-zfc rename-apart test");
        w.Theorem("lean-test-rename-apart", "test", p.Proves, p.Proof, DistinctVars.Required(pr.Database, p.Proof).Select(q => $"{q.Item1} {q.Item2}"));
        string file = Path.Combine(SetMm, $"tenet-zfc-rename-{Guid.NewGuid():N}.mm");
        File.WriteAllText(file, w.ToString());
        try
        {
            string metamath = System.Environment.GetEnvironmentVariable("TENET_ZFC_METAMATH")!;
            string mmverify = System.Environment.GetEnvironmentVariable("TENET_ZFC_MMVERIFY")!;
            string mm = Run(metamath, SetMm, $"\"read {Path.GetFileName(file)}\" \"verify proof *\" \"exit\"", out _);
            Assert.DoesNotContain("?Error", mm);
            Assert.Contains("All proofs in the database were verified", mm);
            output.WriteLine(Run("python3", SetMm, $"-I \"{mmverify}\" \"{Path.GetFileName(file)}\"", out int code));
            Assert.Equal(0, code);
            string java = System.Environment.GetEnvironmentVariable("TENET_ZFC_JAVA")!;
            string mmj2 = System.Environment.GetEnvironmentVariable("TENET_ZFC_MMJ2")!;
            string script = Path.Combine(AppContext.BaseDirectory, "..", "..", "..", "..", "..", "scripts", "check-definitions");
            output.WriteLine(Run(script, SetMm, $"\"{java}\" \"{mmj2}\" \"{file}\"", out int dc));
            Assert.Equal(0, dc);
            output.WriteLine($"checked {sw.ElapsedMilliseconds}ms");
        }
        finally
        {
            File.Delete(file);
        }
    }

    private static string Run(string exe, string dir, string args, out int code)
    {
        var psi = new ProcessStartInfo(exe, args) { WorkingDirectory = dir, RedirectStandardOutput = true, RedirectStandardError = true };
        using Process p = Process.Start(psi)!;
        string o = p.StandardOutput.ReadToEnd() + p.StandardError.ReadToEnd();
        p.WaitForExit();
        code = p.ExitCode;
        return o;
    }
}
