using System.Diagnostics;
using System.Text;
using System.Text.RegularExpressions;
using TenetZfc.Metamath;

namespace TenetZfc;

/// <summary>
/// Milestone 3 at scale (docs/milestone3.md, "The Init-wide run"): every constant of an export that the generic model
/// handles, written with its definitional equation, and for constructors the recursor's computation rule, in chunks of
/// a fixed number of constants. Each chunk is a set.mm extension of its own: it includes set.mm and defines everything
/// its constants use, so chunks verify independently and in parallel. A constant the model refuses is reported with
/// the reason, and the run goes on.
/// </summary>
public sealed class DefineAll(Terms t, Environment env, string setmmPath, bool compress = true)
{
    /// <summary>What happened to one constant.</summary>
    /// <remarks>With <see cref="Lowered"/>, <c>Plain</c> says whether the equation came out with no universe hypothesis
    /// (ok, no, or - when there was no equation), and <c>PlainWhy</c> why not.</remarks>
    public sealed record Outcome(string Name, string Kind, string Status, long EqSteps, string Iota, long IotaSteps, string Reason, double Seconds, string Label = "",
        string Plain = "-", string PlainWhy = "");

    /// <summary>The constants the run targets, in export order: everything but theorems, axioms and unsafe constants.</summary>
    public List<ConstInfo> Targets() => env.All
        .Where(c => c.Kind is ConstKind.Definition or ConstKind.Opaque or ConstKind.Inductive or ConstKind.Constructor or ConstKind.Recursor)
        .Where(c => !c.Unsafe)
        .ToList();

    private string? _setmm;
    private readonly object _read = new();

    /// <summary>
    /// The model's universes: a tower (the default), each constant monomorphized with its universe parameters at 0, as
    /// define does; or false for one universe for every level (--single-universe).
    /// </summary>
    public bool Tower { get; init; } = true;

    /// <summary>
    /// Universe elimination (docs/milestone4.md, Task C step 3): translate in the lowered tower (weak universes, which
    /// ZFC proves exist), and write each equation and computation rule again with no universe hypothesis
    /// (<see cref="PlainTheorem"/>), lean-zfc-c-eq beside lean-c-eq. chunk-NNNN.plain lists each one's outcome.
    /// </summary>
    public bool Lowered { get; init; }

    /// <summary>The time budget for one constant: its equation and computation rule together.</summary>
    public double BudgetSeconds { get; init; } = 600;

    /// <summary>Constants slower than this are listed as the run goes.</summary>
    public double SlowSeconds { get; init; } = 5;

    /// <summary>
    /// Write one chunk: chunk-NNNN.mm, and chunk-NNNN.tsv with one line per constant (its last column is the label its theorems carry: lean-<label>-eq, lean-<label>-iota). Returns the outcomes.
    /// The model and its copy of set.mm's database are fresh per chunk, so one chunk's refusals can't leak into another.
    /// </summary>
    public List<Outcome> Chunk(int index, IReadOnlyList<ConstInfo> constants, string outDir)
    {
        lock (_read)
        {
            _setmm ??= File.ReadAllText(setmmPath);
        }
        var db = new Database();
        db.Extend(_setmm);
        // Shared subproofs, as theorem-all does: without them a structure's computation rule grows as the fourth power
        // of its fields written flat, and three of Init's (21 to 48 fields) ran out of memory. Uncompressed output
        // keeps flat proofs (the writer has no database to expand them against).
        var pr = new Prover(db) { Sharing = compress };
        // In tower mode a fresh monomorphization per chunk, like the model: chunks share nothing but the export.
        Monomorph? mono = Tower ? new Monomorph(t, env) : null;
        var model = new Model(t, mono?.Env ?? env, pr, tower: Tower, lowered: Lowered && Tower);
        string name = $"chunk-{index:D4}";
        var theorems = new Writer(Path.GetFileName(setmmPath),
            $"tenet-zfc define-all, {name}: {constants.Count} Lean constants translated by the model of docs/milestone3.md, with their equations and computation rules",
            compress ? db : null);
        var proved = new List<(string Label, Metamath.Expr Statement, List<string> Proof, string[] Distinct, string Comment)>();
        var outcomes = new List<Outcome>();
        foreach (ConstInfo c in constants)
        {
            var sw = Stopwatch.StartNew();
            string kind = c.Kind.ToString().ToLowerInvariant();
            pr.Deadline = DateTime.UtcNow.AddSeconds(BudgetSeconds);
            // What is running now, for watching a long run: chunk-NNNN.progress names the constant in hand.
            File.WriteAllText(Path.Combine(outDir, name + ".progress"), $"{outcomes.Count + 1}/{constants.Count} {c.Name}\n");
            string label = "";
            try
            {
                Name n = mono is null ? c.Name : mono.Instance(c.Name, c.LevelParams.Select(_ => t.Zero).ToArray());
                var (stmt, proof, distinct) = model.Equation(n);
                label = Model.LabelOf(n);
                proved.Add(($"lean-{label}-eq", stmt, proof, distinct, $"The definitional equation of {n}."));
                string iota = "-", reason = "";
                long iotaSteps = 0;
                if (c.Kind == ConstKind.Constructor)
                {
                    try
                    {
                        var (istmt, iproof, idistinct) = model.Iota(n);
                        proved.Add(($"lean-{label}-iota", istmt, iproof, idistinct, $"The computation rule of the recursor on {n}."));
                        iota = "ok";
                        iotaSteps = db.Shared.Size(iproof);
                    }
                    catch (Model.Refused e) when (e.Message.Contains("only into Prop"))
                    {
                        iota = "none-needed";
                    }
                    catch (Exception e)
                    {
                        iota = e is Model.Refused ? "refused" : "error";
                        reason = Why(e);
                    }
                }
                outcomes.Add(new($"{c.Name}", kind, "ok", db.Shared.Size(proof), iota, iotaSteps, reason, sw.Elapsed.TotalSeconds, label));
            }
            catch (Exception e)
            {
                outcomes.Add(new($"{c.Name}", kind, e is Model.Refused ? "refused" : "error", 0, "-", 0, Why(e), sw.Elapsed.TotalSeconds));
            }
        }
        pr.Deadline = null;
        var plainLog = new StringBuilder("name\tplain\tdetail\n");
        var plain = new List<(string Label, string Comment, Metamath.Expr Statement, List<string> Proof)>();
        if (Lowered && Tower)
        {
            // Each equation (and computation rule) again with no universe hypothesis. Its outcome goes on the constant's
            // line by the equation's label; a computation rule's goes to the .plain file only.
            var byEq = new Dictionary<string, (bool Ok, string Why)>();
            pr.Deadline = DateTime.UtcNow.AddSeconds(BudgetSeconds);
            try
            {
                plain = PlainTheorem.DischargeAll(pr, model, proved.Select(p => (p.Label, p.Label, p.Statement, p.Proof)),
                    (l, zl, msg) =>
                    {
                        plainLog.Append($"{l}\t{zl ?? "no"}\t{msg.Replace('\t', ' ').Replace('\n', ' ')}\n");
                        byEq[l] = (zl is not null, zl is null ? msg : "");
                    },
                    what: l => proved.First(p => p.Label == l).Comment.TrimEnd('.'),
                    distinct: l => proved.First(p => p.Label == l).Distinct);
            }
            catch (TimeoutException)
            {
                plainLog.Append("-\tno\tover the time budget while discharging\n");
            }
            pr.Deadline = null;
            for (int i = 0; i < outcomes.Count; i++)
            {
                Outcome o = outcomes[i];
                if (o.Status != "ok")
                {
                    continue;
                }
                outcomes[i] = byEq.TryGetValue($"lean-{o.Label}-eq", out var r)
                    ? o with { Plain = r.Ok ? "ok" : "no", PlainWhy = r.Why.Replace('\t', ' ').Replace('\n', ' ') }
                    : o with { Plain = "no", PlainWhy = "not attempted (the run stopped first)" };
            }
            File.WriteAllText(Path.Combine(outDir, name + ".plain"), plainLog.ToString());
        }
        foreach (Outcome o in outcomes.Where(o => o.Seconds > SlowSeconds))
        {
            Console.WriteLine($"  {name} slow: {o.Name} {o.Seconds:F0}s ({o.EqSteps} + {o.IotaSteps} steps, {o.Status})");
        }
        theorems.Assumptions(model.Assumptions());
        theorems.Raw(model.Declarations);
        foreach (var p in proved)
        {
            theorems.Theorem(p.Label, p.Comment, p.Statement, p.Proof, p.Distinct);
        }
        foreach (var p in plain)
        {
            theorems.Theorem(p.Label, p.Comment, p.Statement, p.Proof, DistinctVars.Required(db, p.Proof).Select(d => $"{d.Item1} {d.Item2}").ToArray());
        }
        File.WriteAllText(Path.Combine(outDir, name + ".mm"), theorems.ToString());
        // With --lowered, two more columns: the equation in plain ZFC (ok, no, -) and why not.
        var tsv = new StringBuilder("name\tkind\tstatus\teq_steps\tiota\tiota_steps\tseconds\treason\tlabel" + (Lowered ? "\tplain\tplain_reason" : "") + "\n");
        foreach (Outcome o in outcomes)
        {
            tsv.Append($"{o.Name}\t{o.Kind}\t{o.Status}\t{o.EqSteps}\t{o.Iota}\t{o.IotaSteps}\t{o.Seconds:F2}\t{o.Reason}\t{o.Label}"
                + (Lowered ? $"\t{o.Plain}\t{o.PlainWhy}" : "") + "\n");
        }
        File.WriteAllText(Path.Combine(outDir, name + ".tsv"), tsv.ToString());
        File.Delete(Path.Combine(outDir, name + ".progress"));
        return outcomes;
    }

    private static string Why(Exception e)
    {
        string why = e is Model.Refused ? e.Message : $"{e.GetType().Name}: {e.Message}";
        if (e is TimeoutException && e.StackTrace is string st)
        {
            // Where the budget ran out: the innermost few methods, for finding what is slow.
            var at = st.Split('\n').Select(l => Regex.Match(l, @"at TenetZfc\.([\w.]+)\(").Groups[1].Value).Where(m => m != "").Distinct().Take(4);
            why += " (in " + string.Join(" < ", at) + ")";
        }
        return why.Replace('\t', ' ').Replace('\n', ' ');
    }

    /// <summary>A refusal's reason with the constant's own name taken out, so that equal reasons count together.</summary>
    public static string Category(string reason)
    {
        string r = Regex.Replace(reason, @"^\S+ is (not|a|an) ", "X is $1 ");
        r = Regex.Replace(r, @"^\S+: the name has", "X: the name has");
        r = Regex.Replace(r, @"^\S+ (is a mutual|is a recursive|is an indexed)", "X $1");
        r = Regex.Replace(r, @"\(.*\)$", "");
        r = Regex.Replace(r, @"lean\.\S+", "lean.X");
        r = Regex.Replace(r, @"^\S+'s definition has \d+ symbols", "X's definition has N symbols");
        return r.Length > 160 ? r[..160] + "…" : r.Trim();
    }
}
