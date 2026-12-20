using System.Diagnostics;

namespace TenetZfc;

/// <summary>
/// Progress lines for a long translation (the Mathlib headline, docs/mathlib.md), so that a run killed for memory or
/// time still says what it was proving. Each typing lemma that takes a second or more is logged when it ends, with its
/// time; each lemma of <see cref="HeavySteps"/> steps or more when it is written; and every <see cref="Every"/> the
/// elapsed time, the managed heap, the process's resident memory, the lemma count and the typing lemmas in progress,
/// outermost first. Two headline runs were killed at 5 h 25 min with an empty log before this existed.
/// </summary>
public sealed class ProgressLog : IDisposable
{
    private readonly Action<string> _log;
    private readonly Stopwatch _clock = Stopwatch.StartNew();
    private readonly List<(string Name, TimeSpan Start)> _stack = new();
    private readonly object _gate = new();
    private readonly Timer _timer;
    private long _lemmas;
    private long _steps;
    private string _last = "";

    public long HeavySteps { get; init; } = 100_000_000;

    /// <summary>More for each heartbeat (TENET_MEMPROBE: the caches' sizes).</summary>
    public Func<string>? Extra { get; set; }

    /// <summary>The heartbeat's period: TENET_ZFC_PROGRESS_SECONDS, or a minute.</summary>
    public static TimeSpan Every { get; set; } = TimeSpan.FromSeconds(
        int.TryParse(System.Environment.GetEnvironmentVariable("TENET_ZFC_PROGRESS_SECONDS"), out int s) && s > 0 ? s : 60);

    public ProgressLog(Action<string> log)
    {
        _log = log;
        _timer = new Timer(_ => Heartbeat(), null, Every, Every);
    }

    /// <summary>Hooks the translator's lemma events to this log.</summary>
    public void Attach(TheoremTranslator tt)
    {
        tt.OnTyping = Typing;
        tt.OnLemma = Lemma;
    }

    private string Stamp() => $"progress {_clock.Elapsed.TotalSeconds:F0}s";

    private void Typing(string name, bool start)
    {
        lock (_gate)
        {
            if (start)
            {
                _stack.Add((name, _clock.Elapsed));
                return;
            }
            int i = _stack.FindLastIndex(e => e.Name == name);
            if (i < 0)
            {
                return;
            }
            TimeSpan took = _clock.Elapsed - _stack[i].Start;
            _stack.RemoveRange(i, _stack.Count - i);
            if (took >= TimeSpan.FromSeconds(1))
            {
                _log($"{Stamp()}: typed {name} in {took.TotalSeconds:F1}s (depth {i})");
            }
        }
    }

    private void Lemma(string label, long size)
    {
        lock (_gate)
        {
            _lemmas++;
            _steps += size;
            _last = label;
            if (size >= HeavySteps)
            {
                _log($"{Stamp()}: heavy lemma {label}: {size} steps");
            }
        }
    }

    private void Heartbeat()
    {
        string line;
        lock (_gate)
        {
            long heap = GC.GetTotalMemory(false) >> 20;
            long rss;
            using (var p = Process.GetCurrentProcess())
            {
                rss = p.WorkingSet64 >> 20;
            }
            string stack = _stack.Count == 0
                ? "none"
                : string.Join(" > ", _stack.Select(e => $"{e.Name} ({(_clock.Elapsed - e.Start).TotalSeconds:F0}s)"));
            line = $"{Stamp()}: heap {heap} MB, resident {rss} MB, {_lemmas} lemmas ({_steps} steps), last {(_last == "" ? "none" : _last)}; typing {stack}";
        }
        if (Extra is not null)
        {
            try { line += "; " + Extra(); } catch (Exception e) { line += $"; extra failed: {e.GetType().Name}"; }
        }
        _log(line);
    }

    public void Dispose()
    {
        _timer.Dispose();
        Heartbeat();
    }
}
