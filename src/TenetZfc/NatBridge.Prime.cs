using TenetZfc.Metamath;
using MmExpr = TenetZfc.Metamath.Expr;
using Proof = (System.Collections.Generic.List<string> Proof, TenetZfc.Metamath.Expr Proves);

namespace TenetZfc;

/// <summary>
/// Prime, as examples/Primes.lean defines it, in set.mm's words (tasks2.md, task D item 4):
/// - lean-nat-prime: (/) e. ⟦Headline.Prime A⟧ exactly when 2 <_ F A and every m in NN0 that divides F A is 1 or F A;
/// - lean-nat-infprimes-stmt: the statement of Headline.infinitude_of_primes, ∀ n, ∃ p, n &lt; p ∧ Prime p, holds in the
///   model exactly when its restatement S over NN0 does;
/// - lean-infpn-iff: S is equivalent to the statement of set.mm's infpn, quantified over N, and lean-infpn-s proves S from
///   infpn itself. With a proof of infinitude_of_primes through the model (Task E), the two give infpn.
/// </summary>
public sealed partial class NatBridge
{
    private const string PrimeBodyM = "A. m e. NN0 ( m || p -> ( m = 1 \\/ m = p ) )";
    private static string Prime0(string p) => ProofKit.Replace($"( 2 <_ p /\\ {PrimeBodyM} )", "p", p);
    private static string PrimeNn(string j) => ProofKit.Replace("A. m e. NN ( m || j -> ( m = 1 \\/ m = j ) )", "j", j);
    private static string PrimeDiv(string j) => ProofKit.Replace("A. k e. NN ( ( j / k ) e. NN -> ( k = 1 \\/ k = j ) )", "j", j);

    /// <summary>The restated statement of infinitude_of_primes, over NN0.</summary>
    public static readonly string InfPrimesNn0 = $"A. n e. NN0 E. p e. NN0 ( n < p /\\ {Prime0("p")} )";

    /// <summary>The statement of set.mm's infpn, ( N e. NN -> E. j e. NN ( N < j /\ … ) ), quantified over N (as x).</summary>
    public static readonly string InfpnAll = $"A. x e. NN E. j e. NN ( x < j /\\ {PrimeDiv("j")} )";

    public void PrimeBridge(TheoremTranslator tt, bool withStatement)
    {
        Terms t = tt.Terms;
        PropTheorem(tt, "lean-nat-prime", "Bridge: examples/Primes.lean's Prime on the model's Nat, in set.mm's words through F.", 1,
            v => t.App(tt.Const0("Headline.Prime"), v[0]));
        InfpnEquivalence();
        if (withStatement)
        {
            PropTheorem(tt, "lean-nat-infprimes-stmt", "The statement of Headline.infinitude_of_primes holds in the model exactly when its restatement over NN0 does.", 0,
                _ => tt.Type0("Headline.infinitude_of_primes"));
            string got = _k.Sides(_k.Split(string.Join(' ', Db["lean-nat-infprimes-stmt"].Expr.Symbols)).X).R;
            if (got != InfPrimesNn0)
            {
                throw new InvalidOperationException($"infinitude_of_primes restated as {got}, not {InfPrimesNn0}");
            }
        }
    }

    /// <summary>( S <-> infpn's statement for all N ), with S the restatement of infinitude_of_primes; and S from set.mm's infpn.</summary>
    private void InfpnEquivalence()
    {
        // ( j e. NN -> ( A. k e. NN ( ( j / k ) e. NN -> … ) <-> A. m e. NN ( m || j -> … ) ) )
        {
            const string h = "j e. NN";
            string h2 = $"( {h} /\\ k e. NN )";
            Proof dd = Imp(h2, "nndivdvds", [Hyp(h2, h), Hyp(h2, "k e. NN")]);          // ( k || j <-> ( j / k ) e. NN )
            Proof st = UseS("imbi1d", [("th", "( k = 1 \\/ k = j )")], Use("bicomd", dd));
            Proof r = Use("ralbidva", st);
            Proof cbv = UseS("cbvralvw", [("x", "k"), ("y", "m"), ("A", "NN")],
                SubBi("k", "m", "( k || j -> ( k = 1 \\/ k = j ) )"));
            Thm("lean-infpn-div", "For j in NN, infpn's ( j / k ) e. NN is k || j (nndivdvds).", Use("bitrd", r, Lift(h, cbv)));
        }
        // ( ( p e. NN0 /\ 2 <_ p ) -> ( A. m e. NN0 ( m || p -> … ) <-> A. m e. NN ( m || p -> … ) ) )
        {
            const string h = "( p e. NN0 /\\ 2 <_ p )";
            string body = "( m || p -> ( m = 1 \\/ m = p ) )";
            Proof fwd = Lift(h, Use("ax-mp", Use("nnssnn0"), UseS("ssralv", [("x", "m"), ("A", "NN"), ("B", "NN0"), ("ph", body)])));
            string all = PrimeNn("p"), allQ = ProofKit.Replace(all, "m", "q");
            string h3 = $"( ( {h} /\\ {allQ} ) /\\ m e. NN0 )";
            string bodyQ = ProofKit.Replace(body, "m", "q");
            Proof sp = UseS("rspcv", [("x", "q"), ("A", "m"), ("B", "NN"), ("ph", bodyQ), ("ps", body)], SubBi("q", "m", bodyQ));
            Proof inNn = Use("mpd", Hyp(h3, allQ), Lift(h3, Use("com12", sp)));            // ( m e. NN -> body )
            string h4 = $"( {h3} /\\ m = 0 )";
            Proof not20 = Lift(h4, Use("mpbi", Use("2pos"), Imp(null, "ltnle", [Use("0re"), Use("2re")])));   // -. 2 <_ 0
            string h5 = $"( {h4} /\\ p = 0 )";
            Proof p0 = Use("mtand", not20, Rw(Hyp(h5, "2 <_ p"), Hyp(h5, "p = 0")));          // -. p = 0
            Proof bi = Use("bitrd", UseS("breq1d", [("R", "||"), ("C", "p")], Hyp(h4, "m = 0")),
                Imp(h4, "0dvds", [Imp(h4, "nn0z", [Hyp(h4, "p e. NN0")])]));             // ( m || p <-> p = 0 )
            Proof no = UseS("pm2.21d", [("ch", "( m = 1 \\/ m = p )")], Use("mtbird", p0, bi));
            Proof zero = Use("ex", no);                                                     // ( m = 0 -> body )
            Proof either = Use("sylib", Hyp(h3, "m e. NN0"), UseS("elnn0", [("A", "m")]));
            Proof b = Use("mpd", either, Use("jaod", inNn, zero));
            Proof cbv = UseS("cbvralvw", [("x", "m"), ("y", "q"), ("A", "NN")], SubBi("m", "q", body));
            Proof bwd = Use("biimtrid", cbv, Use("ex", Use("ralrimiva", b)));
            Thm("lean-infpn-nn0", "For p at least 2, a divisor in NN0 is one in NN (0 divides only 0).", Use("impbid", fwd, bwd));
        }
        // S -> infpn's statement for all N.
        string sBody = $"E. p e. NN0 ( n < p /\\ {Prime0("p")} )";
        string mBody = $"E. j e. NN ( x < j /\\ {PrimeDiv("j")} )";
        Proof sToM;
        {
            string s = InfPrimesNn0;
            string h1 = $"( {s} /\\ x e. NN )";
            Proof xn0 = Imp(h1, "nnnn0", [Hyp(h1, "x e. NN")]);
            Proof ex = Use("mpd", Hyp(h1, s), Imp(h1, "rspcv", [xn0], closed: [SubBi("n", "x", sBody)]));
            string w = ProofKit.Replace($"( n < p /\\ {Prime0("p")} )", "n", "x");
            string h2 = $"( ( x e. NN /\\ p e. NN0 ) /\\ {w} )";
            Proof pn0 = Hyp(h2, "p e. NN0"), two = Hyp(h2, "2 <_ p");
            Proof pre = Imp(h2, "nn0re", [pn0]);
            Proof zlt = Use("ltletrd", Lift(h2, Use("0re")), Lift(h2, Use("2re")), pre, Lift(h2, Use("2pos")), two);
            Proof pnn = Use("mpbir2and", pn0, zlt, Lift(h2, UseS("elnnnn0b", [("N", "p")])));
            Proof allNn = Use("mpbid", Hyp(h2, ProofKit.Replace(PrimeBodyM, "p", "p")), Imp(h2, "lean-infpn-nn0", [pn0, two]));
            Proof pd = Use("mpbird", allNn, Imp(h2, "lean-infpn-div", [pnn], s: [("j", "p")]));
            Proof wit = Imp(h2, "rspcev", [pnn, Use("jca", Hyp(h2, "x < p"), pd)], closed: [SubBi("j", "p", $"( x < j /\\ {PrimeDiv("j")} )")]);
            sToM = Use("ralrimiva", Use("mpd", ex, Use("syl", Hyp(h1, "x e. NN"), Use("rexlimdva", Use("ex", wit)))));
        }
        // infpn's statement for all N -> S.
        Proof mToS;
        {
            string mAll = InfpnAll;
            string h1 = $"( {mAll} /\\ n e. NN0 )";
            Proof n1 = Imp(h1, "nn0p1nn", [Hyp(h1, "n e. NN0")]);
            Proof ex = Use("mpd", Hyp(h1, mAll), Imp(h1, "rspcv", [n1], closed: [SubBi("x", "( n + 1 )", mBody)]));
            string w = $"( ( n + 1 ) < j /\\ {PrimeDiv("j")} )";
            string h2 = $"( ( n e. NN0 /\\ j e. NN ) /\\ {w} )";
            Proof jnn = Hyp(h2, "j e. NN"), jn0 = Imp(h2, "nnnn0", [jnn]), jre = Imp(h2, "nnre", [jnn]);
            Proof nre = Imp(h2, "nn0re", [Hyp(h2, "n e. NN0")]);
            Proof n1b = Imp(h2, "nn0p1nn", [Hyp(h2, "n e. NN0")]), n1re = Imp(h2, "nnre", [n1b]);
            Proof lt = Hyp(h2, "( n + 1 ) < j");
            Proof nlt = Use("lttrd", nre, n1re, jre, Use("ltp1d", nre), lt);
            Proof oneLt = Use("lelttrd", Lift(h2, Use("1re")), n1re, jre, Imp(h2, "nnge1", [n1b]), lt);
            Proof le2 = Rw(Use("mpbid", oneLt, Imp(h2, "nn0ltp1le", [Lift(h2, Use("1nn0")), jn0])), Lift(h2, Use("1p1e2")));
            Proof allNn = Use("mpbid", Hyp(h2, PrimeDiv("j")), Imp(h2, "lean-infpn-div", [jnn]));
            Proof all0 = Use("mpbird", allNn, Imp(h2, "lean-infpn-nn0", [jn0, le2], s: [("p", "j")]));
            Proof wit = Imp(h2, "rspcev", [jn0, Use("jca", nlt, Use("jca", le2, all0))], closed: [SubBi("p", "j", $"( n < p /\\ {Prime0("p")} )")]);
            mToS = Use("ralrimiva", Use("mpd", ex, Use("syl", Hyp(h1, "n e. NN0"), Use("rexlimdva", Use("ex", wit)))));
        }
        Thm("lean-infpn-iff", "The restated statement of infinitude_of_primes is equivalent to set.mm's infpn, for every N.", Use("impbii", sToM, mToS));
        Proof m = Use("rgen", UseS("infpn", [("N", "x"), ("j", "j"), ("k", "k")]));
        Thm("lean-infpn-s", "Cross-check: set.mm's own infpn proves the restated statement of infinitude_of_primes, through lean-infpn-iff.",
            Use("mpbir", m, Ax("lean-infpn-iff")));
    }

    /// <summary>
    /// Task E step 2: set.mm's infpn from Lean's proof of Headline.infinitude_of_primes. The Lean theorem, proved through
    /// the model (lean-thm-Headline.infinitude_of_primes, for each n in the model's Nat), gives the model's ∀ by ralrimiva
    /// and lean-prop; lean-nat-infprimes-stmt turns that into S over NN0, lean-infpn-iff into infpn's statement for every N,
    /// and rspcv takes N. lean-infpn-setmm is the same statement from set.mm's own infpn. With the lowered tower, the
    /// universe hypothesis is discharged as well: lean-zfc-infpn is infpn's statement, token for token, in plain ZFC.
    /// Needs PrimeBridge and the Lean theorem (Restate) first.
    /// </summary>
    public void Infpn(TheoremTranslator tt)
    {
        string h = $"U e. {D}";
        string stmt = string.Join(' ', Db["lean-nat-infprimes-stmt"].Expr.Symbols);
        string lhs = _k.Sides(_k.Split(stmt).X).L;                                    // (/) e. if ( A. x e. N (/) e. BODY , 1o , (/) )
        string cond = _pr.Render(ProofKit.Child(ProofKit.Child(_k.Wff(lhs), "B"), "ph"));
        string x = _pr.Render(ProofKit.Child(_k.Wff(cond), "x"));
        // The Lean theorem at a fresh variable z: in neither its statement nor a $d pair with A or U, so A := z is a
        // substitution the checkers accept. Its translation names bound variables its own way, so the ∀ built from it
        // is alpha-equivalent to the statement's, not equal: Model.AlphaEq bridges the two.
        const string thmLabel = "lean-thm-Headline.infinitude_of_primes";
        Statement thm = Db[thmLabel];
        string thmText = string.Join(' ', thm.Expr.Symbols);
        var blocked = new HashSet<string>(thmText.Split(' '));
        foreach (var (a, b) in thm.Distinct)
        {
            if (a is "A" or "U") blocked.Add(b);
            if (b is "A" or "U") blocked.Add(a);
        }
        string z = Enumerable.Reverse(Letters).First(l => !blocked.Contains(l) && l != x);
        Proof inst = UseS(thmLabel, [("U", "U"), ("A", z)]);                          // ( ( U e. D /\ z e. N ) -> (/) e. BODY_z )
        Proof all = Use("ralrimiva", inst);                                           // ( U e. D -> A. z e. N (/) e. BODY_z )
        string condZ = _k.Split(ProofKit.Of(all)).X;
        Proof inIfZ = Use("sylibr", all, UseS("lean-prop", [("ph", condZ)]));
        string ifZ = $"if ( {condZ} , 1o , (/) )", ifX = $"if ( {cond} , 1o , (/) )";
        Proof inIf = Use("eleqtrd", inIfZ, Lift(h, tt.Model.AlphaEq(ifZ, ifX)));
        Proof s = Use("mpbid", inIf, Ax("lean-nat-infprimes-stmt"));                  // ( U e. D -> S )
        Proof m = Use("sylib", s, Ax("lean-infpn-iff"));                              // ( U e. D -> A. x e. NN … )
        string mBody = $"E. j e. NN ( x < j /\\ {PrimeDiv("j")} )";
        Proof r = UseS("rspcv", [("x", "x"), ("A", "N"), ("B", "NN")], SubBi("x", "N", mBody));
        Proof p = Use("syl", m, Use("com12", r));
        string infpn = string.Join(' ', Db["infpn"].Expr.Symbols);
        if (_k.Split(ProofKit.Of(p)).X != infpn)
        {
            throw new InvalidOperationException($"lean-infpn came out as {ProofKit.Of(p)}, not ( U -> {infpn} )");
        }
        Thm("lean-infpn", "set.mm's infpn, from Lean's proof of Headline.infinitude_of_primes through the model and the bridges.", p);
        Thm("lean-infpn-setmm", "The statement of lean-infpn, from set.mm's own proof of infpn: a second, independent proof.",
            Lift(h, UseS("infpn", [("N", "N"), ("j", "j"), ("k", "k")])));
        if (_lowered)
        {
            tt.Model.EnsureWitness();
            var w = new TowerWitness(_pr, _k, (l, c, q) => Thm(l, c, q));
            w.Ensure(tt.Model.TowerCondition("f"));
            tt.Model.PlainZfc.Add("lean-zfc-infpn (Headline.infinitude_of_primes as infpn)");
            Thm("lean-zfc-infpn", "set.mm's infpn in plain ZFC, from Lean's proof: lean-infpn with the universe hypothesis discharged by lean-wit-tw. No universe axiom.",
                w.Discharge("lean-infpn"));
        }
    }
}

