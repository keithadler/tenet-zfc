-- Two independent refusals in one proof: an axiom of the user's has no typing lemma, so each of a1 and a2 is refused.
-- Without TENET_KEEP_GOING the run stops at the first; with it, both are listed and nothing is written.
namespace KeepGoing

axiom a1 : 1 = 1
axiom a2 : 2 = 2

theorem both : 1 = 1 ∧ 2 = 2 := ⟨a1, a2⟩

end KeepGoing
