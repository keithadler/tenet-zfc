/-
The infinitude of primes from mathlib's own proof (docs/mathlib.md): `Nat.exists_infinite_primes`, Euclid's theorem
in `Mathlib/Data/Nat/Prime/Infinite.lean` (mathlib v4.36.0, Lean 4.36.0), restated with `examples/Primes.lean`'s
`Headline.Prime`, so that the bridges of docs/bridges.md (`lean-nat-infprimes-stmt`, `lean-infpn-iff`) carry it to
set.mm's `infpn` unchanged.

mathlib's `Nat.Prime p` is `Irreducible p` in the monoid `ℕ`; the two facts used here, `Nat.Prime.two_le` and
`Nat.Prime.eq_one_or_self_of_dvd`, are mathlib's own lemmas from `Irreducible` to the elementary statement. Nothing is
proved here but the repackaging: the mathematics is mathlib's.

This file is compiled against mathlib on a runner (.github/workflows/mathlib-survey.yml), not in this repository.
-/
import Mathlib.Data.Nat.Prime.Infinite

namespace Headline

/-- `p` is prime: at least 2, and divisible only by 1 and itself (as in `examples/Primes.lean`). -/
def Prime (p : Nat) : Prop := 2 ≤ p ∧ ∀ m : Nat, m ∣ p → m = 1 ∨ m = p

/-- mathlib's `Nat.exists_infinite_primes` at `n + 1`: a prime above `n`. -/
theorem infinitude_of_primes (n : Nat) : ∃ p, n < p ∧ Headline.Prime p :=
  match Nat.exists_infinite_primes (n + 1) with
  | ⟨p, hp, pp⟩ => ⟨p, hp, pp.two_le, pp.eq_one_or_self_of_dvd⟩

end Headline
