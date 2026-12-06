/-
Authors: Yankun Wang
-/

module

public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch5.Definition_5_8_1
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch5.Notation_5_1_1
public import Mathlib.NumberTheory.PrimeCounting

/-!
# The count π(x; d, a) of primes up to x in a residue class

Shoup, *A Computational Introduction to Number Theory and Algebra*, §5.5.4 ("Primes in arithmetic
progressions"): for `d > 0`, `gcd(a, d) = 1`, the function `π(x; d, a)` denotes the number of primes
`p` up to `x` with `p ≡ a (mod d)`. This count is the concrete datum consumed by Theorems 5.20 and
5.21 (Dirichlet's theorem in arithmetic progressions and its asymptotic form).

This module owns that count as `Nat.primesInAP x d a`, a plain `ℕ`-valued cardinal of the primes
`≤ ⌊x⌋₊` lying in the residue class `a` modulo `d`, following the real-indexed convention of
`Nat.primeCountingReal` (`π(x) = Nat.primeCounting ⌊x⌋₊`). Its defining unfolding, membership
characterization, residue-class cardinal reading, and monotonicity in `x` are recorded here so that
later §5.5.4 items can import this module directly.
-/

namespace Nat

@[expose] public section

/-- The count `π(x; d, a)` of §5.5.4: the number of primes `p` up to and including the real number
`x` that are congruent to `a` modulo `d`. It is read through the floor convention of
`Nat.primeCountingReal`, `π(x) = Nat.primeCounting ⌊x⌋₊`, as the `Finset.card` of the primes
`≤ ⌊x⌋₊` lying in the residue class of `a` modulo `d`. -/
noncomputable def primesInAP (x : ℝ) (d : ℕ) (a : ℕ) : ℕ :=
  ((primesLE ⌊x⌋₊).filter fun p ↦ p ≡ a [MOD d]).card

/-- The defining unfolding of `Nat.primesInAP`: the residue-class prime count is the cardinal of
the primes `≤ ⌊x⌋₊` filtered by the congruence `p ≡ a [MOD d]`, the normal form for rewriting the
count into its filtered-`Nat.primesLE` representation. -/
theorem primesInAP_def (x : ℝ) (d : ℕ) (a : ℕ) :
    primesInAP x d a = ((primesLE ⌊x⌋₊).filter fun p ↦ p ≡ a [MOD d]).card :=
  sorry

/-- Membership specification of `Nat.primesInAP`: a natural number `p` is among the primes counted
by `π(x; d, a)` exactly when it is prime, satisfies `p ≤ ⌊x⌋₊`, and lies in the source's residue
class `p ≡ a (mod d)`. -/
theorem mem_primesInAP {x : ℝ} {d a p : ℕ} :
    p ∈ (primesLE ⌊x⌋₊).filter (fun q ↦ q ≡ a [MOD d]) ↔
      p.Prime ∧ p ≤ ⌊x⌋₊ ∧ p ≡ a [MOD d] :=
  sorry

/-- Source-prose bridge for `Nat.primesInAP`: the count `π(x; d, a)` is the cardinal of the set of
primes `p` up to `x` that are congruent to `a` modulo `d`, recovering the source description
"the number of primes `p` up to `x` with `p ≡ a (mod d)`" from the `Finset.card` definition. -/
theorem primesInAP_eq_card_filter (x : ℝ) (d : ℕ) (a : ℕ) :
    primesInAP x d a = ((primesLE ⌊x⌋₊).filter fun p ↦ p ≡ a [MOD d]).card :=
  sorry

/-- Monotonicity of `Nat.primesInAP` in the real bound `x`: increasing the bound can only add
primes to the count, so `x ↦ π(x; d, a)` is monotone. This is the order-theoretic tool used to
transport the finite count to the real asymptotic `x → ∞`. -/
theorem primesInAP_mono (d a : ℕ) : Monotone fun x : ℝ ↦ primesInAP x d a :=
  sorry

end

end Nat
