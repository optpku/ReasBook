/-
Authors: Yankun Wang
-/

module

public import Mathlib.NumberTheory.Bertrand
public import Mathlib.NumberTheory.PrimeCounting

/-!
# Interval primes in `(m, 2 * m)` (`Definition 5.2.1` foundation)

This foundation module owns the concrete prime-counting datum behind Bertrand's postulate
(Definition 5.2.1): the primes strictly between `m` and `2 * m` and their count.
`Nat.primesBetween m` is the `Finset ℕ` of primes `p` with `m < p ≤ 2 * m`, built by filtering
mathlib's canonical `Nat.primesLE`, and `Nat.primeCountBetween m` is its cardinality. The
real-valued lift `Nat.primeCountBetweenReal` presents the same count as a function `ℕ → ℝ`, the
shape in which the source's `Ω(m / log m)` order statement is phrased.

Membership, the count as a `Nat.primeCounting` difference, and monotonicity of the count are
recorded here so that the later §5.2 items (Bertrand's postulate and its `Ω(m / log m)`
strengthening) can import them directly without pulling in this item's source-facing API.
-/

open scoped Nat.Prime

namespace Nat

@[expose] public section

/-- The primes between `m` and `2 * m`, i.e. the primes `p` with `m < p ≤ 2 * m`, as a
`Finset ℕ`. This is the concrete object behind the source's "how many primes there are between
`m` and `2m`"; it mirrors mathlib's `Nat.primesLE` by filtering the primes `≤ 2 * m` further by
`m < p`. -/
def primesBetween (m : ℕ) : Finset ℕ := (primesLE (2 * m)).filter (fun p ↦ m < p)

/-- Membership specification for `Nat.primesBetween`: `p` lies between `m` and `2 * m` as a prime,
i.e. `m < p`, `p ≤ 2 * m`, and `p` is prime. -/
theorem mem_primesBetween {m p : ℕ} :
    p ∈ primesBetween m ↔ m < p ∧ p ≤ 2 * m ∧ p.Prime := by
  simp only [primesBetween, Finset.mem_filter, mem_primesLE]
  tauto

/-- The cardinality of `Nat.primesBetween m` is the difference `(primesLE (2 * m)).card -
(primesLE m).card` of the two canonical prime-finset cardinalities, since the primes `≤ 2 * m`
split into those `≤ m` and those in the interval `(m, 2 * m]`. -/
theorem primesBetween_card_eq (m : ℕ) :
    (primesBetween m).card = (primesLE (2 * m)).card - (primesLE m).card := by
  let s := primesLE (2 * m)
  have hfilter : (s.filter fun p ↦ ¬ m < p) = primesLE m := by
    ext p
    simp only [s, Finset.mem_filter, mem_primesLE]
    constructor
    · rintro ⟨⟨_, hp⟩, h⟩
      exact ⟨by omega, hp⟩
    · rintro ⟨h, hp⟩
      exact ⟨⟨by omega, hp⟩, by omega⟩
  have hcards := Finset.card_filter_add_card_filter_not (s := s) (fun p : ℕ ↦ m < p)
  rw [hfilter] at hcards
  exact Nat.eq_sub_of_add_eq hcards

/-- The number of primes between `m` and `2 * m`, i.e. the cardinality of `Nat.primesBetween m`.
This is the source's count of "the number of such primes", the quantity whose `Ω(m / log m)` order
is asserted in Definition 5.2.1 and proved as the stronger half of Theorem 5.8. -/
noncomputable def primeCountBetween (m : ℕ) : ℕ := (primesLE (2 * m)).card - (primesLE m).card

/-- The defining unfolding of `Nat.primeCountBetween`: the interval prime count is the difference
`(primesLE (2 * m)).card - (primesLE m).card` of the two canonical prime-finset cardinalities, the
normal form for rewriting the count into its filtered-`Nat.primesLE` representation. -/
theorem primeCountBetween_def (m : ℕ) :
    primeCountBetween m = (primesLE (2 * m)).card - (primesLE m).card := by
  unfold primeCountBetween
  rfl

/-- The count `Nat.primeCountBetween m` equals the cardinality of the extensional finset
`Nat.primesBetween m`, so the "how many primes" reading and the concrete interval object agree. -/
theorem primeCountBetween_eq_card_primesBetween (m : ℕ) :
    primeCountBetween m = (primesBetween m).card := by
  rw [primeCountBetween_def, primesBetween_card_eq]

/-- The count `Nat.primeCountBetween m` is the difference `π (2 * m) - π m` of the canonical prime
counter `Nat.primeCounting`, the standard way of reading the number of primes in `(m, 2 * m]`. -/
theorem primeCountBetween_eq_primeCounting (m : ℕ) :
    primeCountBetween m = π (2 * m) - π m := by
  simp only [primeCountBetween_def, primesLE_card_eq_primeCounting]

/-- The real-valued lift of the interval prime count, presenting `Nat.primeCountBetween` as a
function `ℕ → ℝ`. This is the shape in which the source's `Ω(m / log m)` order statement is
phrased, so the order relation can be applied without repeating the `ℕ → ℝ` cast. -/
noncomputable def primeCountBetweenReal (m : ℕ) : ℝ := (primeCountBetween m : ℝ)

/-- The defining unfolding of `Nat.primeCountBetweenReal`: the real-valued interval prime count is
the `ℕ → ℝ` cast of `Nat.primeCountBetween`. -/
theorem primeCountBetweenReal_def (m : ℕ) :
    primeCountBetweenReal m = (primeCountBetween m : ℝ) :=
  sorry

/-- Monotonicity of the interval prime count `Nat.primeCountBetween`: the count is nondecreasing in
`m`, since the interval `(m, 2 * m]` grows with `m`. -/
theorem monotone_primeCountBetween : Monotone primeCountBetween :=
  sorry

end

end Nat
