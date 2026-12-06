/-
Authors: Yankun Wang
-/

module

public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch5.Definition_5_9_1
public import Mathlib.NumberTheory.PrimeCounting
public import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-!
# Sophie Germain prime count `π*(x)` (`Notation 5.9.1` foundation)

This foundation owns the concrete counting datum behind the source's notation `π*(x)`, "the number
of Sophie Germain primes up to `x`" (§5.5.5). Definition 5.9.1 supplies the predicate
`Nat.SophieGermainPrime`; here that predicate is filtered against mathlib's canonical finite set of
primes `Nat.primesLE`, mirroring the `Nat.primesLE` / `Nat.primeCounting` pair in
`Mathlib.NumberTheory.PrimeCounting`.

`Nat.sophieGermainPrimesLE n` is the `Finset ℕ` of Sophie Germain primes `≤ n` and
`Nat.sophieGermainCounting n` is its cardinality. The real-indexed view
`Nat.sophieGermainCountingReal` reads the count at `⌊x⌋₊`, the same convention as
`Nat.primeCountingReal`, so the later §5.5.5 items (Conjecture 5.9.2 and the density discussion)
can consume `π*` directly as a function `ℝ → ℕ`.

Membership, the cardinality and prime-counting bridges, monotonicity, the vanishing
characterization, and the small concrete values are recorded here so that consumers never unfold
the filter or the floor by hand.
-/

open scoped Nat.Prime

namespace Nat

@[expose] public section

/-- Decidability of `Nat.SophieGermainPrime`, obtained by unfolding the defining conjunction of two
primality conditions. Registered so that `Finset.filter Nat.SophieGermainPrime` elaborates. -/
instance decidablePredSophieGermainPrime : DecidablePred SophieGermainPrime :=
  fun p ↦ inferInstanceAs (Decidable (Nat.Prime p ∧ Nat.Prime (2 * p + 1)))

/-- The Sophie Germain primes up to `n`, i.e. the primes `p ≤ n` for which `2 * p + 1` is also
prime, as a `Finset ℕ`. This is the concrete set behind the source's "number of Sophie Germain
primes up to `x`", obtained by filtering mathlib's canonical `Nat.primesLE n` by the
Definition 5.9.1 predicate `Nat.SophieGermainPrime`. -/
def sophieGermainPrimesLE (n : ℕ) : Finset ℕ := (primesLE n).filter SophieGermainPrime

/-- Membership specification for `Nat.sophieGermainPrimesLE`: `p` is a Sophie Germain prime `≤ n`
exactly when `p ≤ n` and `p` is a Sophie Germain prime, mirroring mathlib's `Nat.mem_primesLE`. -/
theorem mem_sophieGermainPrimesLE {n p : ℕ} :
    p ∈ sophieGermainPrimesLE n ↔ p ≤ n ∧ SophieGermainPrime p :=
  sorry

/-- The number `π*(n)` of Sophie Germain primes up to `n`, i.e. the cardinality of
`Nat.sophieGermainPrimesLE n`. This is the source's count "the number of Sophie Germain primes up to
`x`" at the natural-number index `n`. -/
def sophieGermainCounting (n : ℕ) : ℕ := (sophieGermainPrimesLE n).card

/-- Defining unfolding of `Nat.sophieGermainCounting`: the count is the cardinality of the Sophie
Germain primes `≤ n`, i.e. of `(Nat.primesLE n).filter Nat.SophieGermainPrime`. This is the normal
form for rewriting the count into the canonical filtered-finset representation. -/
theorem sophieGermainCounting_def (n : ℕ) :
    sophieGermainCounting n = ((primesLE n).filter SophieGermainPrime).card :=
  sorry

/-- The count `Nat.sophieGermainCounting n` equals the cardinality of the extensional finset
`Nat.sophieGermainPrimesLE n`, so the "number of Sophie Germain primes" reading and the concrete
filtered object agree. -/
theorem sophieGermainCounting_eq_card (n : ℕ) :
    sophieGermainCounting n = (sophieGermainPrimesLE n).card :=
  sorry

/-- The Sophie Germain prime count is bounded by the prime count: `π*(n) ≤ π(n)`, since every
Sophie Germain prime is prime. The Sophie Germain primes `≤ n` form a sub-finset of
`Nat.primesLE n`, whose cardinality is mathlib's `Nat.primeCounting`. -/
theorem sophieGermainCounting_le_primeCounting (n : ℕ) :
    sophieGermainCounting n ≤ primeCounting n :=
  sorry

/-- Monotonicity of the Sophie Germain prime count `Nat.sophieGermainCounting`: the count is
nondecreasing in `n`, since "up to `n`" grows with `n`; this mirrors mathlib's
`Nat.monotone_primeCounting`. -/
theorem monotone_sophieGermainCounting : Monotone sophieGermainCounting :=
  sorry

/-- Vanishing characterization of the Sophie Germain prime count: `π*(n) = 0` exactly when no
`p ≤ n` is a Sophie Germain prime. -/
theorem sophieGermainCounting_eq_zero_iff (n : ℕ) :
    sophieGermainCounting n = 0 ↔ ∀ p, p ≤ n → ¬ SophieGermainPrime p :=
  sorry

/-- The real-indexed Sophie Germain prime count `π*(x)`, the number of Sophie Germain primes up to
and including the real number `x ≥ 0`, read as `Nat.sophieGermainCounting` at `⌊x⌋₊`. This is the
same convention as `Nat.primeCountingReal`, so the source's `π*(x)` can head an asymptotic statement
such as Conjecture 5.9.2 without inline casts. -/
noncomputable def sophieGermainCountingReal (x : ℝ) : ℕ := sophieGermainCounting ⌊x⌋₊

/-- Defining unfolding of `Nat.sophieGermainCountingReal`: the real-indexed count is
`Nat.sophieGermainCounting` evaluated at the floor `⌊x⌋₊`, the bridge used to transport the
`ℕ`-indexed lemmas to the real-indexed surface. -/
theorem sophieGermainCountingReal_def (x : ℝ) :
    sophieGermainCountingReal x = sophieGermainCounting ⌊x⌋₊ :=
  sorry

/-- The real-indexed Sophie Germain prime count agrees with the natural-number count on natural
values: for `n : ℕ`, `π*(n) = π*(↑n)`. -/
theorem sophieGermainCounting_eq_sophieGermainCountingReal (n : ℕ) :
    sophieGermainCountingReal (n : ℝ) = sophieGermainCounting n :=
  sorry

/-- Smallest value: `π*(0) = 0`, since there is no Sophie Germain prime `≤ 0`. -/
theorem sophieGermainCountingReal_zero : sophieGermainCountingReal 0 = 0 :=
  sorry

/-- First value: `π*(2) = 1`, since `2` is the only Sophie Germain prime `≤ 2`. -/
theorem sophieGermainCountingReal_two : sophieGermainCountingReal 2 = 1 :=
  sorry

/-- Second value: `π*(3) = 2`, since `2` and `3` are the Sophie Germain primes `≤ 3`. -/
theorem sophieGermainCountingReal_three : sophieGermainCountingReal 3 = 2 :=
  sorry

/-- Third value: `π*(5) = 3`, since `2`, `3`, and `5` are the Sophie Germain primes `≤ 5`. -/
theorem sophieGermainCountingReal_five : sophieGermainCountingReal 5 = 3 :=
  sorry

/-- Plateaus at `5` and `7`: `π*(7) = 3`, since `5` is the largest Sophie Germain prime `≤ 7` and
the next one, `11`, is still above `7`. -/
theorem sophieGermainCountingReal_seven : sophieGermainCountingReal 7 = 3 :=
  sorry

/-- Fourth value: `π*(11) = 4`, since `2`, `3`, `5`, and `11` are the Sophie Germain primes
`≤ 11`. -/
theorem sophieGermainCountingReal_eleven : sophieGermainCountingReal 11 = 4 :=
  sorry

end

end Nat
