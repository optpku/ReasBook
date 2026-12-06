/-
Authors: Yankun Wang
-/

module

public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch5.Theorem_5_7_1_NthPrime
public import Mathlib.NumberTheory.Primorial
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-!
# Primorials over the first `k` primes

For a positive integer `k`, the source of Exercise 5.3.1 denotes by `P_k` the product
`p₁ p₂ ⋯ p_k` of the first `k` primes, where `p₁ = 2, p₂ = 3, …` is the book's one-indexed
prime sequence. This module owns that concrete datum as `Nat.primorialNth k`, a natural number,
together with the product bridges, positivity, and growth facts used by the asymptotic
statement of the exercise.

`Nat.primorialNth k` is `Nat.primorial (Nat.nthPrimeOneIndexed k)`, the product of the primes
at most `p_k`, i.e. exactly `p₁ ⋯ p_k`; in particular `Nat.primorialNth 0 = 1` is the empty
product, so the source's positive-indexed `P_k` is `Nat.primorialNth k` for `k ≥ 1`.

No proof is written in this stage; every theorem body is `:= sorry`.
-/

@[expose] public section

open Filter Finset

namespace Nat

/-- The product `P_k = p₁ p₂ ⋯ p_k` of the first `k` primes, using the book's one-indexed primes
`Nat.nthPrimeOneIndexed`: `Nat.primorial (Nat.nthPrimeOneIndexed k)` is the product of the primes
`≤ p_k`. For `k = 0` this is the empty product `1`. -/
noncomputable def primorialNth (k : ℕ) : ℕ := primorial (nthPrimeOneIndexed k)

/-- Unfolding bridge: `P_k = Nat.primorial p_k`, the product of the primes `≤ p_k`. -/
theorem primorialNth_eq_primorial_nthPrimeOneIndexed (k : ℕ) :
    primorialNth k = primorial (nthPrimeOneIndexed k) :=
  sorry

/-- The source phrase "product of the first `k` primes": `P_k = ∏ i ∈ Icc 1 k, p_i`. -/
theorem primorialNth_eq_prod_Icc (k : ℕ) :
    primorialNth k = ∏ i ∈ Icc 1 k, nthPrimeOneIndexed i :=
  sorry

/-- The variant of `Nat.primorialNth_eq_prod_Icc` over `range k`:
`P_k = ∏ i ∈ range k, p_{i+1}`, i.e. of the first `k` primes. -/
theorem primorialNth_eq_prod_range (k : ℕ) :
    primorialNth k = ∏ i ∈ range k, nthPrimeOneIndexed (i + 1) :=
  sorry

/-- Primorials are positive: `0 < P_k`. In particular `P_k` has a real logarithm. -/
theorem primorialNth_pos (k : ℕ) : 0 < primorialNth k :=
  sorry

/-- For every positive index, `P_k` is at least `2`: `1 < P_k` for `1 ≤ k`. -/
theorem primorialNth_one_lt {k : ℕ} (hk : 1 ≤ k) : 1 < primorialNth k :=
  sorry

/-- Growth of primorials: `P_k → ∞` as `k → ∞`, since `P_k ≥ p_k → ∞`. -/
theorem primorialNth_tendsto_atTop : Tendsto (fun k : ℕ ↦ primorialNth k) atTop atTop :=
  sorry

/-- Well-definedness of the Exercise 5.3.1 denominator: eventually `log log P_k > 0`, so
`P_k / log log P_k` is a well-behaved positive real for all large `k`. -/
theorem primorialNth_log_log_pos :
    ∀ᶠ k : ℕ in atTop, 0 < Real.log (Real.log (primorialNth k : ℝ)) :=
  sorry

/-- The Euler product over the first `k` primes: `∏ i ∈ Icc 1 k, (1 - 1/p_i)`, the ratio of the
totient of the primorial to the primorial. -/
noncomputable def prodOneSubPrimorial (k : ℕ) : ℝ :=
  ∏ i ∈ Icc 1 k, (1 - 1 / (nthPrimeOneIndexed i : ℝ))

/-- Unfolding bridge for `Nat.prodOneSubPrimorial`:
`∏ i ∈ Icc 1 k, (1 - 1/p_i)`. -/
theorem prodOneSubPrimorial_def (k : ℕ) :
    prodOneSubPrimorial k = ∏ i ∈ Icc 1 k, (1 - 1 / (nthPrimeOneIndexed i : ℝ)) :=
  sorry

/-- Each factor `1 - 1/p_i` (`p_i ≥ 2`) is at most `1`, so the Euler product is `≤ 1` for every
`k`; in particular `φ(P_k) ≤ P_k`. -/
theorem prodOneSubPrimorial_le_one (k : ℕ) : prodOneSubPrimorial k ≤ (1 : ℝ) :=
  sorry

end Nat
