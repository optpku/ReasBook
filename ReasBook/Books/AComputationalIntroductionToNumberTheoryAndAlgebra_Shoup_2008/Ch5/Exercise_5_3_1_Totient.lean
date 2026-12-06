/-
Authors: Yankun Wang
-/

module

public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch5.Exercise_5_3_1_Primorial
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch5.Theorem_5_3_4
public import Mathlib.Data.Nat.Totient
public import Mathlib.Analysis.Asymptotics.Theta
public import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-!
# Euler's phi on primorials

Euler's phi function on the squarefree primorial `P_k = p₁ ⋯ p_k` satisfies
`φ(P_k) = ∏ i ∈ Icc 1 k, (p_i - 1)`, so that
`φ(P_k) / P_k = ∏ i ∈ Icc 1 k, (1 - 1/p_i)`. Combined with Mertens' theorem
(`Ch5.Theorem_5_3_4`, the source dependency of Exercise 5.3.1) this gives
`φ(P_k) = Θ(P_k / log log P_k)` along `k → ∞`.

The module owns the concrete totient evaluation, the main `Θ` statement
`Nat.primorialNth_totient_isTheta`, its ratio presentation, and the explicit two-sided
constant form. `φ` is mathlib's `Nat.totient`, `log` is `Real.log`, and `Θ` is
`Asymptotics.IsTheta` along `Filter.atTop`.

No proof is written in this stage; every theorem body is `:= sorry`.
-/

@[expose] public section

open Filter Asymptotics Finset

namespace Nat

/-- Concrete evaluation of Euler's phi on a primorial:
`φ(P_k) = ∏ i ∈ Icc 1 k, (p_i - 1)`, the product of `p - 1` over the distinct prime factors
of the squarefree number `P_k`. -/
theorem totient_primorialNth_eq_prod_sub_one (k : ℕ) :
    totient (primorialNth k) = ∏ i ∈ Icc 1 k, (nthPrimeOneIndexed i - 1) :=
  sorry

/-- The totient density of the primorial: `φ(P_k) / P_k = ∏ i ∈ Icc 1 k, (1 - 1/p_i)`, the
Euler product `Nat.prodOneSubPrimorial k` over the first `k` primes. -/
theorem totient_primorialNth_div_primorialNth_eq_prod (k : ℕ) :
    (totient (primorialNth k) : ℝ) / (primorialNth k : ℝ) = prodOneSubPrimorial k :=
  sorry

/-- Exercise 5.3.1, asymptotic core: for `P_k` the product of the first `k` primes, Euler's phi
satisfies `φ(P_k) = Θ(P_k / log log P_k)` along `k → ∞`. -/
theorem primorialNth_totient_isTheta :
    IsTheta atTop (fun k : ℕ ↦ (totient (primorialNth k) : ℝ))
      (fun k : ℕ ↦ (primorialNth k : ℝ) / Real.log (Real.log (primorialNth k : ℝ))) :=
  sorry

/-- Source-facing direction of Exercise 5.3.1: `P_k / log log P_k = Θ(φ(P_k))` along `k → ∞`,
the reversed presentation of `Nat.primorialNth_totient_isTheta`. -/
theorem primorialNth_totient_isTheta_left :
    IsTheta atTop (fun k : ℕ ↦ (primorialNth k : ℝ) / Real.log (Real.log (primorialNth k : ℝ)))
      (fun k : ℕ ↦ (totient (primorialNth k) : ℝ)) :=
  sorry

/-- Euler-product bridge: `φ(P_k) / P_k = Θ(∏ i ∈ Icc 1 k, (1 - 1/p_i))`, i.e. the totient
density is asymptotically the concrete product `Nat.prodOneSubPrimorial`. -/
theorem primorialNth_totient_div_self_isTheta_prodOneSubPrimorial :
    IsTheta atTop (fun k : ℕ ↦ (totient (primorialNth k) : ℝ) / (primorialNth k : ℝ))
      (fun k : ℕ ↦ prodOneSubPrimorial k) :=
  sorry

/-- Ratio presentation of Exercise 5.3.1:
`φ(P_k) / P_k = Θ(1 / log log P_k)` along `k → ∞`. -/
theorem primorialNth_totient_div_self_isTheta :
    IsTheta atTop (fun k : ℕ ↦ (totient (primorialNth k) : ℝ) / (primorialNth k : ℝ))
      (fun k : ℕ ↦ 1 / Real.log (Real.log (primorialNth k : ℝ))) :=
  sorry

/-- Explicit two-sided constant form of Exercise 5.3.1: there are positive real constants
`c₁, c₂` with `c₁ · P_k / log log P_k ≤ φ(P_k) ≤ c₂ · P_k / log log P_k` for all sufficiently
large `k`. -/
theorem primorialNth_totient_isThetaWith :
    ∃ c₁ c₂ : ℝ, 0 < c₁ ∧ 0 < c₂ ∧
      ∀ᶠ k : ℕ in atTop,
        c₁ * ((primorialNth k : ℝ) / Real.log (Real.log (primorialNth k : ℝ))) ≤
            (totient (primorialNth k) : ℝ) ∧
          (totient (primorialNth k) : ℝ) ≤
            c₂ * ((primorialNth k : ℝ) / Real.log (Real.log (primorialNth k : ℝ))) :=
  sorry

end Nat
