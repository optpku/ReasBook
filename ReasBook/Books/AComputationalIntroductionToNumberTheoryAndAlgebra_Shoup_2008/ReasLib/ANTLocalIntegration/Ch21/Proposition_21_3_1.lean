/-
Authors: Yankun Wang
-/

module

public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch21.Theorem_21_3_1
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch21.Theorem_21_3_4_AksProcedure
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch21.Remark_21_2_1_Admissibility
import all AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch21.Remark_21_2_1_Admissibility
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch21.Definition_21_2_1_PolynomialBound
import all AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch21.Definition_21_2_1_PolynomialBound
import all AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch21.Theorem_21_3_4_AksProcedure
public import Mathlib.Analysis.Asymptotics.Defs

/-!
# Size of the step-2 value of Algorithm AKS (Shoup, Proposition 21.3.1)

Shoup, §21.2.1 "Running time analysis", after Theorem 21.2 (numbered Theorem 21.3.1 here):
the value `r` found in step 2 of Algorithm AKS — which need not be prime — satisfies
`r = O(len(n)^5)`, where `len(n) = Nat.size n`.

The step-2 value is the concrete selector `AKS.aksAdmissibleR n` (the least admissible `r` in the
scan range `2, …, n`, or `0` when the range contains none), and step-2 admissibility is the
prime-free predicate `AKS.IsAdmissible` of `Ch21.Remark_21_2_1_Admissibility`, whose order
threshold is `4 * Nat.size n ^ 2`. The bound follows from Theorem 21.3.1
(`AKS.leastPrime_le_mul_size_sq`) applied with that threshold: the least admissible candidate is at
most the least *good prime* for the same threshold, which is `O(m^2 * len(n))` with
`m = 4 * Nat.size n ^ 2`.

The source's `O(len(n)^5)` is stated in mathlib's asymptotic form
`(fun n ↦ (aksAdmissibleR n : ℝ)) =O[atTop] fun n ↦ (Nat.size n : ℝ)^5` on all `n : ℕ`; the source
regime `n ≥ 2` differs only by the finite initial segment `n < 2`. No primality of `n` or of `r`
is assumed.
-/

public section

open Filter Asymptotics
open scoped Asymptotics

namespace AKS

private theorem exists_aksAdmissibleR_size_bound :
    ∃ C : ℕ, ∀ n : ℕ, 2 ≤ n → aksAdmissibleR n ≤ C * Nat.size n ^ 5 := by
    obtain ⟨C, hC⟩ := exists_lePrime_le_mul_size_sq
    refine ⟨26*C, fun n hn ↦ ?_⟩
    let s := Nat.size n
    have hs : 0 < s := Nat.size_pos.mpr (by omega)
    have hm : 0 < degreeBound n := by
      change 0 < 4 * s^2
      positivity
    obtain ⟨q, hq, hbound⟩ := hC n (degreeBound n) hn hm
    obtain ⟨hprime, _, hcop, horder⟩ := (isAdmissiblePrime_iff _ _ _).mp hq
    have hqmin := (aksAdmissibleR_spec n hn).2.2.2 q hprime.one_lt
      ((isAdmissible_iff n q).mpr (Or.inr ⟨hcop,horder⟩))
    have hms : degreeBound n+1 ≤ 5*s^2 := by
      change 4*s^2+1 ≤ 5*s^2
      have h : 0 < s^2 := by positivity
      omega
    have hconst : C ≤ C*s^5 := by
      have hs5 : 1 ≤ s^5 := Nat.succ_le_of_lt (show 0 < s^5 by positivity)
      simpa only [mul_one] using Nat.mul_le_mul_left C hs5
    have hsize : aksAdmissibleR n ≤ 26*C*s^5 := by
      calc
        _ ≤ C + C*s*(degreeBound n+1)^2 := hqmin.trans hbound
        _ ≤ C*s^5 + C*s*(5*s^2)^2 := Nat.add_le_add hconst
          (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hms 2))
        _ = _ := by ring
    exact hsize

/-- Proposition 21.3.1 (Shoup, §21.2.1): from Theorem 21.3.1 it follows that the value
`r = AKS.aksAdmissibleR n` found in step 2 of Algorithm AKS — which need not be prime — satisfies
`r = O(len(n)^5)`, where `len(n) = Nat.size n`. That is,
`(fun n ↦ (aksAdmissibleR n : ℝ)) =O[atTop] fun n ↦ (Nat.size n : ℝ)^5`. The estimate holds on
the filter `atTop` of all `n : ℕ`, which differs from the source regime `n ≥ 2` only on the finite
initial segment `n < 2`. -/
public theorem aksAdmissibleR_isBigO_size_pow_five :
    (fun n : ℕ ↦ (aksAdmissibleR n : ℝ)) =O[atTop] fun n : ℕ ↦ (Nat.size n : ℝ) ^ 5 :=
  by
    obtain ⟨C, hC⟩ := exists_aksAdmissibleR_size_bound
    rw [Asymptotics.isBigO_iff]
    refine ⟨(C : ℝ), Filter.eventually_atTop.2 ⟨2, fun n hn ↦ ?_⟩⟩
    rw [Real.norm_of_nonneg (Nat.cast_nonneg _),
      Real.norm_of_nonneg (pow_nonneg (Nat.cast_nonneg _) _)]
    exact_mod_cast hC n hn

/-- The least admissible candidate inherits the uniform bound. -/
public theorem isBigO_of_isAdmissible (r : ℕ → ℕ)
    (h : ∀ n : ℕ, 2 ≤ n → 1 < r n ∧ IsAdmissible n (r n))
    (hleast : ∀ n : ℕ, 2 ≤ n → ∀ s : ℕ, 1 < s → IsAdmissible n s → r n ≤ s) :
    (fun n : ℕ ↦ (r n : ℝ)) =O[atTop] fun n : ℕ ↦ (Nat.size n : ℝ) ^ 5 := by
  obtain ⟨C, hC⟩ := exists_aksAdmissibleR_size_bound
  rw [Asymptotics.isBigO_iff]
  refine ⟨(C : ℝ), Filter.eventually_atTop.2 ⟨2, fun n hn ↦ ?_⟩⟩
  obtain ⟨hlo, _, hadm, _⟩ := aksAdmissibleR_spec n hn
  rw [Real.norm_of_nonneg (Nat.cast_nonneg _),
    Real.norm_of_nonneg (pow_nonneg (Nat.cast_nonneg _) _)]
  exact_mod_cast (hleast n hn _ hlo hadm).trans (hC n hn)

/-- Specification of the `0` fallback of the step-2 selector: `AKS.aksAdmissibleR n = 0` exactly
when the scan range `2, …, n` contains no step-2 admissible candidate `r`. -/
public theorem aksAdmissibleR_eq_zero_iff (n : ℕ) :
    aksAdmissibleR n = 0 ↔ ¬ ∃ r ∈ Finset.Icc 2 n, IsAdmissible n r := by
  by_cases hn : 2 ≤ n
  · obtain ⟨hlo, hhi, hadm, _⟩ := aksAdmissibleR_spec n hn
    have hnonzero : aksAdmissibleR n ≠ 0 := by omega
    have hex : ∃ r ∈ Finset.Icc 2 n, IsAdmissible n r :=
      ⟨aksAdmissibleR n, Finset.mem_Icc.mpr ⟨hlo, hhi⟩, hadm⟩
    exact iff_of_false hnonzero (not_not_intro hex)
  · have hsmall : aksAdmissibleR n = 0 := by
      have hfuel : n - 1 = 0 := by omega
      simp [aksAdmissibleR, hfuel, scanAdmissible]
    refine iff_of_true hsmall ?_
    rintro ⟨r, hr, _⟩
    exact hn ((Finset.mem_Icc.mp hr).1.trans (Finset.mem_Icc.mp hr).2)

/-- Explicit-constant companion of Proposition 21.3.1: the step-2 value
`r = AKS.aksAdmissibleR n` is polynomially bounded in `len(n) = Nat.size n` in the sense of
`AKS.IsPolynomialInLen` (with exponent `5` and an explicit constant). This is the form consumed by
the running-time analysis of Section 21.2.1. No primality of `n` or of `aksAdmissibleR n` is
assumed. -/
public theorem aksAdmissibleR_isPolynomialInLen : IsPolynomialInLen aksAdmissibleR := by
  obtain ⟨C, hC⟩ := exists_aksAdmissibleR_size_bound
  refine ⟨5, (C : ℝ), fun n hn ↦ ?_⟩
  exact_mod_cast hC n hn

end AKS
