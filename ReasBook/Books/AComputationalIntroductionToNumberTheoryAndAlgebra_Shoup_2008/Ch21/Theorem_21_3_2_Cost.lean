/-
Authors: Yankun Wang
-/

module

public import Mathlib.Data.Nat.Size
public import Mathlib.Data.Nat.Sqrt
public import Mathlib.Data.Finset.Interval
public import Mathlib.Data.Nat.GCD.Basic
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch21.Theorem_21_3_4_AksProcedure
import all AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch21.Theorem_21_3_4_AksProcedure
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch21.Proposition_21_3_1
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch21.Theorem_21_3_2_Runtime

/-! Algebraic bounds on weighted candidate and loop budgets in the AKS
complexity analysis. These are auxiliary estimates. The actual instruction
count is the integer RAM execution in the main Theorem 21.3.2. -/

public section

open Filter Asymptotics
open scoped Asymptotics

namespace AKS

/-- `AKS.aksCandidateCost n`: the number of operations spent searching for the step-2 candidate `r`,
i.e. the number of candidates `2, …, n` scanned until the selected `r = AKS.aksAdmissibleR n`, with
a `2·len(n)`-operation admissibility test per candidate and `len(n)` operations for the final step-3
and step-4 comparisons. -/
noncomputable def aksCandidateCost (n : ℕ) : ℕ :=
  2 * Nat.size n + (aksAdmissibleR n + 1) * (2 * Nat.size n)

/-- `AKS.aksLoopCost step5 n`: the total number of operations in step 5 of Algorithm AKS, namely
two operations per iteration of the loop `j = 1, …, aksLoopBound n r` plus the per-test step-5 cost
datum `step5 n r` for each iteration. -/
noncomputable def aksLoopCost (step5 : ℕ → ℕ → ℕ) (n : ℕ) : ℕ :=
  (Finset.Icc 1 (aksLoopBound n (aksAdmissibleR n))).sum
    (fun _ ↦ 2 + step5 n (aksAdmissibleR n))

/-- An upper bookkeeping budget for the candidate search and congruence
loops. The budget still includes a candidate allowance on early return. -/
noncomputable def aksCostOf (step5 : ℕ → ℕ → ℕ) (n : ℕ) : ℕ := by
  classical
  exact if ¬ Nat.IsPerfectPower n ∧ aksAdmissibleR n ≠ n ∧ ¬ Nat.gcd n (aksAdmissibleR n) > 1
  then 1 + aksCandidateCost n + aksLoopCost step5 n
  else 1 + aksCandidateCost n

/-- `AKS.IsAksCostModel step5 cost`: the source-side specification of an operation count for
Algorithm AKS on the input regime `n > 1`, relative to the examined per-test cost `step5`: the count
is positive, it dominates the step-2 candidate scan and the step-3/step-4 comparisons, it dominates
the step-5 loop, and it is dominated by a constant multiple of the explicit structural count
`AKS.aksCostOf step5`. The last field is an upper bound: lower bounds alone do not imply a running
time bound. -/
structure IsAksCostModel (step5 : ℕ → ℕ → ℕ) (cost : ℕ → ℕ) : Prop where
  /-- On the source input regime `n > 1`, the operation count is positive. -/
  pos : ∀ n : ℕ, 1 < n → 0 < cost n
  /-- The count includes the step-2 candidate scan and the step-3/step-4 comparisons. -/
  search_le : ∀ n : ℕ, 1 < n → aksCandidateCost n ≤ cost n
  /-- The count includes the step-5 loop bound. -/
  loop_le : ∀ n : ℕ, 1 < n →
    aksLoopBound n (aksAdmissibleR n) ≤ cost n
  /-- On the source input regime `n > 1`, the count is dominated by the explicit structural count
`AKS.aksCostOf step5`. -/
  cost_le : ∃ C : ℝ, ∀ n : ℕ, 1 < n →
    (cost n : ℝ) ≤ C * (aksCostOf step5 n : ℝ)

/-- Specification of `AKS.IsAksCostModel step5`: an operation count `cost` is a cost model of
Algorithm AKS exactly when it is positive on `n > 1`, dominates the candidate scan
`AKS.aksCandidateCost` and the step-3/step-4 comparisons, dominates the step-5 loop bound
`AKS.aksLoopBound n r`, and is dominated by a constant multiple of `AKS.aksCostOf step5`. -/
theorem isAksCostModel_iff (step5 : ℕ → ℕ → ℕ) (cost : ℕ → ℕ) :
    IsAksCostModel step5 cost ↔
      (∀ n : ℕ, 1 < n → 0 < cost n) ∧
        (∀ n : ℕ, 1 < n → aksCandidateCost n ≤ cost n) ∧
          (∀ n : ℕ, 1 < n → aksLoopBound n (aksAdmissibleR n) ≤ cost n) ∧
            (∃ C : ℝ, ∀ n : ℕ, 1 < n →
              (cost n : ℝ) ≤ C * (aksCostOf step5 n : ℝ)) :=
  by
    exact ⟨fun h ↦ ⟨h.pos, h.search_le, h.loop_le, h.cost_le⟩,
      fun ⟨hp, hs, hl, hc⟩ ↦ ⟨hp, hs, hl, hc⟩⟩

/-- Surface specification of the explicit count `AKS.aksCostOf step5`: on the source input regime
`n > 1` it is positive. -/
theorem aksCostOf_spec (step5 : ℕ → ℕ → ℕ) :
    ∀ n : ℕ, 1 < n → 0 < aksCostOf step5 n :=
  by
    intro n _
    unfold aksCostOf
    split <;> omega

/-- The explicit count `AKS.aksCostOf step5` is a cost model of Algorithm AKS in the sense of
`AKS.IsAksCostModel step5`, for every step-5 per-test cost datum `step5 ≥ 2`. -/
theorem isAksCostModel_aksCostOf {step5 : ℕ → ℕ → ℕ} (hstep5 : ∀ n r : ℕ, 2 ≤ step5 n r) :
    IsAksCostModel step5 fun n ↦ aksCostOf step5 n :=
  by
    refine ⟨aksCostOf_spec step5, ?_, ?_, ⟨1, by simp⟩⟩
    · intro n _
      unfold aksCostOf
      split <;> omega
    · intro n _
      have hl : aksLoopBound n (aksAdmissibleR n) ≤ 1 + aksCandidateCost n := by
        unfold aksLoopBound aksCandidateCost
        have hs := Nat.sqrt_le_self (aksAdmissibleR n)
        calc
          _ ≤ 2 * Nat.size n * (aksAdmissibleR n + 1) + 1 :=
            Nat.add_le_add_right (Nat.mul_le_mul_left _ (hs.trans (Nat.le_succ _))) _
          _ ≤ _ := by
            rw [mul_comm (2 * Nat.size n) (aksAdmissibleR n + 1)]
            omega
      unfold aksCostOf
      split <;> omega

/-- `AKS.IsAksImplementableCost cost`: the step-5 structural estimate of the proof of Theorem
21.3.2, read for an operation count `cost` of Algorithm AKS. There is a constant `C : ℝ` such that,
for all sufficiently large `n`, the total cost is at most `C · r^(5/2) · len(n)^4`, where
`r = AKS.aksAdmissibleR n`. This is the source's computation
`r^(1/2) · len(n) · len(n) · r^2 · len(n)^2 = r^(5/2) · len(n)^4` for the tests of step 5, whose
bound is then combined with `r = O(len(n)^5)`. It is strictly upstream of the conclusion, since it
is stated against `r^(5/2) · len(n)^4` rather than `len(n)^16.5`. -/
def IsAksImplementableCost (cost : ℕ → ℕ) : Prop :=
  (fun n : ℕ ↦ (cost n : ℝ)) =O[atTop]
    fun n : ℕ ↦ (aksAdmissibleR n : ℝ) ^ (5 / 2 : ℝ) * (Nat.size n : ℝ) ^ 4

/-- Substitution of the step-2 estimate `r = O(len(n)^5)` of Theorem 21.3.1 into the step-5 cost
estimate `r^(5/2) · len(n)^4`: the step-5 cost is `O(len(n)^(33/2))`, i.e.
`AKS.IsAks16Time`. This is the proof step of Theorem 21.3.2 turning
`AKS.IsAksImplementableCost` into the desired running-time bound. -/
theorem isAks16Time_of_isAksImplementableCost {cost : ℕ → ℕ}
    (h : IsAksImplementableCost cost) : IsAks16Time cost :=
  by
    obtain ⟨A, hA⟩ := Asymptotics.isBigO_iff.mp aksAdmissibleR_isBigO_size_pow_five
    obtain ⟨B, hB⟩ := Asymptotics.isBigO_iff.mp h
    apply (isAks16Time_iff _).2
    refine ⟨max B 0 * (max A 0)^(5/2:ℝ), ?_⟩
    filter_upwards [hA, hB] with n hRn hCn
    let s : ℝ := Nat.size n
    let r : ℝ := aksAdmissibleR n
    have hs : 0 ≤ s := Nat.cast_nonneg _
    have hr : 0 ≤ r := Nat.cast_nonneg _
    have hA' : 0 ≤ max A 0 := le_max_right _ _
    have hB' : 0 ≤ max B 0 := le_max_right _ _
    have hR : r ≤ max A 0 * s^5 := by
      have h₁ : r ≤ A*s^5 := by
        change ‖r‖ ≤ A * ‖s^5‖ at hRn
        rw [Real.norm_of_nonneg hr, Real.norm_of_nonneg (pow_nonneg hs 5)] at hRn
        exact hRn
      exact h₁.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (pow_nonneg hs 5))
    have hC : (cost n : ℝ) ≤ B * (r^(5/2:ℝ) * s^4) := by
      have hnonneg : 0 ≤ r^(5/2:ℝ) * s^4 :=
        mul_nonneg (Real.rpow_nonneg hr _) (pow_nonneg hs 4)
      change ‖(cost n : ℝ)‖ ≤ B * ‖r^(5/2:ℝ) * s^4‖ at hCn
      simpa only [Real.norm_natCast, Real.norm_of_nonneg hnonneg] using hCn
    have hmono : r^(5/2:ℝ) ≤ (max A 0 * s^5)^(5/2:ℝ) :=
      Real.rpow_le_rpow hr hR (by norm_num)
    have hpow : (s^5)^(5/2:ℝ) * s^4 = s^(33/2:ℝ) := by
      rw [← Real.rpow_natCast_mul hs 5, ← Real.rpow_natCast s 4,
        ← Real.rpow_add' hs (by norm_num)]
      congr 1
      norm_num
    calc
      _ ≤ max B 0 * (r^(5/2:ℝ) * s^4) :=
        hC.trans (mul_le_mul_of_nonneg_right (le_max_left _ _)
          (mul_nonneg (Real.rpow_nonneg hr _) (pow_nonneg hs 4)))
      _ ≤ max B 0 * ((max A 0 * s^5)^(5/2:ℝ) * s^4) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hmono (pow_nonneg hs 4)) hB'
      _ = _ := by
        rw [Real.mul_rpow hA' (pow_nonneg hs 5), mul_assoc ((max A 0)^(5/2:ℝ)), hpow, mul_assoc]

/-- Substitution in the threshold form used by the source: if the operation count `cost` of
Algorithm AKS satisfies the step-5 estimate `cost n ≤ C' · r^(5/2) · len(n)^4` for all inputs
`n ≥ N` with `r = AKS.aksAdmissibleR n`, and if `aksAdmissibleR` is `O(len(n)^5)` as given by
Theorem 21.3.1, then `cost` runs in time `O(len(n)^16.5)`. -/
theorem aks_runningTime_of_structuralCost {cost : ℕ → ℕ} (C' : ℝ) (N : ℕ)
    (hr : IsPolynomialInLen aksAdmissibleR)
    (h : ∀ n : ℕ, N ≤ n →
      (cost n : ℝ) ≤
        C' * ((aksAdmissibleR n : ℝ) ^ (5 / 2 : ℝ) * (Nat.size n : ℝ) ^ 4)) :
    IsAks16Time cost :=
  by
    apply isAks16Time_of_isAksImplementableCost
    unfold IsAksImplementableCost
    rw [Asymptotics.isBigO_iff]
    refine ⟨C', Filter.eventually_atTop.2 ⟨N, fun n hn ↦ ?_⟩⟩
    have hnonneg : 0 ≤ (aksAdmissibleR n : ℝ)^(5/2:ℝ) * (Nat.size n : ℝ)^4 :=
      mul_nonneg (Real.rpow_nonneg (Nat.cast_nonneg _) _) (pow_nonneg (Nat.cast_nonneg _) _)
    simpa only [Real.norm_natCast, Real.norm_of_nonneg hnonneg] using h n hn

/-- The explicit, computable-variant operation count `AKS.aksCostOf step5` runs in time
`O(len(n)^16.5)` whenever the supplied step-5 per-test cost `step5` is itself linear-time, i.e.
`step5 n r = O(len n)`, and `step5 ≥ 2`. This is the reusable companion underlying the labeled
`AKS.aks_runningTime` theorem on the concrete procedure of the figure, with the total loop count
`≤ len(n) · len n · r · sqrt r` of step 5. -/
theorem aksCostOf_isAks16Time {step5 : ℕ → ℕ → ℕ} (hstep5 : ∀ n r : ℕ, 2 ≤ step5 n r)
    (hlevel : ∃ C : ℝ, ∀ᶠ n : ℕ in atTop, ∀ r : ℕ,
      (step5 n r : ℝ) ≤ C * (Nat.size n : ℝ)) :
    IsAks16Time fun n ↦ aksCostOf step5 n :=
  by
    obtain ⟨A, hA⟩ := Asymptotics.isBigO_iff.mp aksAdmissibleR_isBigO_size_pow_five
    obtain ⟨B, hB⟩ := hlevel
    apply (isAks16Time_iff _).2
    refine ⟨5 + 2*A + (2*A+1)*(2+B), ?_⟩
    filter_upwards [hA, hB, Filter.eventually_ge_atTop (2 : ℕ)] with n hnA hnB hn
    let s : ℝ := Nat.size n
    let r : ℝ := aksAdmissibleR n
    have hs : 1 ≤ s := by
      have hsN : 1 ≤ Nat.size n := Nat.size_pos.mpr (show 0 < n by omega)
      change (1 : ℝ) ≤ (Nat.size n : ℝ)
      exact_mod_cast hsN
    have hs0 : 0 ≤ s := zero_le_one.trans hs
    have hr0 : 0 ≤ r := Nat.cast_nonneg _
    have hR : r ≤ A*s^5 := by
      change ‖r‖ ≤ A * ‖s^5‖ at hnA
      rw [Real.norm_of_nonneg hr0, Real.norm_of_nonneg (pow_nonneg hs0 5)] at hnA
      exact hnA
    have h5 : 0 < s^5 := pow_pos (zero_lt_one.trans_le hs) _
    have hAp : 0 ≤ A := nonneg_of_mul_nonneg_left (hr0.trans hR) h5
    have hB₀ : 0 ≤ (step5 n (aksAdmissibleR n) : ℝ) := Nat.cast_nonneg _
    have htest := hnB (aksAdmissibleR n)
    have hBp : 0 ≤ B := nonneg_of_mul_nonneg_left (hB₀.trans htest) (zero_lt_one.trans_le hs)
    have h6 : s ≤ s^6 := by
      calc
        _ = s*1 := (mul_one _).symm
        _ ≤ s*s^5 := mul_le_mul_of_nonneg_left (one_le_pow₀ hs) hs0
        _ = _ := by ring
    have h61 : 1 ≤ s^6 := hs.trans h6
    have hsr := mul_le_mul_of_nonneg_left hR (show 0 ≤ 2*s by positivity)
    have hsearch : 1 + 2*s + (r+1)*(2*s) ≤ (5+2*A)*s^6 := by
      nlinarith only [h61, h6, hsr]
    have hloop : 2*s*r+1 ≤ (2*A+1)*s^6 := by
      nlinarith only [h61, hsr]
    have hper : 2 + (step5 n (aksAdmissibleR n) : ℝ) ≤ (2+B)*s := by
      nlinarith only [htest, hs]
    have hloopTotal : (2*s*r+1) * (2 + (step5 n (aksAdmissibleR n) : ℝ)) ≤
        ((2*A+1)*s^6)*((2+B)*s) :=
      mul_le_mul hloop hper (by positivity) (by positivity)
    have hBnd : aksLoopBound n (aksAdmissibleR n) ≤
        2*Nat.size n*aksAdmissibleR n+1 := by
      unfold aksLoopBound
      exact Nat.add_le_add_right
        (Nat.mul_le_mul_left _ (Nat.sqrt_le_self _)) _
    have hlo : aksLoopCost step5 n =
        aksLoopBound n (aksAdmissibleR n) * (2+step5 n (aksAdmissibleR n)) := by
      simp [aksLoopCost, Nat.card_Icc]
    have hnat : aksCostOf step5 n ≤
        1 + 2*Nat.size n + (aksAdmissibleR n+1)*(2*Nat.size n) +
          (2*Nat.size n*aksAdmissibleR n+1)*(2+step5 n (aksAdmissibleR n)) := by
      have hl := Nat.mul_le_mul_right (2+step5 n (aksAdmissibleR n)) hBnd
      rw [← hlo] at hl
      unfold aksCostOf aksCandidateCost
      split <;> omega
    have hcast : (aksCostOf step5 n : ℝ) ≤ 1+2*s+(r+1)*(2*s) +
        (2*s*r+1)*(2+(step5 n (aksAdmissibleR n) : ℝ)) := by
      dsimp [s,r]
      exact_mod_cast hnat
    have hexp : s^7 ≤ s^(33/2:ℝ) := by
      rw [← Real.rpow_natCast]
      exact Real.rpow_le_rpow_of_exponent_le hs (by norm_num)
    calc
      _ ≤ (5+2*A)*s^6 + ((2*A+1)*s^6)*((2+B)*s) := hcast.trans (add_le_add hsearch hloopTotal)
      _ ≤ (5+2*A)*s^7 + ((2*A+1)*s^6)*((2+B)*s) := by
        apply add_le_add_left
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        calc
          _ = s^6*1 := (mul_one _).symm
          _ ≤ s^6*s := mul_le_mul_of_nonneg_left hs (pow_nonneg hs0 6)
          _ = s^7 := (pow_succ s 6).symm
      _ = (5 + 2*A + (2*A+1)*(2+B))*s^7 := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left hexp (by positivity)

end AKS

end
