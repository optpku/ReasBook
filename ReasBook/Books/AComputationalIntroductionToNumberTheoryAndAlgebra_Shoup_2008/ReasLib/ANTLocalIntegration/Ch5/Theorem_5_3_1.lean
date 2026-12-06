/-
Authors: Yankun Wang
-/

module

public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch5.Theorem_5_7_1_PrimeSums
public import Mathlib.Analysis.Asymptotics.Defs
import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.ReasLib.ANTLocalIntegration.Ch5.Theorem_5_3_2
import Mathlib.NumberTheory.AbelSummation
import Mathlib.Analysis.SpecialFunctions.Log.InvLog
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Mertens' estimate for the reciprocal-prime sum (Theorem 5.3.1)

Shoup, *A Computational Introduction to Number Theory and Algebra*, §5.3 ("Mertens'
theorem"), heading "Theorem 5.10" with item label "Theorem 5.3.1":

`∑_{p ≤ x} 1/p = log log x + O(1)`.

The function `∑_{p ≤ x} 1/p` is the existing `Nat.sumPrimeReciprocals`, and the source's
`log log x` is `Real.log (Real.log x)`; the claim is recorded as the equivalent statement
that `Nat.sumPrimeReciprocals x - log log x` is `O(1)` along `Filter.atTop` on `ℝ`.

Apply Abel summation to the weighted sum `∑_{p ≤ x} (log p)/p` and the weight `1 / log x`.
Both the endpoint contribution and the integrated error are bounded.
-/

@[expose] public section

open Filter Asymptotics MeasureTheory

namespace Nat

/-- Theorem 5.10, item label "Theorem 5.3.1": `∑_{p ≤ x} 1/p = log log x + O(1)`, i.e. the
remainder `Nat.sumPrimeReciprocals x - Real.log (Real.log x)` is `O(1)` as `x → ∞`. The source's
`O(1)` is `Asymptotics.IsBigO Filter.atTop _ (fun _ : ℝ ↦ (1 : ℝ))`. -/
theorem mertens_reciprocalPrimeSum_isBigO_one :
    Asymptotics.IsBigO Filter.atTop
      (fun x : ℝ ↦ sumPrimeReciprocals x - Real.log (Real.log x)) (fun _ : ℝ ↦ (1 : ℝ)) := by
  classical
  let c (k : ℕ) : ℝ := if k.Prime then Real.log k / (k : ℝ) else 0
  let f (t : ℝ) : ℝ := (Real.log t)⁻¹
  let g (t : ℝ) : ℝ := t⁻¹ / (Real.log t)^2
  have hF (y : ℝ) : (∑ i ∈ Finset.Icc 0 ⌊y⌋₊, c i) = sumPrimeLogDiv y := by
    rw [← Nat.range_succ_eq_Icc_zero, sumPrimeLogDiv_def, Nat.primesLE_eq_filter_range, Finset.sum_filter]
  have hP (y : ℝ) :
      (∑ i ∈ Finset.Icc 0 ⌊y⌋₊, f i * c i) = sumPrimeReciprocals y := by
    unfold sumPrimeReciprocals
    rw [← Nat.range_succ_eq_Icc_zero, Nat.primesLE_eq_filter_range, Finset.sum_filter]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    by_cases hi : i.Prime
    · have hilog : Real.log (i : ℝ) ≠ 0 :=
        (Real.log_pos (by exact_mod_cast hi.one_lt)).ne'
      simp only [f, c, hi, if_true]
      field_simp
    · simp [c, hi]
  obtain ⟨K, hK⟩ := Asymptotics.isBigO_iff.mp sumPrimeLogDiv_sub_log_isBigO_one
  obtain ⟨M, hM⟩ := Filter.eventually_atTop.mp hK
  let A : ℝ := max 2 M
  have hA : (2 : ℝ) ≤ A := le_max_left _ _
  have hBound (t : ℝ) (ht : A ≤ t) : |sumPrimeLogDiv t - Real.log t| ≤ K := by
    simpa only [Real.norm_eq_abs, norm_one, mul_one] using hM t ((le_max_right _ _).trans ht)
  have hK₀ : 0 ≤ K := (abs_nonneg _).trans (hBound A le_rfl)
  have hAboveOne (t : ℝ) (ht : A ≤ t) : 1 < t := by linarith
  have hLog (t : ℝ) (ht : A ≤ t) : 0 < Real.log t := Real.log_pos (hAboveOne t ht)
  have hFd (t : ℝ) (ht : A ≤ t) : HasDerivAt f (-g t) t := by
    have ht₀ : 0 < t := by linarith
    change HasDerivAt (Real.log⁻¹) (-(t⁻¹ / (Real.log t)^2)) t
    rw [← neg_div]
    exact (Real.hasDerivAt_log ht₀.ne').inv (hLog t ht).ne'
  let C : ℝ := sumPrimeReciprocals A - f A * sumPrimeLogDiv A + 1 - Real.log (Real.log A)
  refine Asymptotics.IsBigO.of_bound (|C| + 2 * (K * f A)) ?_
  filter_upwards [eventually_ge_atTop A] with x hx
  have hpos (t : ℝ) (ht : t ∈ Set.Icc A x) : 0 < t := by
    linarith [ht.1]
  have hId : ContinuousOn (fun t : ℝ ↦ t⁻¹) (Set.Icc A x) :=
    continuous_id.continuousOn.inv₀ fun t ht ↦ (hpos t ht).ne'
  have hLogC : ContinuousOn Real.log (Set.Icc A x) :=
    Real.continuousOn_log.mono fun t ht ↦ (hpos t ht).ne'
  have hGc : ContinuousOn g (Set.Icc A x) :=
    hId.div (hLogC.pow 2) fun t ht ↦ pow_ne_zero 2 (hLog t ht.1).ne'
  have hGi : IntervalIntegrable g volume A x := hGc.intervalIntegrable_of_Icc hx
  have hGiOn := (intervalIntegrable_iff_integrableOn_Icc_of_le hx).mp hGi
  have hDerivInt : IntegrableOn (deriv f) (Set.Icc A x) :=
    hGiOn.neg.congr_fun (fun t ht ↦ (hFd t ht.1).deriv.symm) measurableSet_Icc
  have Abel := sum_mul_eq_sub_sub_integral_mul c (by linarith : 0 ≤ A) hx
    (fun t ht ↦ (hFd t ht.1).differentiableAt) hDerivInt
  simp_rw [hF] at Abel
  have hInterval :
      (∫ t in Set.Ioc A x, deriv f t * sumPrimeLogDiv t) =
      -(∫ t in A..x, g t * sumPrimeLogDiv t) := by
    rw [← intervalIntegral.integral_of_le hx, ← intervalIntegral.integral_neg]
    apply intervalIntegral.integral_congr
    rw [Set.uIcc_of_le hx]
    intro t ht
    change deriv f t * sumPrimeLogDiv t = -(g t * sumPrimeLogDiv t)
    rw [(hFd t ht.1).deriv, neg_mul]
  rw [hInterval] at Abel
  have hSplit :
      sumPrimeReciprocals x = sumPrimeReciprocals A +
        ∑ i ∈ Finset.Ioc ⌊A⌋₊ ⌊x⌋₊, f i * c i := by
    have hs : Finset.Icc 0 ⌊x⌋₊ =
        Finset.Icc 0 ⌊A⌋₊ ∪ Finset.Ioc ⌊A⌋₊ ⌊x⌋₊ := by
      ext i
      simp only [Finset.mem_union, Finset.mem_Icc, Finset.mem_Ioc, Nat.zero_le, true_and]
      have hFloor := Nat.floor_le_floor hx
      omega
    have hd : Disjoint (Finset.Icc 0 ⌊A⌋₊) (Finset.Ioc ⌊A⌋₊ ⌊x⌋₊) := by
      rw [Finset.disjoint_left]
      intro i hi hj
      simp only [Finset.mem_Icc, Finset.mem_Ioc] at hi hj
      omega
    rw [← hP x, hs, Finset.sum_union hd, hP A]
  have hFg : IntervalIntegrable (fun t ↦ g t * sumPrimeLogDiv t) volume A x := by
    apply (intervalIntegrable_iff_integrableOn_Icc_of_le hx).mpr
    simpa only [hF] using integrableOn_mul_sum_Icc c (by linarith : 0 ≤ A) hGiOn (m := 0)
  have hLg : IntervalIntegrable (fun t ↦ g t * Real.log t) volume A x :=
    (hGc.mul hLogC).intervalIntegrable_of_Icc hx
  let err (t : ℝ) := g t * (sumPrimeLogDiv t - Real.log t)
  have hErr : IntervalIntegrable err volume A x := by
    simpa only [err, mul_sub] using hFg.sub hLg
  have hErrSum :
      (∫ t in A..x, err t) =
        (∫ t in A..x, g t * sumPrimeLogDiv t) - (∫ t in A..x, g t * Real.log t) := by
    simp only [err, mul_sub, intervalIntegral.integral_sub hFg hLg]
  have hIntegralG : (∫ t in A..x, g t) = f A - f x := by
    have h := intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun t ht ↦ hFd t ((Set.uIcc_of_le hx ▸ ht).1)) hGi.neg
    rw [intervalIntegral.integral_neg] at h
    linarith
  have hIntegralLg : (∫ t in A..x, g t * Real.log t) =
      Real.log (Real.log x) - Real.log (Real.log A) := by
    apply intervalIntegral.integral_eq_sub_of_hasDerivAt _ hLg
    intro t ht
    have hgt := hAboveOne t ((Set.uIcc_of_le hx ▸ ht).1)
    have hD := Real.hasDerivAt_log_log (x := t) (by linarith) (by linarith) (by linarith)
    have hMul : g t * Real.log t = t⁻¹ / Real.log t := by
      dsimp only [g]
      rw [pow_two, div_mul_eq_mul_div₀]
      have hlog := (Real.log_pos hgt).ne'
      exact (div_eq_div_iff (mul_ne_zero hlog hlog) hlog).mpr (by ring)
    change HasDerivAt (fun y : ℝ ↦ Real.log (Real.log y)) (g t * Real.log t) t
    rw [hMul]
    exact hD
  have hErrBound : |∫ t in A..x, err t| ≤ K * f A := by
    calc
      _ ≤ ∫ t in A..x, |err t| := intervalIntegral.abs_integral_le_integral_abs hx
      _ ≤ ∫ t in A..x, K * g t := by
        apply intervalIntegral.integral_mono_on hx hErr.abs (hGi.const_mul K)
        intro t ht
        have hg : 0 ≤ g t := by dsimp [g]; positivity [hpos t ht]
        rw [show err t = _ from rfl, abs_mul, abs_of_nonneg hg, mul_comm K]
        exact mul_le_mul_of_nonneg_left (hBound t ht.1) hg
      _ = K * (f A - f x) := by rw [intervalIntegral.integral_const_mul, hIntegralG]
      _ ≤ _ := by
        have hp : 0 ≤ f x := inv_nonneg.mpr (hLog x hx).le
        exact mul_le_mul_of_nonneg_left (sub_le_self _ hp) hK₀
  have hAtX : |f x * (sumPrimeLogDiv x - Real.log x)| ≤ K * f A := by
    have hnonneg : 0 ≤ f x := inv_nonneg.mpr (hLog x hx).le
    have hmono : f x ≤ f A := inv_anti₀ (hLog A le_rfl)
      (Real.log_le_log (by linarith : 0 < A) hx)
    rw [abs_mul, abs_of_nonneg hnonneg]
    exact (mul_le_mul_of_nonneg_left (hBound x hx) hnonneg).trans
      (by simpa only [mul_comm] using mul_le_mul_of_nonneg_right hmono hK₀)
  have hProd : f x * Real.log x = 1 := inv_mul_cancel₀ (hLog x hx).ne'
  have hEq : sumPrimeReciprocals x - Real.log (Real.log x) =
      C + f x*(sumPrimeLogDiv x - Real.log x) + ∫ t in A..x, err t := by
    dsimp [C]
    linarith [Abel, hSplit, hErrSum, hIntegralLg,
      show f x * (sumPrimeLogDiv x - Real.log x) = f x * sumPrimeLogDiv x - 1 by rw [mul_sub, hProd]]
  simp only [Real.norm_eq_abs, norm_one, mul_one]
  rw [hEq]
  calc
    _ ≤ |C + f x * (sumPrimeLogDiv x - Real.log x)| + |∫ t in A..x, err t| := abs_add_le _ _
    _ ≤ (|C| + |f x * (sumPrimeLogDiv x - Real.log x)|) + |∫ t in A..x, err t| :=
      _root_.add_le_add (abs_add_le _ _) le_rfl
    _ ≤ _ := by linarith

end Nat
