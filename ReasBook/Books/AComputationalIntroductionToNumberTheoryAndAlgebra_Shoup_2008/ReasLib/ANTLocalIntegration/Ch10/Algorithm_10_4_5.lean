/-
Authors: Yankun Wang
-/

module
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch10.Algorithm_10_4_4
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch10.Algorithm_10_4_3
import Mathlib.Analysis.SpecificLimits.Normed
/-! Independent split trials repeat until the first success. The exact
geometric count is tied to the finite successful-base set, and the actual
finite program emits the proper factor AND the number of trials used. -/
@[expose] public section
noncomputable section
open scoped ENNReal
namespace ANTLocal.Ch10.RepeatedExponentSplitting
open ANTLocal.ExponentFactoring ANTLocal.IntRAM ANTLocal.RandomIntRAM
def successProbability (n f : ℕ) : ℝ≥0∞ :=
  ((successfulBases n f).card:ℝ≥0∞)/((n-1:ℕ):ℝ≥0∞)
theorem successProbability_le_one (n f : ℕ) : successProbability n f ≤ 1 := by
  classical
  have cap : (successfulBases n f).card ≤ n - 1 := by
    unfold successfulBases
    simpa using Finset.card_filter_le (Finset.Icc 1 (n - 1))
      (fun a => ∃ d, trial n f a = some d ∧ ProperFactor n d)
  exact (ENNReal.div_le_div_right (by exact_mod_cast cap) _).trans ENNReal.div_self_le_one

def iterationLaw (n f : ℕ) (hp : 0 < successProbability n f) : PMF ℕ := by
  classical
  let p := successProbability n f
  refine ⟨fun k => if 1 ≤ k then p * (1 - p) ^ (k - 1) else 0, ?_⟩
  apply ENNReal.summable.hasSum_iff.mpr
  rw [tsum_eq_zero_add' ENNReal.summable]
  simp only [show ¬ (1 : ℕ) ≤ 0 by omega, if_false, zero_add, Nat.le_add_left,
    if_true, Nat.add_sub_cancel]
  rw [ENNReal.tsum_mul_left, ENNReal.tsum_geometric,
    ENNReal.sub_sub_cancel (by simp) (successProbability_le_one n f),
    ENNReal.mul_inv_cancel hp.ne' (ne_top_of_le_ne_top (by simp) (successProbability_le_one n f))]

theorem expected_iterations_at_most_two (n f : ℕ) (hn : 1 < n) (hodd : Odd n)
    (hnpp : ¬ IsPrimePow n) (hf : 0 < f) (hlambda : reducedTotient n ∣ f) :
    ∃ hp : 0 < successProbability n f,
      (∑' k : ℕ, iterationLaw n f hp k * (k : ℝ≥0∞)) = (successProbability n f)⁻¹ ∧
      (successProbability n f)⁻¹ ≤ 2 := by
  let p := successProbability n f
  have denPos : (0 : ℝ≥0∞) < ↑(n - 1 : ℕ) := by
    exact_mod_cast (show 0 < n - 1 by omega)
  have half : (2 : ℝ≥0∞)⁻¹ ≤ p := by
    unfold p successProbability
    apply (ENNReal.le_div_iff_mul_le (Or.inl denPos.ne') (by simp)).2
    apply (ENNReal.inv_mul_le_iff (by norm_num) (by simp)).2
    exact_mod_cast GeneralExponentTrial.success_at_least_half n f hn hodd hnpp hf hlambda
  have hp : 0 < p := (by norm_num : (0 : ℝ≥0∞) < 2⁻¹).trans_le half
  have hpTop : p ≠ ⊤ := ne_top_of_le_ne_top (by simp) (successProbability_le_one n f)
  refine ⟨hp, ?_, ENNReal.inv_le_iff_inv_le.mpr half⟩
  let a : ℝ := p.toReal
  have ha : 0 < a := ENNReal.toReal_pos hp.ne' hpTop
  have ha1 : a ≤ 1 := by
    simpa only [ENNReal.toReal_one] using ENNReal.toReal_mono ENNReal.one_ne_top
      (successProbability_le_one n f)
  have ha' : ENNReal.ofReal a = p := ENNReal.ofReal_toReal hpTop
  have haNorm : ‖1 - a‖ < 1 := by rw [Real.norm_of_nonneg (sub_nonneg.mpr ha1)]; linarith
  have hsum := (hasSum_choose_mul_geometric_of_norm_lt_one 1 haNorm).mul_left a
  have hmean : HasSum (fun k : ℕ => a * (1 - a)^k * (k + 1 : ℕ)) a⁻¹ := by
    have hf' : (fun k : ℕ => a * (1 - a)^k * (k + 1 : ℕ)) =
        fun k => a * ((↑((k + 1).choose 1) : ℝ) * (1 - a)^k) := by
      funext k
      rw [Nat.choose_one_right, mul_assoc, mul_comm ((1 - a)^k)]
    have hv : a * (1 / (1 - (1 - a)) ^ (1 + 1 : ℕ)) = a⁻¹ := by
      rw [show 1 - (1 - a) = a by ring]
      field_simp
    rw [hf', ← hv]
    exact hsum
  change (∑' k : ℕ, (if 1 ≤ k then p * (1 - p)^(k-1) else 0) * (k : ℝ≥0∞)) = p⁻¹
  rw [tsum_eq_zero_add' ENNReal.summable]
  simp only [Nat.cast_zero, mul_zero, zero_add, Nat.le_add_left, if_true, Nat.add_sub_cancel]
  rw [← ha', ← ENNReal.ofReal_inv_of_pos ha]
  rw [← hmean.tsum_eq, ENNReal.ofReal_tsum_of_nonneg (fun k => by positivity) hmean.summable]
  congr 1
  funext k
  rw [ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_mul ha.le,
    ENNReal.ofReal_pow (sub_nonneg.mpr ha1), ENNReal.ofReal_sub 1 ha.le,
    ENNReal.ofReal_natCast]
  simp
theorem repeat_trial_program :
    ∃ code : RandomIntRAM.Program, ∃ C d storeC storeD : ℕ, 0<C ∧
      ∀ n f : ℕ, 1<n → Odd n → (¬ IsPrimePow n) → 0<f → reducedTotient n∣f →
        ∃ hp : 0<successProbability n f,
          ExpectedWithin code [(n:ℤ),(f:ℤ)]
            (fun out => ∃ a k : ℕ, ProperFactor n a ∧ out=[(a:ℤ),(k:ℤ)])
            (C*((bitLength (n:ℤ)+bitLength (f:ℤ)):ℝ≥0∞)^d) storeC storeD ∧
          ∀ k : ℕ, outcomeProbability code noOracles [(n:ℤ),(f:ℤ)]
            (fun out => ∃ a : ℕ, out=[(a:ℤ),(k:ℤ)])=iterationLaw n f hp k := by sorry
end ANTLocal.Ch10.RepeatedExponentSplitting
