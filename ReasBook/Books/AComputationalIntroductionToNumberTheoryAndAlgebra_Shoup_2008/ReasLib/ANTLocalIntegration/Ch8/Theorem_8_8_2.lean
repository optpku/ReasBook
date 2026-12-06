/-
Authors: Yankun Wang
-/

module

public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch8.SourceProbabilityImports
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch8.Definition_8_8_1_StatisticalDistance
import all AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch8.Definition_8_8_1_StatisticalDistance
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch8.Exercise_8_7_1_HashFamily
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.ReasLib.Combinatorics.HashFamily

@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory
open scoped BigOperators
namespace AntStatements.Ch8


/-- Printed Theorem8.31. Statistical distance bounds every event and is attained by the positive discrepancy set. -/
theorem statisticalDistance_event_characterization {S : Type*} [Fintype S]
    [MeasurableSpace S] [MeasurableSingletonClass S] (p q : PMF S) :
    (∀ A : Set S, |p.toMeasure.real A - q.toMeasure.real A| ≤ p.statisticalDistance q) ∧
    (let A := {s | (p s).toReal < (q s).toReal}
     |p.toMeasure.real A - q.toMeasure.real A| = p.statisticalDistance q ∧
       |p.toMeasure.real Aᶜ - q.toMeasure.real Aᶜ| = p.statisticalDistance q) := by
         classical
         let d : S → ℝ := fun x => (q x).toReal - (p x).toReal
         let P : ℝ := ∑ x, max (d x) 0
         have htotal (r : PMF S) : ∑ x, (r x).toReal = 1 := by
           have h := r.tsum_coe
           rw [tsum_fintype] at h
           rw [← ENNReal.toReal_sum (fun x _ => r.apply_ne_top x), h, ENNReal.toReal_one]
         have hd : ∑ x, d x = 0 := by
           simp only [d, Finset.sum_sub_distrib, htotal, sub_self]
         have hnegative : ∑ x, min (d x) 0 = -P := by
           have ht (x : S) : min (d x) 0 = d x - max (d x) 0 := by
             by_cases hx : 0 ≤ d x
             · rw [min_eq_right hx, max_eq_left hx, sub_self]
             · have h := le_of_not_ge hx
               rw [min_eq_left h, max_eq_right h, sub_zero]
           simp_rw [ht, Finset.sum_sub_distrib, hd, zero_sub, P]
         have hdist : p.statisticalDistance q = P := by
           unfold PMF.statisticalDistance
           have ht (x : S) : |(p x).toReal - (q x).toReal| = 2 * max (d x) 0 - d x := by
             by_cases hx : 0 ≤ d x
             · rw [max_eq_left hx, abs_of_nonpos (by dsimp [d] at hx <;> linarith)]
               dsimp [d]
               ring
             · rw [max_eq_right (le_of_not_ge hx), abs_of_nonneg (by dsimp [d] at hx <;> linarith)]
               dsimp [d]
               ring
           simp_rw [ht, Finset.sum_sub_distrib, ← Finset.mul_sum, hd, sub_zero, P]
           ring
         have hmeasure (r : PMF S) (U : Set S) : r.toMeasure.real U =
             ∑ x, if x ∈ U then (r x).toReal else 0 := by
           rw [measureReal_def, r.toMeasure_apply (Set.toFinite U).measurableSet, tsum_fintype,
             ENNReal.toReal_sum (fun x _ => ?_)]
           · apply Finset.sum_congr rfl
             intro x hx
             by_cases hu : x ∈ U <;> simp [Set.indicator, hu]
           · by_cases hu : x ∈ U <;> simp [Set.indicator, hu, r.apply_ne_top]
         have hdiff (U : Set S) : |p.toMeasure.real U - q.toMeasure.real U| =
             abs (∑ x, if x ∈ U then d x else 0) := by
           rw [hmeasure, hmeasure, ← Finset.sum_sub_distrib, ← abs_neg]
           rw [← Finset.sum_neg_distrib]
           congr 1
           apply Finset.sum_congr rfl
           intro x hx
           by_cases hu : x ∈ U <;> simp [d, hu, neg_sub]
         have hn : 0 ≤ P := Finset.sum_nonneg fun x _ => le_max_right _ _
         rw [hdist]
         refine ⟨fun U => ?_, ?_⟩
         · rw [hdiff, abs_le]
           constructor
           · rw [← hnegative]
             apply Finset.sum_le_sum
             intro x hx
             split_ifs
             · exact min_le_left _ _
             · exact min_le_right _ _
           · apply Finset.sum_le_sum
             intro x hx
             split_ifs
             · exact le_max_left _ _
             · exact le_max_right _ _
         · let A : Set S := {x | (p x).toReal < (q x).toReal}
           change |p.toMeasure.real A - q.toMeasure.real A| = P ∧
             abs (p.toMeasure.real Aᶜ - q.toMeasure.real Aᶜ) = P
           have hp (x : S) : (if x ∈ A then d x else 0) = max (d x) 0 := by
             change (if (p x).toReal < (q x).toReal then d x else 0) = max (d x) 0
             split_ifs with hx
             · exact (max_eq_left (sub_nonneg.mpr hx.le)).symm
             · exact (max_eq_right (sub_nonpos.mpr (le_of_not_gt hx))).symm
           have hm (x : S) : (@ite ℝ (x ∈ Aᶜ) (Classical.propDecidable (x ∈ Aᶜ)) (d x) 0) =
               min (d x) 0 := by
             by_cases hx : x ∈ Aᶜ
             · have hx' : ¬ (p x).toReal < (q x).toReal := hx
               rw [if_pos hx, min_eq_left (sub_nonpos.mpr (le_of_not_gt hx'))]
             · have hx' : ¬ ¬ (p x).toReal < (q x).toReal := hx
               rw [if_neg hx, min_eq_right (sub_nonneg.mpr (Classical.not_not.mp hx').le)]
           have hps : (∑ x, if x ∈ A then d x else 0) = P := by
             exact Finset.sum_congr rfl fun x _ => hp x
           have hms : (∑ x, @ite ℝ (x ∈ Aᶜ) (Classical.propDecidable (x ∈ Aᶜ)) (d x) 0) = -P := by
             rw [← hnegative]
             exact Finset.sum_congr rfl fun x _ => hm x
           refine ⟨(hdiff A).trans ?_, (hdiff Aᶜ).trans ?_⟩
           · exact (congrArg abs hps).trans (abs_of_nonneg hn)
           · exact (congrArg abs hms).trans ((abs_neg P).trans (abs_of_nonneg hn))

end AntStatements.Ch8
