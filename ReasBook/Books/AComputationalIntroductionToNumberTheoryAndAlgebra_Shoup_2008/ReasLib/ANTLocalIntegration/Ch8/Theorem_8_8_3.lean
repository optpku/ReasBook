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


/-- Printed Theorem8.32. Deterministic processing cannot increase statistical distance. -/
theorem statisticalDistance_map_le {S T : Type*} [Fintype S] [Fintype T]
    (p q : PMF S) (f : S → T) :
    (p.map f).statisticalDistance (q.map f) ≤ p.statisticalDistance q := by
      classical
      unfold PMF.statisticalDistance
      apply mul_le_mul_of_nonneg_left _ (by norm_num)
      have hmap (v : PMF S) (t : T) : (v.map f t).toReal =
          ∑ x ∈ Finset.univ.filter (fun x => f x = t), (v x).toReal := by
        rw [PMF.map_apply, tsum_fintype]
        have he : (∑ x : S, if t = f x then v x else 0) =
            ∑ x ∈ Finset.univ.filter (fun x => f x = t), v x := by
          rw [Finset.sum_filter]
          simp only [eq_comm]
        rw [he, ENNReal.toReal_sum]
        exact fun x _ => v.apply_ne_top x
      calc
        _ = ∑ t : T, |∑ x ∈ Finset.univ.filter (fun x => f x = t),
            ((p x).toReal - (q x).toReal)| := by
          apply Finset.sum_congr rfl
          intro t ht
          rw [hmap p t, hmap q t, Finset.sum_sub_distrib]
        _ ≤ ∑ t : T, ∑ x ∈ Finset.univ.filter (fun x => f x = t), abs ((p x).toReal - (q x).toReal) := by
          exact Finset.sum_le_sum (fun t _ => Finset.abs_sum_le_sum_abs _ _)
        _ = _ := Finset.sum_fiberwise Finset.univ f _

end AntStatements.Ch8
