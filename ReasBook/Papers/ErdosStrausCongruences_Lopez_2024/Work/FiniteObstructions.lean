/-
Authors: Yankun Wang
-/

import ErdosStrausCongruences_Lopez_2024.Work.AdditionalProofs
import Mathlib.Tactic.IntervalCases

namespace ESExperiment

/-- A complete parameter-product bound, derived directly from the equation. -/
theorem typeB_product_bound {p d u v : Nat} (hd : 0 < d) (hu : 0 < u) (hv : 0 < v)
    (he : 4 * (d * (u * v)) = p + u + v) : 3 * (u * v) ≤ p + 1 := by
  have hsum := positive_sum_le_mul_add_one hu hv
  have hmin := Nat.mul_le_mul_right (u*v) (show 4 ≤ 4*d by omega)
  have he' : (4*d)*(u*v)=p+u+v := by simpa [Nat.mul_assoc] using he
  omega

/-- The finite split covers every possible positive witness, not an arbitrary
computational search interval. -/
theorem not_typeB_fifteen_finite : ¬ TypeB 15 := by
  rintro ⟨d,hd,u,v,hu,hv,he⟩
  have hb := typeB_product_bound hd hu hv he
  have hu_le : u ≤ u*v := Nat.le_mul_of_pos_right u hv
  have hv_le : v ≤ u*v := by
    simpa [Nat.mul_comm] using Nat.le_mul_of_pos_right v hu
  have hu5 : u ≤ 5 := by omega
  have hv5 : v ≤ 5 := by omega
  interval_cases u <;> interval_cases v <;> norm_num at he <;> omega

theorem not_typeB_twentyFive : ¬ TypeB 25 := by
  rintro ⟨d,hd,u,v,hu,hv,he⟩
  have hb := typeB_product_bound hd hu hv he
  have hu_le : u ≤ u*v := Nat.le_mul_of_pos_right u hv
  have hv_le : v ≤ u*v := by
    simpa [Nat.mul_comm] using Nat.le_mul_of_pos_right v hu
  have hu8 : u ≤ 8 := by omega
  have hv8 : v ≤ 8 := by omega
  interval_cases u <;> interval_cases v <;> norm_num at he <;> omega

theorem typeB_six_not_typeII_witness :
    0 < (2:Nat) ∧ TypeBAt 6 2 ∧ Solution 6 2 12 12 ∧ ¬ TypeII 6 2 12 12 := by
  refine ⟨by decide,⟨1,1,by decide,by decide,by decide⟩,?_,?_⟩
  · norm_num [Solution]
  · intro h
    have hx := h.2.2.2
    exact (by decide : Nat.gcd 6 2 ≠ 1) hx

theorem hasTypeA_fifteen : HasTypeA 15 := by
  exact ⟨5,1,6,by norm_num [TypeAWith]⟩

end ESExperiment
