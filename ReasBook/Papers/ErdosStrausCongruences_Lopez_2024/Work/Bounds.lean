/-
Authors: Yankun Wang
-/

import ErdosStrausCongruences_Lopez_2024.Work.TypeBCore
import Mathlib.Algebra.Ring.Parity

/-!
The elementary parameter bounds from the Erdos--Straus paper.
All results below are proved, with no new assumptions or proof placeholders.
-/

namespace ESExperiment

/-- The divisor criterion for Type A, with exact natural-number divisibility
instead of a negative residue in a type without negation. -/
def ACriterion (k : Nat) : Prop :=
  ∃ t w : Nat, 0 < w ∧ w ∣ k + 1 + t ∧ (3 + 4 * t) ∣ w + 1

/-- The inequality underlying the paper's Proposition 2 (JSON 1.1.38). -/
theorem typeA_t_linear_bound {k t w : Nat} (hw : 0 < w)
    (hdiv : w ∣ k + 1 + t) (hres : (3 + 4 * t) ∣ w + 1) :
    3 * t + 1 ≤ k := by
  have hupper : w ≤ k + 1 + t := Nat.le_of_dvd (by omega) hdiv
  have hlower : 3 + 4 * t ≤ w + 1 := Nat.le_of_dvd (by omega) hres
  omega

/-- Source-facing interval upper bound for Type A parameters. -/
theorem typeA_t_bound {k t w : Nat} (hw : 0 < w)
    (hdiv : w ∣ k + 1 + t) (hres : (3 + 4 * t) ∣ w + 1) :
    t ≤ (k - 1) / 3 := by
  have h := typeA_t_linear_bound hw hdiv hres
  omega

/-- The multiplier estimate used by the source's constructive Type A proof.
The same d is tied to the criterion witness by d*w=k+1+t. -/
theorem typeA_construction_multiplier_linear_bound {k t w d : Nat}
    (hw : 0 < w) (hd : 0 < d)
    (hres : (3 + 4 * t) ∣ w + 1) (heq : d * w = k + 1 + t) :
    8 * d ≤ (4 * k + 1) + 3 := by
  have hmod : 3 + 4 * t ≤ w + 1 := Nat.le_of_dvd (by omega) hres
  have hwlower : 4 * t + 2 ≤ w := by omega
  have hmul : (4 * t + 2) * d ≤ w * d := Nat.mul_le_mul_right d hwlower
  have hexpand : (4 * t + 2) * d = 4 * (t * d) + 2 * d := by
    simp [Nat.add_mul, Nat.mul_assoc]
  have hwd : w * d = k + 1 + t := by simpa [Nat.mul_comm] using heq
  rw [hexpand, hwd] at hmul
  have htd : t ≤ t * d := Nat.le_mul_of_pos_right t hd
  omega

/-- The exact quotient formula from the source's construction satisfies its
claimed floor bound. A theorem for all Type A representations additionally
requires the source's parameter-recovery theorem. -/
theorem typeA_construction_multiplier_bound {k t w : Nat} (hw : 0 < w)
    (hdiv : w ∣ k + 1 + t) (hres : (3 + 4 * t) ∣ w + 1) :
    (k + 1 + t) / w ≤ ((4 * k + 1) + 3) / 8 := by
  have hupper : w ≤ k + 1 + t := Nat.le_of_dvd (by omega) hdiv
  have hd : 0 < (k + 1 + t) / w := Nat.div_pos hupper hw
  have heq : ((k + 1 + t) / w) * w = k + 1 + t := Nat.div_mul_cancel hdiv
  have h := typeA_construction_multiplier_linear_bound hw hd hres heq
  omega

/-- Every positive factor pair has sum at most its product plus one. -/
theorem positive_sum_le_mul_add_one {a b : Nat} (ha : 0 < a) (hb : 0 < b) :
    a + b ≤ a * b + 1 := by
  have h := Nat.add_sub_one_le_mul (by omega : a ≠ 0) (by omega : b ≠ 0)
  omega

/-- The inequality underlying the paper's Proposition 4 (JSON 1.1.42). -/
theorem typeB_t_linear_bound {k t a b : Nat} (ha : 0 < a) (hb : 0 < b)
    (hdiv : a * b ∣ k + 1 + t) (hsum : a + b = 3 + 4 * t) :
    3 * t + 1 ≤ k := by
  have hsumBound := positive_sum_le_mul_add_one ha hb
  have hprodBound : a * b ≤ k + 1 + t := Nat.le_of_dvd (by omega) hdiv
  omega

/-- Source-facing interval upper bound for Type B parameters. -/
theorem typeB_t_bound {k t a b : Nat} (ha : 0 < a) (hb : 0 < b)
    (hdiv : a * b ∣ k + 1 + t) (hsum : a + b = 3 + 4 * t) :
    t ≤ (k - 1) / 3 := by
  have h := typeB_t_linear_bound ha hb hdiv hsum
  omega

/-- For an odd value, the smallest Type B parameter pair cannot be (1,1). -/
theorem typeB_parameter_product_ge_two {p d u v : Nat}
    (hodd : Odd p) (hu : 0 < u) (hv : 0 < v)
    (heq : 4 * (d * (u * v)) = p + u + v) :
    2 ≤ u * v := by
  have hpos : 0 < u * v := Nat.mul_pos hu hv
  by_contra hn
  have hprod : u * v = 1 := by omega
  have hu1 : u = 1 := Nat.eq_one_of_mul_eq_one_right hprod
  have hv1 : v = 1 := Nat.eq_one_of_mul_eq_one_left hprod
  have hmod : p % 2 = 1 := Nat.odd_iff.mp hodd
  simp only [hu1, hv1, Nat.mul_one] at heq
  omega

/-- The Type B multiplier bound. The source assumes an odd prime, but only
oddness is needed for this elementary argument. -/
theorem typeB_multiplier_linear_bound {p d u v : Nat}
    (hodd : Odd p) (hd : 0 < d) (hu : 0 < u) (hv : 0 < v)
    (heq : 4 * (d * (u * v)) = p + u + v) :
    8 * d ≤ p + 3 := by
  have hprod := typeB_parameter_product_ge_two hodd hu hv heq
  have hsum := positive_sum_le_mul_add_one hu hv
  have hd4 : (4 * d - 1) + 1 = 4 * d := by omega
  have hexpand : (4 * d - 1) * (u * v) + u * v = p + u + v := by
    calc
      (4 * d - 1) * (u * v) + u * v = ((4 * d - 1) + 1) * (u * v) := by
        simp [Nat.add_mul]
      _ = 4 * d * (u * v) := by rw [hd4]
      _ = p + u + v := by simpa [Nat.mul_assoc] using heq
  have hbound : (4 * d - 1) * (u * v) ≤ p + 1 := by omega
  have htwo : (4 * d - 1) * 2 ≤ (4 * d - 1) * (u * v) :=
    Nat.mul_le_mul_left (4 * d - 1) hprod
  omega

/-- The floor-division form printed in Proposition 3 (JSON 1.1.41). -/
theorem typeB_multiplier_bound {p d u v : Nat}
    (hodd : Odd p) (hd : 0 < d) (hu : 0 < u) (hv : 0 < v)
    (heq : 4 * (d * (u * v)) = p + u + v) :
    d ≤ (p + 3) / 8 := by
  have h := typeB_multiplier_linear_bound hodd hd hu hv heq
  omega

/-- The source's parameter family attaining the Type A t bound. This does not
assert that every corresponding value 4k+1 is prime. -/
theorem typeA_t_bound_attained (u : Nat) :
    0 < 4 * u + 2 ∧
      (4 * u + 2) ∣ (3 * u + 1) + 1 + u ∧
      (3 + 4 * u) ∣ (4 * u + 2) + 1 ∧
      u = ((3 * u + 1) - 1) / 3 := by
  refine ⟨by omega, ?_, ?_, by omega⟩
  · have h : (3 * u + 1) + 1 + u = 4 * u + 2 := by omega
    rw [h]
  · have h : (4 * u + 2) + 1 = 3 + 4 * u := by omega
    rw [h]

/-- Concrete optimality witness for the Type B multiplier bound: p=13, d=2. -/
theorem typeB_multiplier_bound_attained_thirteen :
    4 * (2 * (1 * 2)) = 13 + 1 + 2 ∧ 2 = (13 + 3) / 8 := by
  decide

end ESExperiment
