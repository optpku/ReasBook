/-
Authors: Yankun Wang
-/

import ErdosStrausCongruences_Lopez_2024.Work.TypeBCore
import Mathlib.Data.Rat.Cast.Defs
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

namespace ESExperiment

def TypeBFractionAt (p d : Nat) : Prop :=
  ∃ u v : Nat, 0 < u ∧ 0 < v ∧
    (4 : ℚ) / p = 1 / (d * u * v : ℚ) + 1 / (d * u * p : ℚ) + 1 / (d * v * p : ℚ)

def TypeBFraction (p : Nat) : Prop :=
  ∃ d : Nat, 0 < d ∧ TypeBFractionAt p d

/-- Positive denominator clearing at exactly the witnesses in the paper. -/
theorem typeBFraction_equation_iff {p d u v : Nat}
    (hp : 0 < p) (hd : 0 < d) (hu : 0 < u) (hv : 0 < v) :
    ((4 : ℚ) / p = 1 / (d * u * v : ℚ) + 1 / (d * u * p : ℚ) + 1 / (d * v * p : ℚ)) ↔
      4 * (d * (u * v)) = p + u + v := by
  have hp0 : (p : ℚ) ≠ 0 := by exact_mod_cast (Nat.ne_of_gt hp)
  have hd0 : (d : ℚ) ≠ 0 := by exact_mod_cast (Nat.ne_of_gt hd)
  have hu0 : (u : ℚ) ≠ 0 := by exact_mod_cast (Nat.ne_of_gt hu)
  have hv0 : (v : ℚ) ≠ 0 := by exact_mod_cast (Nat.ne_of_gt hv)
  constructor
  · intro h
    have he : (4 : ℚ) * (d * (u * v)) = (p : ℚ) + u + v := by
      calc
        (4 : ℚ) * (d * (u * v)) = ((4 : ℚ) / p) * (p * d * u * v : ℚ) := by
          field_simp [hp0, hd0, hu0, hv0]
        _ = (1 / (d * u * v : ℚ) + 1 / (d * u * p : ℚ) + 1 / (d * v * p : ℚ)) *
            (p * d * u * v : ℚ) := by rw [h]
        _ = (p : ℚ) + u + v := by
          field_simp [hp0, hd0, hu0, hv0]
          ring
    exact_mod_cast he
  · intro h
    have he : (4 : ℚ) * (d * (u * v)) = (p : ℚ) + u + v := by exact_mod_cast h
    calc
      (4 : ℚ) / p = ((4 : ℚ) * (d * (u * v))) / (p * d * u * v : ℚ) := by
        field_simp [hp0, hd0, hu0, hv0]
      _ = ((p : ℚ) + u + v) / (p * d * u * v : ℚ) := by rw [he]
      _ = 1 / (d * u * v : ℚ) + 1 / (d * u * p : ℚ) + 1 / (d * v * p : ℚ) := by
        field_simp [hp0, hd0, hu0, hv0]
        ring

theorem typeBFractionAt_iff_core (p d : Nat) (hp : 0 < p) (hd : 0 < d) :
    TypeBFractionAt p d ↔ TypeBAt p d := by
  constructor
  · rintro ⟨u, v, hu, hv, he⟩
    exact ⟨u, v, hu, hv, (typeBFraction_equation_iff hp hd hu hv).mp he⟩
  · rintro ⟨u, v, hu, hv, he⟩
    exact ⟨u, v, hu, hv, (typeBFraction_equation_iff hp hd hu hv).mpr he⟩

theorem typeBFractionAt_iff_congruence (p d : Nat) (hp : 0 < p) (hd : 0 < d) :
    TypeBFractionAt p d ↔ BCongruence p d :=
  (typeBFractionAt_iff_core p d hp hd).trans (typeBAt_iff_congruence p d hp hd)

theorem typeBFraction_iff_core (p : Nat) (hp : 0 < p) :
    TypeBFraction p ↔ TypeB p := by
  constructor
  · rintro ⟨d, hd, h⟩
    exact ⟨d, hd, (typeBFractionAt_iff_core p d hp hd).mp h⟩
  · rintro ⟨d, hd, h⟩
    exact ⟨d, hd, (typeBFractionAt_iff_core p d hp hd).mpr h⟩

theorem typeBFraction_iff_exists_congruence (p : Nat) (hp : 0 < p) :
    TypeBFraction p ↔ ∃ d : Nat, 0 < d ∧ BCongruence p d :=
  (typeBFraction_iff_core p hp).trans (typeB_iff_exists_congruence p hp)

theorem typeBFraction_fourKAddOne_iff_factorCondition (k : Nat) :
    TypeBFraction (4 * k + 1) ↔ FactorCondition k :=
  (typeBFraction_iff_core (4 * k + 1) (by omega)).trans (typeB_iff_factorCondition k)

theorem typeBFraction_193 : TypeBFraction 193 :=
  (typeBFraction_iff_core 193 (by decide)).mpr typeB_193

theorem typeBFraction_2521 : TypeBFraction 2521 :=
  (typeBFraction_iff_core 2521 (by decide)).mpr typeB_2521

end ESExperiment
