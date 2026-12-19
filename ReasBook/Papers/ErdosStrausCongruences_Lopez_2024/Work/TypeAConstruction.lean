/-
Authors: Yankun Wang
-/

import ErdosStrausCongruences_Lopez_2024.Work.TypeBCore
import Mathlib.Data.Rat.Cast.Defs
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

namespace ESExperiment

/-- Multiplying the Type A congruence by n gives the witness numerator. -/
theorem typeA_congruence_numerator_dvd {p d n : Nat} (hd : 0 < d) (hn : 0 < n)
    (h : (4 * d * n - 1) ∣ p + 4 * d) :
    (4 * d * n - 1) ∣ p * n + 1 := by
  let M := 4 * d * n - 1
  change M ∣ p + 4 * d at h
  have hdn : 1 ≤ d * n := Nat.mul_pos hd hn
  have hfour : 4 ≤ 4 * d * n := by
    simpa [Nat.mul_assoc] using Nat.mul_le_mul_left 4 hdn
  have hM : M + 1 = 4 * d * n := by dsimp [M]; omega
  obtain ⟨c, hc⟩ := h
  have hprod : M ∣ n * (p + 4 * d) := by
    refine ⟨n * c, ?_⟩
    rw [hc]
    ac_rfl
  have hpoly : n * (p + 4 * d) = p * n + 4 * d * n := by ring
  have hid : n * (p + 4 * d) = (p * n + 1) + M := by omega
  have hzero := Nat.mod_eq_zero_of_dvd hprod
  rw [hid] at hzero
  apply Nat.dvd_of_mod_eq_zero
  simpa [Nat.add_mod] using hzero

def TypeAParameterU (p d n : Nat) : Nat :=
  (p * n + 1) / (4 * d * n - 1)

/-- The constructive direction of the Type A congruence characterization. -/
theorem typeA_explicit_cleared_witness {p d n : Nat}
    (hp : 0 < p) (hd : 0 < d) (hn : 0 < n)
    (h : (4 * d * n - 1) ∣ p + 4 * d) :
    0 < TypeAParameterU p d n ∧ 0 < p * n ∧
      4 * (d * (TypeAParameterU p d n * (p * n))) =
        p * (1 + TypeAParameterU p d n + p * n) := by
  let M := 4 * d * n - 1
  let u := TypeAParameterU p d n
  have hdvd := typeA_congruence_numerator_dvd hd hn h
  have hmul : u * M = p * n + 1 := Nat.div_mul_cancel hdvd
  have hu : 0 < u := by
    apply Nat.pos_of_ne_zero
    intro hz
    rw [hz, Nat.zero_mul] at hmul
    omega
  have hdn : 1 ≤ d * n := Nat.mul_pos hd hn
  have hfour : 4 ≤ 4 * d * n := by
    simpa [Nat.mul_assoc] using Nat.mul_le_mul_left 4 hdn
  have hM : M + 1 = 4 * d * n := by dsimp [M]; omega
  have hlinear : 4 * (d * (u * n)) = p * n + 1 + u := by
    calc
      4 * (d * (u * n)) = u * (4 * d * n) := by ac_rfl
      _ = u * (M + 1) := by rw [hM]
      _ = p * n + 1 + u := by rw [Nat.mul_add, Nat.mul_one, hmul]
  refine ⟨hu, Nat.mul_pos hp hn, ?_⟩
  change 4 * (d * (u * (p * n))) = p * (1 + u + p * n)
  calc
    4 * (d * (u * (p * n))) = p * (4 * (d * (u * n))) := by ac_rfl
    _ = p * (p * n + 1 + u) := by rw [hlinear]
    _ = p * (1 + u + p * n) := by ring

theorem typeA_cleared_of_congruence {p d n : Nat}
    (hp : 0 < p) (hd : 0 < d) (hn : 0 < n)
    (h : (4 * d * n - 1) ∣ p + 4 * d) :
    ∃ u v : Nat, 0 < u ∧ 0 < v ∧ 4 * (d * (u * v)) = p * (1 + u + v) := by
  obtain ⟨hu, hv, he⟩ := typeA_explicit_cleared_witness hp hd hn h
  exact ⟨TypeAParameterU p d n, p * n, hu, hv, he⟩

/-- Clearing exactly the positive Type A denominators in the source. -/
theorem typeA_fraction_equation_iff {p d u v : Nat}
    (hp : 0 < p) (hd : 0 < d) (hu : 0 < u) (hv : 0 < v) :
    ((4 : ℚ) / p = 1 / (d * u : ℚ) + 1 / (d * v : ℚ) + 1 / (d * u * v : ℚ)) ↔
      4 * (d * (u * v)) = p * (1 + u + v) := by
  have hp0 : (p : ℚ) ≠ 0 := by exact_mod_cast (Nat.ne_of_gt hp)
  have hd0 : (d : ℚ) ≠ 0 := by exact_mod_cast (Nat.ne_of_gt hd)
  have hu0 : (u : ℚ) ≠ 0 := by exact_mod_cast (Nat.ne_of_gt hu)
  have hv0 : (v : ℚ) ≠ 0 := by exact_mod_cast (Nat.ne_of_gt hv)
  constructor
  · intro h
    have he : (4 : ℚ) * (d * (u * v)) = (p : ℚ) * (1 + u + v) := by
      calc
        (4 : ℚ) * (d * (u * v)) = ((4 : ℚ) / p) * (p * d * u * v : ℚ) := by
          field_simp [hp0, hd0, hu0, hv0]
        _ = (1 / (d * u : ℚ) + 1 / (d * v : ℚ) + 1 / (d * u * v : ℚ)) *
            (p * d * u * v : ℚ) := by rw [h]
        _ = (p : ℚ) * (1 + u + v) := by
          field_simp [hp0, hd0, hu0, hv0]
          ring
    exact_mod_cast he
  · intro h
    have he : (4 : ℚ) * (d * (u * v)) = (p : ℚ) * (1 + u + v) := by exact_mod_cast h
    calc
      (4 : ℚ) / p = ((4 : ℚ) * (d * (u * v))) / (p * d * u * v : ℚ) := by
        field_simp [hp0, hd0, hu0, hv0]
      _ = ((p : ℚ) * (1 + u + v)) / (p * d * u * v : ℚ) := by rw [he]
      _ = 1 / (d * u : ℚ) + 1 / (d * v : ℚ) + 1 / (d * u * v : ℚ) := by
        field_simp [hp0, hd0, hu0, hv0]
        ring

theorem typeA_fractions_of_congruence {p d n : Nat}
    (hp : 0 < p) (hd : 0 < d) (hn : 0 < n)
    (h : (4 * d * n - 1) ∣ p + 4 * d) :
    ∃ u v : Nat, 0 < u ∧ 0 < v ∧
      (4 : ℚ) / p = 1 / (d * u : ℚ) + 1 / (d * v : ℚ) + 1 / (d * u * v : ℚ) := by
  obtain ⟨u, v, hu, hv, he⟩ := typeA_cleared_of_congruence hp hd hn h
  exact ⟨u, v, hu, hv, (typeA_fraction_equation_iff hp hd hu hv).mpr he⟩

end ESExperiment
