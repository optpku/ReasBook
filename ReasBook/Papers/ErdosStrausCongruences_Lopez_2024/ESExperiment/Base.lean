/-
Authors: Yankun Wang
-/

import ErdosStrausCongruences_Lopez_2024.Work.TypeBCore
import Mathlib.Data.Nat.GCD.Basic
import Mathlib.Data.Rat.Cast.Defs
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
Shared source-facing definitions for the independent local experiment.
The natural-number equation and the positive rational unit-fraction equation
are connected by an actual denominator-clearing proof.
-/

namespace ESExperiment

def Solution (p x y z : ℕ) : Prop :=
  0 < p ∧ 0 < x ∧ 0 < y ∧ 0 < z ∧
    4 * x * y * z = p * (y * z + x * z + x * y)

def HasES (p : ℕ) : Prop := ∃ x y z : ℕ, Solution p x y z

def TypeAWith (p d u v : ℕ) : Prop :=
  0 < d ∧ 0 < u ∧ 0 < v ∧ 4 * (d * (u * v)) = p * (1 + u + v)

def HasTypeA (p : ℕ) : Prop := ∃ d u v : ℕ, TypeAWith p d u v

def TypeI (p x y z : ℕ) : Prop :=
  Solution p x y z ∧ Nat.gcd p x = 1 ∧ Nat.gcd p y = 1 ∧ Nat.gcd p z = p

def TypeII (p x y z : ℕ) : Prop :=
  Solution p x y z ∧ Nat.gcd p y = p ∧ Nat.gcd p z = p ∧ Nat.gcd p x = 1

def HasTypeI (p : ℕ) : Prop := ∃ x y z : ℕ, TypeI p x y z

def HasTypeII (p : ℕ) : Prop := ∃ x y z : ℕ, TypeII p x y z

/-- Clearing precisely the positive denominators appearing in the source. -/
theorem cleared_equation_iff_fraction {p x y z : ℕ}
    (hp : 0 < p) (hx : 0 < x) (hy : 0 < y) (hz : 0 < z) :
    (4 * x * y * z = p * (y * z + x * z + x * y)) ↔
      (4 : ℚ) / p = 1 / x + 1 / y + 1 / z := by
  have hp0 : (p : ℚ) ≠ 0 := by exact_mod_cast Nat.ne_of_gt hp
  have hx0 : (x : ℚ) ≠ 0 := by exact_mod_cast Nat.ne_of_gt hx
  have hy0 : (y : ℚ) ≠ 0 := by exact_mod_cast Nat.ne_of_gt hy
  have hz0 : (z : ℚ) ≠ 0 := by exact_mod_cast Nat.ne_of_gt hz
  constructor
  · intro h
    have hq : (4 : ℚ) * x * y * z = (p : ℚ) * (y * z + x * z + x * y) := by
      exact_mod_cast h
    calc
      (4 : ℚ) / p = ((4 : ℚ) * x * y * z) / (p * x * y * z : ℚ) := by
        field_simp [hp0, hx0, hy0, hz0]
      _ = ((p : ℚ) * (y * z + x * z + x * y)) / (p * x * y * z : ℚ) := by rw [hq]
      _ = 1 / (x : ℚ) + 1 / (y : ℚ) + 1 / (z : ℚ) := by
        field_simp [hp0, hx0, hy0, hz0]
  · intro h
    have hq : (4 : ℚ) * x * y * z = (p : ℚ) * (y * z + x * z + x * y) := by
      calc
        (4 : ℚ) * x * y * z = ((4 : ℚ) / p) * (p * x * y * z : ℚ) := by
          field_simp [hp0, hx0, hy0, hz0]
        _ = (1 / (x : ℚ) + 1 / (y : ℚ) + 1 / (z : ℚ)) * (p * x * y * z : ℚ) := by
          rw [h]
        _ = (p : ℚ) * (y * z + x * z + x * y) := by
          field_simp [hp0, hx0, hy0, hz0]
    exact_mod_cast hq

/-- Full source-facing solution predicate in rational notation. -/
theorem solution_iff_fraction (p x y z : ℕ) :
    Solution p x y z ↔
      0 < p ∧ 0 < x ∧ 0 < y ∧ 0 < z ∧
        (4 : ℚ) / p = 1 / x + 1 / y + 1 / z := by
  constructor
  · rintro ⟨hp, hx, hy, hz, he⟩
    exact ⟨hp, hx, hy, hz, (cleared_equation_iff_fraction hp hx hy hz).mp he⟩
  · rintro ⟨hp, hx, hy, hz, he⟩
    exact ⟨hp, hx, hy, hz, (cleared_equation_iff_fraction hp hx hy hz).mpr he⟩

theorem hasES_iff_fraction (p : ℕ) :
    HasES p ↔
      ∃ x y z : ℕ, 0 < p ∧ 0 < x ∧ 0 < y ∧ 0 < z ∧
        (4 : ℚ) / p = 1 / x + 1 / y + 1 / z := by
  constructor
  · rintro ⟨x, y, z, h⟩
    exact ⟨x, y, z, (solution_iff_fraction p x y z).mp h⟩
  · rintro ⟨x, y, z, h⟩
    exact ⟨x, y, z, (solution_iff_fraction p x y z).mpr h⟩

/-- The Type A polynomial equation produces the paper's displayed triple. -/
theorem typeAWith_solution {p d u v : ℕ} (hp : 0 < p) (h : TypeAWith p d u v) :
    Solution p (d * u) (d * v) (d * u * v) := by
  obtain ⟨hd, hu, hv, he⟩ := h
  refine ⟨hp, Nat.mul_pos hd hu, Nat.mul_pos hd hv,
    Nat.mul_pos (Nat.mul_pos hd hu) hv, ?_⟩
  calc
    4 * (d * u) * (d * v) * (d * u * v) =
        (d * d * u * v) * (4 * (d * (u * v))) := by ring
    _ = (d * d * u * v) * (p * (1 + u + v)) := by rw [he]
    _ = p * ((d * v) * (d * u * v) + (d * u) * (d * u * v) + (d * u) * (d * v)) := by
      ring

/-- The Type B core equation produces the paper's displayed triple. -/
theorem typeBWith_solution {p d u v : ℕ} (hp : 0 < p)
    (hd : 0 < d) (hu : 0 < u) (hv : 0 < v)
    (he : 4 * (d * (u * v)) = p + u + v) :
    Solution p (d * u * v) (d * u * p) (d * v * p) := by
  refine ⟨hp, Nat.mul_pos (Nat.mul_pos hd hu) hv,
    Nat.mul_pos (Nat.mul_pos hd hu) hp, Nat.mul_pos (Nat.mul_pos hd hv) hp, ?_⟩
  calc
    4 * (d * u * v) * (d * u * p) * (d * v * p) =
        (d * d * u * v * p * p) * (4 * (d * (u * v))) := by ring
    _ = (d * d * u * v * p * p) * (p + u + v) := by rw [he]
    _ = p * ((d * u * p) * (d * v * p) + (d * u * v) * (d * v * p) +
        (d * u * v) * (d * u * p)) := by ring

theorem hasTypeA_hasES {p : ℕ} (hp : 0 < p) (h : HasTypeA p) : HasES p := by
  obtain ⟨d, u, v, hA⟩ := h
  exact ⟨d * u, d * v, d * u * v, typeAWith_solution hp hA⟩

theorem typeB_hasES {p : ℕ} (hp : 0 < p) (h : TypeB p) : HasES p := by
  obtain ⟨d, hd, u, v, hu, hv, he⟩ := h
  exact ⟨d * u * v, d * u * p, d * v * p, typeBWith_solution hp hd hu hv he⟩

/-- The standard scaling construction used in the source's discussion of
prime and composite values. -/
theorem solution_scale {p x y z m : ℕ} (hm : 0 < m) (h : Solution p x y z) :
    Solution (m * p) (m * x) (m * y) (m * z) := by
  obtain ⟨hp, hx, hy, hz, he⟩ := h
  refine ⟨Nat.mul_pos hm hp, Nat.mul_pos hm hx, Nat.mul_pos hm hy, Nat.mul_pos hm hz, ?_⟩
  calc
    4 * (m * x) * (m * y) * (m * z) = (m * m * m) * (4 * x * y * z) := by ring
    _ = (m * m * m) * (p * (y * z + x * z + x * y)) := by rw [he]
    _ = (m * p) * ((m * y) * (m * z) + (m * x) * (m * z) + (m * x) * (m * y)) := by ring

theorem hasES_scale {p m : ℕ} (hm : 0 < m) (h : HasES p) : HasES (m * p) := by
  obtain ⟨x, y, z, hs⟩ := h
  exact ⟨m * x, m * y, m * z, solution_scale hm hs⟩

end ESExperiment
