/-
Copyright (c) 2026 Yankun Wang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yankun Wang
-/
module

public import Mathlib.Data.Complex.Basic
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import Mathlib.Tactic.LinearCombination
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Data.Set.Basic
public import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs

@[expose] public section

noncomputable section

namespace Complex

def moebius (A : GL (Fin 2) ℤ) (z : ℂ) : ℂ :=
  ((A 0 0 : ℂ) * z + (A 0 1 : ℂ)) / ((A 1 0 : ℂ) * z + (A 1 1 : ℂ))

private theorem rat_linear_eq_zero {z : ℂ} (hz : z ∉ Set.range (fun q : ℚ => (q : ℂ)))
    (a b : ℚ) (h : (a : ℂ) * z + (b : ℂ) = 0) : a = 0 ∧ b = 0 := by
  by_cases ha : a = 0
  · subst a
    simpa using h
  · exfalso
    apply hz
    refine ⟨-b/a, ?_⟩
    push_cast
    apply (div_eq_iff (by exact_mod_cast ha : (a : ℂ) ≠ 0)).mpr
    linear_combination -h

private theorem moebius_det_ne_zero (A : GL (Fin 2) ℤ) :
    A 0 0 * A 1 1 - A 0 1 * A 1 0 ≠ 0 := by
  simpa only [Matrix.det_fin_two] using (Matrix.isUnits_det_units A).ne_zero

theorem denom_moebius_ne_zero (A : GL (Fin 2) ℤ) {z : ℂ}
    (hz : z ∉ Set.range (fun q : ℚ => (q : ℂ))) :
    (A 1 0 : ℂ) * z + (A 1 1 : ℂ) ≠ 0  := by
  intro h
  have hx := rat_linear_eq_zero hz (A 1 0 : ℚ) (A 1 1 : ℚ) (by push_cast; exact h)
  obtain ⟨hc,hd⟩ := hx
  have hc' : A 1 0 = 0 := by exact_mod_cast hc
  have hd' : A 1 1 = 0 := by exact_mod_cast hd
  exact moebius_det_ne_zero A (by rw [hc',hd']; ring)

theorem moebius_notMem_range (A : GL (Fin 2) ℤ) {z : ℂ}
    (hz : z ∉ Set.range (fun q : ℚ => (q : ℂ))) :
    moebius A z ∉ Set.range (fun q : ℚ => (q : ℂ))  := by
  rintro ⟨q,hq⟩
  have h := (eq_div_iff (denom_moebius_ne_zero A hz)).mp hq
  have hl := rat_linear_eq_zero hz ((A 0 0 : ℚ) - q*(A 1 0)) ((A 0 1 : ℚ) - q*(A 1 1)) (by
    push_cast
    linear_combination -h)
  have hd : (A 0 0 : ℚ) * (A 1 1) - (A 0 1 : ℚ) * (A 1 0) = 0 := by
    linear_combination (A 1 1 : ℚ)*hl.1 - (A 1 0 : ℚ)*hl.2
  exact moebius_det_ne_zero A (by exact_mod_cast hd)

end Complex
