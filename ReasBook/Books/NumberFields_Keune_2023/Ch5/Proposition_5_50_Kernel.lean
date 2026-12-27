/-
Copyright (c) 2026 Yankun Wang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yankun Wang
-/
module

public import NumberFields_Keune_2023.Ch5.Remark_5_88_Mesh
public import Mathlib.NumberTheory.NumberField.Units.DirichletTheorem

@[expose] public section

universe u

open NumberField NumberField.InfinitePlace
open scoped NumberField

namespace NumberField.Units

noncomputable section

variable (K : Type u) [Field K] [NumberField K]

theorem psiUnitHom_eq_zero_iff_logEmbedding_eq_zero (x : Additive (𝓞 K)ˣ) :
    psiUnitHom K x = 0 ↔ logEmbedding K x = 0 := by
  change psiUnit K x.toMul = 0 ↔ logEmbedding K (Additive.ofMul x.toMul) = 0
  rw [dirichletUnitTheorem.logEmbedding_eq_zero_iff, mem_torsion]
  constructor
  · intro h w
    exact dirichletUnitTheorem.mult_log_place_eq_zero.mp (congrFun h w)
  · intro h
    funext w
    exact dirichletUnitTheorem.mult_log_place_eq_zero.mpr (h w)

theorem torsion_le_ker_psiUnitHom : (torsion K).toAddSubgroup ≤ (psiUnitHom K).ker := by
  rw [← dirichletUnitTheorem.logEmbedding_ker]
  exact fun x hx ↦ (psiUnitHom_eq_zero_iff_logEmbedding_eq_zero K x).mpr hx

theorem ker_psiUnitHom_le_torsion : (psiUnitHom K).ker ≤ (torsion K).toAddSubgroup := by
  rw [← dirichletUnitTheorem.logEmbedding_ker]
  exact fun x hx ↦ (psiUnitHom_eq_zero_iff_logEmbedding_eq_zero K x).mp hx

theorem mem_psiUnitHom_ker (x : Additive (𝓞 K)ˣ) :
    x ∈ (psiUnitHom K).ker ↔ Additive.toMul x ∈ torsion K := by
  exact ⟨fun hx ↦ ker_psiUnitHom_le_torsion K hx, fun hx ↦ torsion_le_ker_psiUnitHom K hx⟩

end

end NumberField.Units
