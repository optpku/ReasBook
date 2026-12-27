/-
Copyright (c) 2026 Yankun Wang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yankun Wang
-/
module

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.NumberTheory.NumberField.InfinitePlace.Basic
public import Mathlib.NumberTheory.NumberField.Units.Regulator

@[expose] public section

universe u

open NumberField NumberField.InfinitePlace
open scoped NumberField

namespace NumberField.Units

noncomputable section

open NumberField.Units.dirichletUnitTheorem

variable (K : Type u) [Field K] [NumberField K]

noncomputable def psiUnit (ε : (𝓞 K)ˣ) : InfinitePlace K → ℝ :=
  fun w ↦ (mult w : ℝ) * Real.log (w (ε : K))

theorem psiUnit_apply (ε : (𝓞 K)ˣ) (w : InfinitePlace K) :
    psiUnit K ε w = (mult w : ℝ) * Real.log (w (ε : K)) := rfl

noncomputable def psiUnitHom : Additive (𝓞 K)ˣ →+ (InfinitePlace K → ℝ) where
  toFun x := psiUnit K (Additive.toMul x)
  map_zero' := by
    funext w
    simp [psiUnit]
  map_add' := by
    intro x y
    funext w
    simp [psiUnit, Real.log_mul, mul_add]

theorem psiUnitHom_apply (ε : (𝓞 K)ˣ) (w : InfinitePlace K) :
    psiUnitHom K (Additive.ofMul ε) w = (mult w : ℝ) * Real.log (w (ε : K)) := rfl

theorem psiUnit_eq_logEmbedding (ε : (𝓞 K)ˣ) {w : InfinitePlace K} (hw : w ≠ w₀) :
    psiUnit K ε w = logEmbedding K (Additive.ofMul ε) ⟨w, hw⟩ := rfl

open scoped Classical in

noncomputable def parallelotopeMatrix (u : Fin (rank K) → (𝓞 K)ˣ) :
    Matrix (InfinitePlace K) (InfinitePlace K) ℝ :=
  Matrix.of fun w w' ↦
    if h : w = w₀ then 1 / Real.sqrt (Fintype.card (InfinitePlace K))
    else psiUnit K (u ((equivFinRank K).symm ⟨w, h⟩)) w'

end

end NumberField.Units
