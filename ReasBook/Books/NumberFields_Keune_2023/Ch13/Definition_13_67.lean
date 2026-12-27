/-
Copyright (c) 2026 Yankun Wang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yankun Wang
-/
module

public import NumberFields_Keune_2023.Ch13.Notation_13_66_Conorm

open NumberField

noncomputable section

@[expose] public section

universe u

namespace NumberField

variable {K L : Type u} [Field K] [Field L] [NumberField K] [NumberField L]
  [Algebra K L] [FiniteDimensional K L]

noncomputable def DirichletCharKernel (K L : Type u) [Field K] [Field L] [NumberField K]
    [NumberField L] [Algebra K L] [FiniteDimensional K L] : Subgroup (Modulus.globalRayCharacters K) :=
  MonoidHom.ker (conorm K L)

def IsDirichletCharFor (K L : Type u) [Field K] [Field L] [NumberField K] [NumberField L]
    [Algebra K L] [FiniteDimensional K L] (χ : Modulus.globalRayCharacters K) : Prop :=
  χ ∈ DirichletCharKernel K L

theorem dirichletCharKernel_def (K L : Type u) [Field K] [Field L] [NumberField K]
    [NumberField L] [Algebra K L] [FiniteDimensional K L] :
    DirichletCharKernel K L = MonoidHom.ker (conorm K L) :=
  rfl

theorem mem_dirichletCharKernel_iff (χ : Modulus.globalRayCharacters K) :
    χ ∈ DirichletCharKernel K L ↔ χ ∈ MonoidHom.ker (conorm K L) := Iff.rfl

theorem mem_dirichletCharKernel_iff_conorm_eq_one (χ : Modulus.globalRayCharacters K) :
    χ ∈ DirichletCharKernel K L ↔ conorm K L χ = 1 := MonoidHom.mem_ker

theorem isDirichletCharFor_def (χ : Modulus.globalRayCharacters K) :
    IsDirichletCharFor K L χ = (χ ∈ DirichletCharKernel K L) :=
  rfl

theorem isDirichletCharFor_iff (χ : Modulus.globalRayCharacters K) :
    IsDirichletCharFor K L χ ↔ conorm K L χ = 1 := MonoidHom.mem_ker

theorem isDirichletCharFor_iff_mem (χ : Modulus.globalRayCharacters K) :
    IsDirichletCharFor K L χ ↔ χ ∈ DirichletCharKernel K L := Iff.rfl

end NumberField
