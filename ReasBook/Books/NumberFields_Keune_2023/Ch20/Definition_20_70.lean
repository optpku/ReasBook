/-
Copyright (c) 2026 Yankun Wang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yankun Wang
-/
module

public import NumberFields_Keune_2023.Ch20.Notation_20_27_IdeleClassGroup
public import Mathlib.RingTheory.Norm.Defs

@[expose] public section

open scoped NumberField nonZeroDivisors
open IsDedekindDomain

noncomputable section

universe u

namespace NumberField

variable {K L : Type u} [Field K] [Field L] [NumberField K] [NumberField L] [Algebra K L]
  [FiniteDimensional K L]

/-- A multiplicative idèle norm compatible with the field norm on the
diagonal descends to the norm of idèle classes. -/
theorem existsUnique_ideleClassNorm_of_principal_compatibility
    (N : IdeleGroup L →* IdeleGroup K)
    (hN : ∀ a : Lˣ, N (principalIdele L a) = principalIdele K (Units.map (Algebra.norm K) a)) :
    ∃! Nclass : IdeleClassGroup L →* IdeleClassGroup K,
      Nclass.comp (IdeleClassGroup.mk L) = (IdeleClassGroup.mk K).comp N := by
  let f := (IdeleClassGroup.mk K).comp N
  have h : principalIdeleSubgroup L ≤ f.ker := by
    rintro _ ⟨a,rfl⟩
    change IdeleClassGroup.mk K (N (principalIdele L a)) = 1
    rw [hN,IdeleClassGroup.mk_principalIdele]
  refine ⟨QuotientGroup.lift _ f h,rfl,?_⟩
  intro g hg
  apply MonoidHom.ext
  intro y
  obtain ⟨x,rfl⟩ := IdeleClassGroup.mk_surjective L y
  exact DFunLike.congr_fun hg x

end NumberField
