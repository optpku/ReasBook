/-
Copyright (c) 2026 Yankun Wang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yankun Wang
-/
module

public import NumberFields_Keune_2023.Ch12.Definition_12_64_GaloisModule

@[expose] public section

noncomputable section

universe u v

variable {K : Type u} {L : Type v} [Field K] [Field L] [Algebra K L]

namespace GaloisModule

def HasDescent (A : GaloisModule K L) : Prop :=
  ∀ H : Subgroup Gal(L/K), Function.Bijective (A.descentMap H)

noncomputable def descentAddEquiv (A : GaloisModule K L) (h : A.HasDescent)
    (H : Subgroup Gal(L/K)) : A.obj (IntermediateField.fixedField H) ≃+ A.fixedSubgroup H :=
  AddEquiv.ofBijective (A.descentMap H) (h H)

end GaloisModule
