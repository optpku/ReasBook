/-
Copyright (c) 2026 Yankun Wang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yankun Wang
-/
module

public import NumberFields_Keune_2023.Ch15.Exercise_15_98_Transfer
public import NumberFields_Keune_2023.Ch15.Proposition_15_95
public import Mathlib.Algebra.Group.Hom.Instances
public import Mathlib.Data.Complex.Basic
public import Mathlib.FieldTheory.Galois.Basic
public import Mathlib.GroupTheory.Abelianization.Defs

@[expose] public section

noncomputable section

universe u

namespace NumberField

variable {K L : Type u} [Field K] [NumberField K] [Field L] [NumberField L] [Algebra K L]
  [FiniteDimensional K L] [IsGalois K L]

noncomputable def generalizedDualArtinMap (Φ : GeneralizedArtinMap K L) :
    (Abelianization Gal(L/K) →* ℂˣ) →* (unramifiedIdealGroup K L →* ℂˣ) :=
  MonoidHom.compHom' Φ.toFun

noncomputable def transferDual (K' : IntermediateField K L) :
    (Abelianization Gal(L/K') →* ℂˣ) →* (Abelianization Gal(L/K) →* ℂˣ) :=
  MonoidHom.compHom'
    ((Abelianization.map (IntermediateField.fixingSubgroupEquiv K').toMonoidHom).comp
      (Subgroup.transfer K'.fixingSubgroup))

noncomputable def idealExtensionDual (K' : IntermediateField K L) :
    (unramifiedIdealGroup K' L →* ℂˣ) →* (unramifiedIdealGroup K L →* ℂˣ) :=
  MonoidHom.compHom' (unramifiedIdealGroupExtension K K' L)

end NumberField
