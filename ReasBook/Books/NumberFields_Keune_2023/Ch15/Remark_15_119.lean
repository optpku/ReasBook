/-
Copyright (c) 2026 Yankun Wang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yankun Wang
-/
module

public import NumberFields_Keune_2023.Ch15.Proposition_15_118
public import NumberFields_Keune_2023.Ch15.Remark_15_119_DualArtin
public import NumberFields_Keune_2023.Ch15.Proposition_15_95
public import NumberFields_Keune_2023.Ch13.Definition_13_53_DirichletCharacter

@[expose] public section

noncomputable section

universe u

namespace NumberField

variable {K K₁ K₂ : Type u} [Field K] [NumberField K] [Field K₁] [NumberField K₁] [Field K₂]
  [NumberField K₂] [Algebra K K₁] [Algebra K₁ K₂] [Algebra K K₂] [IsScalarTower K K₁ K₂]
  [FiniteDimensional K K₂] [IsGalois K K₂]

def intermediateFieldImage (K K₁ K₂ : Type u) [Field K] [NumberField K] [Field K₁]
    [NumberField K₁] [Field K₂] [NumberField K₂] [Algebra K K₁] [Algebra K₁ K₂] [Algebra K K₂]
    [IsScalarTower K K₁ K₂] : IntermediateField K K₂ :=
  (⊥ : IntermediateField K₁ K₂).restrictScalars K

noncomputable def artinFromFrobenius (F L : Type u)
    [Field F] [NumberField F] [Field L] [NumberField L] [Algebra F L]
    [FiniteDimensional F L] [IsGalois F L] : GeneralizedArtinMap F L :=
  GeneralizedArtinMap.fromFrobenius F L

open scoped NumberField nonZeroDivisors

def levelOneDescendAlongSurjection {A B C : Type u} [Group A] [Group B] [Group C]
    (q : A →* B) (hq : Function.Surjective q) (f : A →* C) (h : q.ker ≤ f.ker) :
    B →* C :=
  let e := QuotientGroup.liftEquiv q.ker hq rfl
  (QuotientGroup.lift q.ker f h).comp e.symm.toMonoidHom

variable (E : IntermediateField K K₂) [NumberField E] [FiniteDimensional E K₂] [IsGalois E K₂]

end NumberField
