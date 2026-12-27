/-
Copyright (c) 2026 Yankun Wang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yankun Wang
-/
module

public import NumberFields_Keune_2023.Ch15.Proposition_15_90_Equality
public import NumberFields_Keune_2023.Ch14.Definition_14_61
public import NumberFields_Keune_2023.Ch15.Theorem_15_13_ClassField
public import Mathlib.FieldTheory.Galois.Basic
public import Mathlib.FieldTheory.Galois.Abelian
public import Mathlib.FieldTheory.Galois.Notation
public import Mathlib.GroupTheory.Commutator.Basic

/-! # Proposition 15.58 · Keune, *Number Fields* -/

@[expose] public section

open scoped IntermediateField

noncomputable section

universe u

namespace NumberField

variable {K L HK HL ι : Type u} [Field K] [NumberField K] [Field L] [NumberField L]
  [Algebra K L] [FiniteDimensional K L] [IsGalois K L] [CommGroup HK]
  [Group HL] [Preorder ι] [IsDirectedOrder ι]

theorem classField_eq_fixedField_commutator (S : ConormSystem K L HK HL ι) (X : Subgroup HK)
    (hX : S.HLK = X) (K_X : IntermediateField K L) (hK_X : IsClassField K HK X K_X)
    (r : HK ≃* Modulus.globalRayCharacters K)
    (hL : S.HLK.map r.toMonoidHom = DirichletCharKernel K L)
    (hreal : X.map r.toMonoidHom = DirichletCharKernel K K_X) :
    K_X = IntermediateField.fixedField (commutator Gal(L/K)) := by
  letI : IsAbelianGalois K K_X := hK_X.2.2.1
  apply NFCommutator.unique
  rw [← hreal,← hL,hX]

/-- The fixed field `L^{G'}` of the commutator subgroup of `G = Gal(L/K)` is Galois over `K`: it is
the fixed field of a normal subgroup of `Gal(L/K)`. -/
theorem isGalois_fixedField_commutator :
    IsGalois K (IntermediateField.fixedField (commutator Gal(L/K))) := by infer_instance

/-- The fixed field `L^{G'}` of the commutator subgroup of `G = Gal(L/K)` is abelian over `K`:
its Galois group is a quotient of `Gal(L/K)` by a subgroup containing the commutator. -/
theorem isAbelianGalois_fixedField_commutator :
    IsAbelianGalois K (IntermediateField.fixedField (commutator Gal(L/K))) := NFCommutator.abelian

theorem isClassField_fixedField_commutator (S : ConormSystem K L HK HL ι) (X : Subgroup HK)
    (hX : S.HLK = X) (K_X : IntermediateField K L) (hK_X : IsClassField K HK X K_X)
    (r : HK ≃* Modulus.globalRayCharacters K)
    (hL : S.HLK.map r.toMonoidHom = DirichletCharKernel K L)
    (hreal : X.map r.toMonoidHom = DirichletCharKernel K K_X) :
    Nonempty (K_X ≃ₐ[K] IntermediateField.fixedField (commutator Gal(L/K))) := by
  exact ⟨IntermediateField.equivOfEq
    (classField_eq_fixedField_commutator S X hX K_X hK_X r hL hreal)⟩

end NumberField

namespace NumberField

/-- The fixed field of the commutator realizes exactly the Dirichlet character
group of the original Galois extension. -/
theorem isClassFieldFor_dirichletCharKernel_fixedField_commutator
    {K L : Type u} [Field K] [Field L] [NumberField K] [NumberField L]
    [Algebra K L] [FiniteDimensional K L] [IsGalois K L] :
    let E := IntermediateField.fixedField (commutator (L ≃ₐ[K] L))
    ∃ hE : NumberField E, letI := hE
      IsClassFieldFor K (DirichletCharKernel K L) E := by
  exact ⟨inferInstance,NFCommutator.kernel_finite,inferInstance,
    NFCommutator.abelian,NFCommutator.equality.symm⟩

end NumberField
