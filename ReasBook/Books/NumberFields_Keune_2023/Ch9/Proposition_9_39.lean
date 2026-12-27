/-
Copyright (c) 2026 Yankun Wang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yankun Wang
-/
module

public import Mathlib.Algebra.Category.Grp.Abelian
public import Mathlib.Algebra.Category.Grp.EquivalenceGroupAddGroup
public import Mathlib.Algebra.Category.Grp.Injective
public import Mathlib.CategoryTheory.Abelian.Injective.Basic
public import Mathlib.Analysis.Complex.Polynomial.Basic
public import NumberFields_Keune_2023.Ch9.Definition_9_20_CharacterGroup
public import NumberFields_Keune_2023.Ch9.Proposition_9_39_Dual

/-! # Proposition 9.22 · Keune, *Number Fields* -/

@[expose] public section

open CategoryTheory

universe u

namespace CategoryTheory.BicartesianSq

/-- Precomposition on the character groups of two abelian groups. -/
def characterPullback {A B : CommGrpCat.{u}} (f : A ⟶ B) :
    CommGrpCat.of (CharacterGroup.characterGroup B) ⟶
      CommGrpCat.of (CharacterGroup.characterGroup A) :=
  CommGrpCat.ofHom (MonoidHom.compHom' f.hom)

open CategoryTheory.Limits Opposite

private abbrev coefficients := AddCommGrpCat.of (ULift.{u} (Additive ℂˣ))

private theorem coefficients_injective : Injective coefficients.{u} := by
  letI : DivisibleBy (Additive ℂˣ) ℕ :=
    divisibleByOfSMulRightSurj _ _ fun {n} hn x => by
      obtain ⟨z, hz⟩ := IsAlgClosed.exists_pow_nat_eq (x.toMul : ℂ) (Nat.pos_of_ne_zero hn)
      have hne : z ≠ 0 := by
        intro h
        rw [h, zero_pow hn] at hz
        exact x.toMul.ne_zero hz.symm
      refine ⟨Additive.ofMul (Units.mk0 z hne), ?_⟩
      apply Additive.toMul.injective
      apply Units.ext
      exact hz
  letI : DivisibleBy (Additive ℂˣ) ℤ := AddGroup.divisibleByIntOfDivisibleByNat _
  exact AddCommGrpCat.injective_of_divisible _

private abbrev additiveCharacterDual :=
  commGroupAddCommGroupEquivalence.functor.op ⋙ preadditiveYoneda.obj coefficients.{u} ⋙
    commGroupAddCommGroupEquivalence.inverse

private def asCharacter {A : CommGrpCat.{u}}
    (φ : CommGrpCat.toAddCommGrp.obj A ⟶ coefficients.{u}) : A →* ℂˣ where
  toFun a := (φ (Additive.ofMul a)).down.toMul
  map_one' := congrArg (fun z : ULift.{u} (Additive ℂˣ) => z.down.toMul) (map_zero φ.hom)
  map_mul' a b := congrArg (fun z : ULift.{u} (Additive ℂˣ) => z.down.toMul)
    (map_add φ.hom (Additive.ofMul a) (Additive.ofMul b))

private def fromCharacter {A : CommGrpCat.{u}} (χ : A →* ℂˣ) :
    CommGrpCat.toAddCommGrp.obj A ⟶ coefficients.{u} :=
  AddCommGrpCat.ofHom
    { toFun := fun a : Additive A => ULift.up (Additive.ofMul (χ a.toMul))
      map_zero' := congrArg (fun z : ℂˣ => ULift.up.{u} (Additive.ofMul z)) χ.map_one
      map_add' := fun a b => congrArg (fun z : ℂˣ => ULift.up.{u} (Additive.ofMul z))
        (χ.map_mul a.toMul b.toMul) }

private noncomputable def characterIso (A : CommGrpCat.{u}) :
    additiveCharacterDual.obj (op A) ≅ CommGrpCat.of (CharacterGroup.characterGroup A) :=
  MulEquiv.toCommGrpIso
    { toFun := fun φ => asCharacter φ.toAdd
      invFun := fun χ => Multiplicative.ofAdd (fromCharacter χ)
      left_inv := by
        intro φ
        change fromCharacter (asCharacter φ.toAdd) = φ.toAdd
        exact AddCommGrpCat.ext fun _ => rfl
      right_inv := by intro χ; ext a; rfl
      map_mul' := by intro φ ψ; ext a; rfl }

private theorem characterIso_naturality {A B : CommGrpCat.{u}} (f : A ⟶ B) :
    additiveCharacterDual.map f.op ≫ (characterIso A).hom =
      (characterIso B).hom ≫ characterPullback f := by
  ext φ a
  rfl

theorem bicartesianSq_dual {A₁ A₂ A₃ A₄ : CommGrpCat.{u}}
    {f₁ : A₁ ⟶ A₂} {f₂ : A₁ ⟶ A₃} {g₁ : A₂ ⟶ A₄} {g₂ : A₃ ⟶ A₄}
    (hsq : BicartesianSq f₁ f₂ g₁ g₂) :
    BicartesianSq (characterPullback g₂) (characterPullback g₁)
      (characterPullback f₂) (characterPullback f₁) := by
  let J := coefficients.{u}
  letI : (preadditiveYoneda.obj J).PreservesEpimorphisms :=
    (Injective.injective_iff_preservesEpimorphisms_preadditiveYoneda_obj J).mp coefficients_injective
  letI : (preadditiveYoneda.obj J).PreservesHomology :=
    Functor.preservesHomology_of_preservesEpis_and_kernels _
  letI : PreservesFiniteColimits (preadditiveYoneda.obj J) :=
    Functor.preservesFiniteColimits_of_preservesHomology _
  have hs := Square.isBicartesian_op_of_bicartesian hsq
  have h₁ := (hs.toIsPullback.map additiveCharacterDual).of_iso
    (characterIso _) (characterIso _) (characterIso _) (characterIso _)
    (characterIso_naturality _) (characterIso_naturality _)
    (characterIso_naturality _) (characterIso_naturality _)
  have h₂ := (hs.toIsPushout.map additiveCharacterDual).of_iso
    (characterIso _) (characterIso _) (characterIso _) (characterIso _)
    (characterIso_naturality _) (characterIso_naturality _)
    (characterIso_naturality _) (characterIso_naturality _)
  exact { h₁, h₂ with }

end CategoryTheory.BicartesianSq
