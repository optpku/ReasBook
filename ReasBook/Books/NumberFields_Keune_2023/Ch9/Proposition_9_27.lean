/-
Copyright (c) 2026 Yankun Wang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yankun Wang
-/
module

public import Mathlib.Algebra.Exact.Basic
public import Mathlib.Algebra.Group.Hom.Instances
public import Mathlib.Algebra.Category.Grp.EquivalenceGroupAddGroup
public import Mathlib.Algebra.Category.Grp.Injective
public import Mathlib.Algebra.Category.Grp.EpiMono
public import Mathlib.Analysis.Complex.Polynomial.Basic

/-! # Proposition 9.17 · Keune, *Number Fields* -/

@[expose] public section

universe u

open CategoryTheory

namespace CharacterGroup

abbrev coefficients := AddCommGrpCat.of (ULift.{u} (Additive ℂˣ))

theorem coefficients_injective : Injective coefficients.{u} := by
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

/-- Recover an ordinary complex character from a morphism to the lifted coefficients. -/
def asCharacter {A : CommGrpCat.{u}}
    (φ : CommGrpCat.toAddCommGrp.obj A ⟶ coefficients.{u}) : A →* ℂˣ where
  toFun a := (φ (Additive.ofMul a)).down.toMul
  map_one' := congrArg (fun z : ULift.{u} (Additive ℂˣ) => z.down.toMul) (map_zero φ.hom)
  map_mul' a b := congrArg (fun z : ULift.{u} (Additive ℂˣ) => z.down.toMul)
    (map_add φ.hom (Additive.ofMul a) (Additive.ofMul b))

/-- View a complex character as a morphism to the lifted coefficients. -/
def fromCharacter {A : CommGrpCat.{u}} (χ : A →* ℂˣ) :
    CommGrpCat.toAddCommGrp.obj A ⟶ coefficients.{u} :=
  AddCommGrpCat.ofHom
    { toFun := fun a : Additive A => ULift.up (Additive.ofMul (χ a.toMul))
      map_zero' := congrArg (fun z : ℂˣ => ULift.up.{u} (Additive.ofMul z)) χ.map_one
      map_add' := fun a b => congrArg (fun z : ℂˣ => ULift.up.{u} (Additive.ofMul z))
        (χ.map_mul a.toMul b.toMul) }

theorem dual_injective_of_surjective {A A'' : Type u} [CommGroup A] [CommGroup A'']
    (g : A →* A'') (hg : Function.Surjective g) :
    Function.Injective (MonoidHom.compHom' g : (A'' →* ℂˣ) →* (A →* ℂˣ)) := by
  intro χ ψ h
  exact (MonoidHom.cancel_right hg).mp h

theorem dual_mulExact {A' A A'' : Type u} [CommGroup A'] [CommGroup A] [CommGroup A'']
    (f : A' →* A) (g : A →* A'') (hg : Function.Surjective g)
    (hex : Function.MulExact f g) :
    Function.MulExact (MonoidHom.compHom' g : (A'' →* ℂˣ) →* (A →* ℂˣ))
      (MonoidHom.compHom' f : (A →* ℂˣ) →* (A' →* ℂˣ)) := by
  intro χ
  constructor
  · intro h
    have hk : g.ker ≤ χ.ker := by
      intro x hx
      obtain ⟨a, rfl⟩ := (hex x).mp hx
      exact DFunLike.congr_fun h a
    exact ⟨g.liftOfSurjective hg ⟨χ, hk⟩, g.liftOfRightInverse_comp _ (Function.rightInverse_surjInv hg) _⟩
  · rintro ⟨ψ, rfl⟩
    apply MonoidHom.ext
    intro a
    change ψ (g (f a)) = 1
    rw [hex.apply_apply_eq_one, map_one]

theorem dual_surjective_of_injective {A' A : Type u} [CommGroup A'] [CommGroup A]
    (f : A' →* A) (hf : Function.Injective f) :
    Function.Surjective (MonoidHom.compHom' f : (A →* ℂˣ) →* (A' →* ℂˣ)) := by
  let i : CommGrpCat.toAddCommGrp.obj (CommGrpCat.of A') ⟶
      CommGrpCat.toAddCommGrp.obj (CommGrpCat.of A) := AddCommGrpCat.ofHom f.toAdditive
  letI : Mono i := (AddCommGrpCat.mono_iff_injective i).mpr hf
  letI : Injective coefficients.{u} := coefficients_injective
  intro χ
  let χ' := fromCharacter (A := CommGrpCat.of A') χ
  refine ⟨asCharacter (A := CommGrpCat.of A) (Injective.factorThru χ' i), ?_⟩
  apply MonoidHom.ext
  intro a
  exact congrArg (fun h : CommGrpCat.toAddCommGrp.obj (CommGrpCat.of A') ⟶ coefficients.{u} =>
    (h (Additive.ofMul a)).down.toMul) (Injective.comp_factorThru χ' i)

end CharacterGroup
