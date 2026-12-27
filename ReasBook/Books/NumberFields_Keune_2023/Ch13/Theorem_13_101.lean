/-
Copyright (c) 2026 Yankun Wang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yankun Wang
-/
module

public import NumberFields_Keune_2023.Ch13.Theorem_13_101_Level
public import NumberFields_Keune_2023.Ch13.Definition_13_53
public import NumberFields_Keune_2023.Ch13.Proposition_13_63
public import Mathlib.FieldTheory.Galois.Basic

/-! # Theorem 13.44 · Keune, *Number Fields* -/

@[expose] public section

universe u

namespace NumberField.ArtinAtModulus

/-- The characters of `L/K` are the primitive ray characters of `K` trivial on
norms from the induced modulus. Primitive representatives carry their conductor. -/
structure NormTrivialPrimitiveCharacter
    (K L : Type u) [Field K] [Field L] [NumberField K] [NumberField L]
    [Algebra K L] [FiniteDimensional K L] where
  level : Modulus K
  character : Modulus.DirichletChar K level
  primitive : Modulus.IsPrimitive character
  trivialOnNorms : ∀ a : (level.induce L).coprimeSubgroup,
    character (Modulus.RayClassGroup.mk level (level.normHom L a)) = 1

open Modulus
open scoped NumberField
set_option backward.isDefEq.respectTransparency false

section
variable {K L : Type u} [Field K] [Field L] [NumberField K] [NumberField L]
  [Algebra K L] [FiniteDimensional K L]

set_option maxHeartbeats 1500000 in
theorem primitive_unique (a b : NormTrivialPrimitiveCharacter K L)
    {M : Modulus K} {χ : DirichletChar K M}
    (ha : a.level ∣ M) (hb : b.level ∣ M)
    (ia : Induces ha a.character χ) (ib : Induces hb b.character χ) : a = b := by
  have e := eq_of_isPrimitive_induces ha hb a.primitive b.primitive ia ib
  rcases a with ⟨m,α,_,_⟩
  rcases b with ⟨n,β,_,_⟩
  change m = n at e
  subst n
  have eq : α = β := by
    apply MonoidHom.ext
    intro x
    obtain ⟨y,rfl⟩ := RayClassGroup.transition_surjective_of_dvd ha x
    exact (DFunLike.congr_fun ((induces_iff_comp_transition ha α χ).mp ia) y).symm.trans
      (DFunLike.congr_fun ((induces_iff_comp_transition hb β χ).mp ib) y)
  subst β
  rfl

set_option maxHeartbeats 1500000 in
theorem finite_set_bound (S : Finset (NormTrivialPrimitiveCharacter K L)) :
    S.card ≤ Module.finrank K L := by
  obtain ⟨M,h⟩ : ∃ M : Modulus K, ∀ a : S, a.val.level ≤ M := by
    let lev : NormTrivialPrimitiveCharacter K L → Modulus K := NormTrivialPrimitiveCharacter.level
    refine ⟨S.sup lev, fun a => ?_⟩
    exact Finset.le_sup (s := S) (f := lev) (b := a.val) a.property
  have hd (a : S) : a.val.level ∣ M := (Modulus.le_iff_dvd _ _).mp (h a)
  let f (a : S) : DirichletChar K M :=
    a.val.character.comp (RayClassGroup.transition (h a))
  have hi (a : S) : Induces (hd a) a.val.character (f a) :=
    (induces_iff_comp_transition (hd a) _ _).mpr rfl
  have hm (a : S) : f a ∈ NFBound.subgroup M L := by
    intro I
    rw [hi a (M.normHom L I)]
    have hI : I.val ∈ (a.val.level.induce L).coprimeSubgroup := by
      intro p hp
      apply I.property p
      apply (finiteExponent_pos_iff_dvd _ _).mpr
      exact dvd_trans ((finiteExponent_pos_iff_dvd _ _).mp hp)
        (Ideal.dvd_iff_le.mpr (Ideal.map_mono (Ideal.dvd_iff_le.mp (h a).1)))
    exact a.val.trivialOnNorms ⟨I.val,hI⟩
  let g (a : S) : NFBound.subgroup M L := ⟨f a,hm a⟩
  have hg : Function.Injective g := by
    intro a b e
    have ef : f a = f b := congrArg Subtype.val e
    apply Subtype.ext
    exact primitive_unique a.val b.val (hd a) (hd b) (hi a) (ef.symm ▸ hi b)
  letI := NFBound.finite_level M L
  simpa only [Nat.card_eq_fintype_card, Fintype.card_coe] using
    (Nat.card_le_card_of_injective g hg).trans (NFBound.bound M L)

end

set_option maxHeartbeats 1500000 in
theorem finite_normTrivialPrimitiveCharacter_and_card_le_finrank
    (K L : Type u) [Field K] [Field L] [NumberField K] [NumberField L]
    [Algebra K L] [FiniteDimensional K L] [IsGalois K L] :
    Finite (NormTrivialPrimitiveCharacter K L) ∧
      Nat.card (NormTrivialPrimitiveCharacter K L) ≤ Module.finrank K L := by
  letI : Fintype (NormTrivialPrimitiveCharacter K L) :=
    fintypeOfFinsetCardLe (Module.finrank K L) finite_set_bound
  refine ⟨inferInstance, ?_⟩
  simpa only [Nat.card_eq_fintype_card, Finset.card_univ] using
    (finite_set_bound (Finset.univ : Finset (NormTrivialPrimitiveCharacter K L)))

end NumberField.ArtinAtModulus
