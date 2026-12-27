/-
Copyright (c) 2026 Yankun Wang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yankun Wang
-/
module

public import NumberFields_Keune_2023.Ch13.Theorem_13_111
public import NumberFields_Keune_2023.Ch13.Theorem_13_101_Level
public import NumberFields_Keune_2023.Ch13.Proposition_13_114
public import Mathlib.GroupTheory.FiniteAbelian.Duality
public import Mathlib.RingTheory.RootsOfUnity.AlgebraicallyClosed
public import Mathlib.Analysis.Complex.Polynomial.Basic
public import NumberFields_Keune_2023.Ch13.Proposition_13_115_Artin
public import NumberFields_Keune_2023.Ch13.Proposition_13_115_RayClass

/-! # Theorem 13.51 · Keune, *Number Fields* -/

@[expose] public section

open scoped NumberField nonZeroDivisors
open IsDedekindDomain

namespace NumberField.Modulus

universe u

variable {K : Type u} [Field K] [NumberField K]

open scoped IsMulCommutative
open ArtinAtModulus
set_option backward.isDefEq.respectTransparency false
section
variable {L : Type u} [Field L] [NumberField L] [Algebra K L] [FiniteDimensional K L]

set_option maxHeartbeats 1800000 in
theorem relative_card_bound (m : Modulus K) (L : Type u) [Field L] [NumberField L]
    [Algebra K L] [FiniteDimensional K L] :
    Finite (m.RelativeRayClassGroup L) ∧
    Nat.card (m.RelativeRayClassGroup L) ≤ Module.finrank K L := by
  let R := m.relativeRaySubgroup L
  let f : m.RayClassGroup →* m.RelativeRayClassGroup L :=
    QuotientGroup.lift _ (QuotientGroup.mk' R) (by
      intro a ha
      exact (QuotientGroup.eq_one_iff (N := R) a).mpr (show a ∈ R from (show m.raySubgroup.subgroupOf m.coprimeSubgroup ≤ R from le_sup_right) ha))
  have hf : Function.Surjective f := by
    intro y
    obtain ⟨a,rfl⟩ := QuotientGroup.mk'_surjective R y
    exact ⟨RayClassGroup.mk m a,rfl⟩
  letI : Finite m.RayClassGroup := NFRay.finite_ray m
  letI : Finite (m.RelativeRayClassGroup L) := Finite.of_surjective f hf
  refine ⟨inferInstance,?_⟩
  let g (χ : m.RelativeRayClassGroup L →* ℂˣ) : NFBound.subgroup m L :=
    ⟨χ.comp f,by
      intro a
      change χ (QuotientGroup.mk' R (m.normHom L a)) = 1
      have hn : m.normHom L a ∈ m.normSubgroup L := ⟨a.val,a.property,rfl⟩
      have he : QuotientGroup.mk' R (m.normHom L a) = 1 :=
        (QuotientGroup.eq_one_iff (N := R) (m.normHom L a)).mpr (show m.normHom L a ∈ R from (show m.normSubgroup L ≤ R from le_sup_left) hn)
      rw [he,map_one]⟩
  have hi : Function.Injective g := by
    intro χ ψ e
    apply MonoidHom.ext
    intro y
    obtain ⟨a,rfl⟩ := hf y
    exact DFunLike.congr_fun (show χ.comp f = ψ.comp f from congrArg Subtype.val e) a
  letI := NFBound.finite_level m L
  letI : NeZero (Monoid.exponent (m.RelativeRayClassGroup L) : ℂ) :=
    ⟨Nat.cast_ne_zero.mpr (Monoid.exponent_ne_zero_of_finite)⟩
  rw [← CommGroup.card_monoidHom_of_hasEnoughRootsOfUnity (m.RelativeRayClassGroup L) ℂ]
  exact (Nat.card_le_card_of_injective g hi).trans (NFBound.bound m L)

variable [IsAbelianGalois K L]
set_option maxHeartbeats 1800000 in
theorem surj_coprime_of_artin (m : Modulus K)
    (φ : (FractionalIdeal (𝓞 K)⁰ K)ˣ →* Gal(L/K)) (hφ : m.IsArtinMapFor L φ) :
    Function.Surjective (φ.comp m.coprimeSubgroup.subtype) := by
  let Φ : GeneralizedArtinMap K L :=
    ⟨Abelianization.of.comp (φ.comp (unramifiedIdealGroup K L).subtype),hφ.2.2⟩
  intro σ
  obtain ⟨a,ha⟩ := restrictedArtinMap_surjective Φ m hφ.1.1 σ
  refine ⟨a,?_⟩
  change (Abelianization.equivOfComm (H := Gal(L/K))).symm
    (Abelianization.equivOfComm (H := Gal(L/K)) (φ a.val)) = σ at ha
  rw [MulEquiv.symm_apply_apply] at ha
  exact ha

end

set_option maxHeartbeats 1800000 in
/-- The kernel on ideals prime to the modulus is the product of the
relative norm subgroup and the ray. -/
theorem ker_artinOnCoprime_eq_relativeRaySubgroup (m : Modulus K)
    (L : Type u) [Field L] [NumberField L] [Algebra K L]
    [FiniteDimensional K L] [IsAbelianGalois K L]
    (φ : (FractionalIdeal (𝓞 K)⁰ K)ˣ →* (L ≃ₐ[K] L))
    (hφ : m.IsArtinMapFor L φ) :
    (φ.comp m.coprimeSubgroup.subtype).ker = m.relativeRaySubgroup L := by
  let R := m.relativeRaySubgroup L
  let f := φ.comp m.coprimeSubgroup.subtype
  have hR : R ≤ f.ker := sup_le (normSubgroup_le_comap_ker K L m φ hφ.1.1 hφ.2.2)
    (fun _ ha => hφ.1.2 ha)
  let g := QuotientGroup.lift R f hR
  have hs : Function.Surjective g := by
    intro σ
    obtain ⟨a,ha⟩ := surj_coprime_of_artin m φ hφ σ
    exact ⟨QuotientGroup.mk' R a,ha⟩
  obtain ⟨hfin,hb⟩ := relative_card_bound m L
  letI : Finite (m.coprimeSubgroup ⧸ R) := hfin
  have hi := ((Nat.bijective_iff_surjective_and_card g).mpr
    ⟨hs, le_antisymm (by rw [IsGalois.card_aut_eq_finrank]; exact hb)
      (Nat.card_le_card_of_surjective g hs)⟩).1
  refine le_antisymm (fun a ha => ?_) hR
  apply (QuotientGroup.eq_one_iff (N := R) a).mp
  apply hi
  rw [map_one]
  exact ha

end NumberField.Modulus
