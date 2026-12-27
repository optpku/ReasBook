/-
Copyright (c) 2026 Yankun Wang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yankun Wang
-/
module

public import NumberFields_Keune_2023.Ch15.Theorem_15_39_NTorsionCharacters
public import NumberFields_Keune_2023.Ch15.Remark_15_11_Kernel
public import NumberFields_Keune_2023.Ch15.Proposition_15_38
public import NumberFields_Keune_2023.Ch13.Definition_13_54
public import NumberFields_Keune_2023.Ch14.Definition_14_61
public import NumberFields_Keune_2023.Ch15.Notation_15_8

@[expose] public noncomputable section
universe u
open scoped NumberField nonZeroDivisors IsMulCommutative
open IsDedekindDomain
namespace NumberField.NFExist
open Modulus
set_option backward.isDefEq.respectTransparency false
variable {K L : Type u} [Field K] [Field L] [NumberField K] [NumberField L]
    {S : Set (HeightOneSpectrum (𝓞 K))} {n : ℕ}

open NFSKummer NFChange NFTransport

lemma complex_dual (G : Type*) [CommGroup G] [Finite G] : Nonempty ((G →* ℂˣ) ≃* G) := by
  letI : NeZero (Monoid.exponent G : ℂ) :=
    ⟨Nat.cast_ne_zero.mpr Monoid.exponent_ne_zero_of_finite⟩
  exact CommGroup.monoidHom_mulEquiv_of_hasEnoughRootsOfUnity G ℂ

def toGlobal (m : Modulus K) : DirichletChar K m →* globalRayCharacters K :=
  (rayCharacterPullback m).codRestrict (globalRayCharacters K) (fun χ => ⟨m,χ,rfl⟩)

lemma toGlobal_inj (m : Modulus K) : Function.Injective (toGlobal m) :=
  fun _ _ h => rayCharacterPullback_injective m (congrArg Subtype.val h)

set_option maxHeartbeats 2000000 in
lemma toGlobal_mem (m : Modulus K) (n : ℕ) (χ : DirichletChar K m) :
    toGlobal m χ ∈ m.conductorSubgroup ⊓ Subgroup.nthTorsion n ↔ χ ∈ m.nthTorsionCharacters n := by
  constructor
  · intro h
    apply (mem_nthTorsionCharacters_iff).mpr
    apply toGlobal_inj m
    rw [map_pow,map_one]
    exact h.2
  · intro h
    refine ⟨⟨χ,rfl⟩,?_⟩
    change toGlobal m χ ^ n = 1
    rw [← map_pow,(mem_nthTorsionCharacters_iff).mp h,map_one]

set_option maxHeartbeats 2000000 in
lemma level_equiv (m : Modulus K) (n : ℕ) :
    Nonempty ((m.nthTorsionCharacters n) ≃*
      ↥(m.conductorSubgroup ⊓ Subgroup.nthTorsion n)) := by
  let f := ((toGlobal m).comp (m.nthTorsionCharacters n).subtype).codRestrict
    (m.conductorSubgroup ⊓ Subgroup.nthTorsion n)
    (fun χ => (toGlobal_mem m n χ.val).mpr χ.property)
  refine ⟨MulEquiv.ofBijective f ⟨fun a b h => Subtype.ext
    (toGlobal_inj m (congrArg Subtype.val h)),?_⟩⟩
  intro χ
  obtain ⟨ψ,hψ⟩ := χ.property.1
  have he : toGlobal m ψ = χ.val := Subtype.ext hψ
  exact ⟨⟨ψ,(toGlobal_mem m n ψ).mp (he.symm ▸ χ.property)⟩,Subtype.ext he⟩

set_option maxHeartbeats 2000000 in
lemma torsion_bound (m : Modulus K) (n : ℕ) :
    Finite ↥(m.conductorSubgroup ⊓ Subgroup.nthTorsion n) ∧
      Nat.card ↥(m.conductorSubgroup ⊓ Subgroup.nthTorsion n) ≤
        Nat.card (PowQ n m.RayClassGroup) := by
  letI : Finite m.RayClassGroup := NFRay.finite_ray m
  let f (χ : m.nthTorsionCharacters n) : PowQ n m.RayClassGroup →* ℂˣ :=
    QuotientGroup.lift _ χ.val (by
      rintro _ ⟨a,rfl⟩
      change χ.val (a ^ n) = 1
      rw [map_pow]
      exact DFunLike.congr_fun ((mem_nthTorsionCharacters_iff).mp χ.property) a)
  have hi : Function.Injective f := by
    intro χ ψ h
    exact Subtype.ext (MonoidHom.ext (fun a =>
      DFunLike.congr_fun h (QuotientGroup.mk' _ a)))
  obtain ⟨e⟩ := level_equiv m n
  obtain ⟨g⟩ := complex_dual (PowQ n m.RayClassGroup)
  let F := g ∘ f ∘ e.symm
  have hF : Function.Injective F := g.injective.comp (hi.comp e.symm.injective)
  exact ⟨Finite.of_injective F hF,Nat.card_le_card_of_injective F hF⟩

set_option maxHeartbeats 2000000 in
lemma realize [Algebra K L] [FiniteDimensional K L] [IsAbelianGalois K L]
    (m : Modulus K) (ha : m.IsArtinMapFor L (full K L))
    (hpow : ∀ σ : Gal(L/K), σ^n = 1)
    (hc : Nat.card (PowQ n m.RayClassGroup) ≤ Nat.card Gal(L/K)) :
    IsClassFieldFor K (m.conductorSubgroup ⊓ Subgroup.nthTorsion n) L := by
  obtain ⟨hfin,hb⟩ := torsion_bound m n
  refine ⟨hfin,inferInstance,inferInstance,Subgroup.eq_of_le_of_card_ge ?_ ?_⟩
  · intro χ hχ
    obtain ⟨ψ,hψ⟩ := (dual m ha).surjective ⟨χ,hχ⟩
    have he : (dual m ha ψ).val = χ := congrArg Subtype.val hψ
    rw [← he]
    refine ⟨⟨(m.dualArtin L (full K L) ha.1 ψ).val,rfl⟩,?_⟩
    have hp : ψ ^ n = 1 := by
      apply MonoidHom.ext
      intro σ
      change ψ σ ^ n = 1
      rw [← map_pow,hpow,map_one]
    change (dual m ha ψ).val ^ n = 1
    rw [← Subgroup.coe_pow,← map_pow,hp,map_one,Subgroup.coe_one]
  · obtain ⟨g⟩ := complex_dual Gal(L/K)
    rw [← Nat.card_congr (dual m ha).toEquiv,Nat.card_congr g.toEquiv]
    exact hb.trans hc

end NumberField.NFExist
