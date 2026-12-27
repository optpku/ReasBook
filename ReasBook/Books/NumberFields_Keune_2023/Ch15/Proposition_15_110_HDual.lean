/-
Copyright (c) 2026 Yankun Wang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yankun Wang
-/
module

public import NumberFields_Keune_2023.Ch15.Proposition_15_110_HKernel

@[expose] public noncomputable section
universe u
open scoped NumberField nonZeroDivisors IsMulCommutative Pointwise
open IsDedekindDomain Filter Topology Module
namespace NumberField.NFHilbert
set_option backward.isDefEq.respectTransparency false
variable {K L : Type u} [Field K] [NumberField K] [Field L] [NumberField L] [Algebra K L]

open Modulus NFChange NFExist NFReciprocity NFTransport NFDescent _root_.IntermediateField ArtinAtModulus
variable [FiniteDimensional K L] [IsAbelianGalois K L]

set_option maxHeartbeats 1800000 in
/-- All characters at the trivial modulus, with their evaluation on ideals. -/
lemma dual_one (h : NumberField.IsHilbertClassField K L) :
    ∃ d : (Gal(L/K) →* ℂˣ) ≃* DirichletChar K (Modulus.one K),
      ∀ (ξ : Gal(L/K) →* ℂˣ) (I : (Modulus.one K).coprimeSubgroup),
        d ξ (RayClassGroup.mk _ I) = ξ (full K L I.val) := by
  let m := Modulus.one K
  have hm := hilbert_artin h
  let f := (m.artinCharacters L (full K L)).subtype.comp (m.dualArtin L _ hm.1)
  have he (ξ : Gal(L/K) →* ℂˣ) :
      toGlobal m (f ξ) = (NFTransport.dual m hm ξ).val := rfl
  have hi : Function.Injective f := by
    intro ξ ψ hξ
    apply (NFTransport.dual m hm).injective
    exact Subtype.ext ((he ξ).symm.trans ((congrArg (toGlobal m) hξ).trans (he ψ)))
  have hs : Function.Surjective f := by
    intro ψ
    have hh : toGlobal m ψ ∈ DirichletCharKernel K L := by
      rw [kernel_one h]
      exact ⟨ψ,rfl⟩
    obtain ⟨ξ,hξ⟩ := (NFTransport.dual m hm).surjective ⟨_,hh⟩
    exact ⟨ξ,toGlobal_inj m ((he ξ).trans (congrArg Subtype.val hξ))⟩
  exact ⟨MulEquiv.ofBijective f ⟨hi,hs⟩,fun _ _ => rfl⟩

lemma mk_one (I : (FractionalIdeal (𝓞 K)⁰ K)ˣ) :
    ClassGroup.mk K I = 1 ↔ I ∈ (toPrincipalIdeal (𝓞 K) K).range := by
  rw [← (ClassGroup.equiv K).injective.eq_iff]
  simp only [ClassGroup.equiv_mk,FractionalIdeal.canonicalEquiv_self,
    RingEquiv.coe_mulEquiv_refl,map_one,QuotientGroup.mk'_apply,QuotientGroup.eq_one_iff]
  exact Iff.rfl

set_option maxHeartbeats 1800000 in
open scoped Classical in
lemma full_one (h : NumberField.IsHilbertClassField K L) (I : (FractionalIdeal (𝓞 K)⁰ K)ˣ) :
    full K L I = 1 ↔ ClassGroup.mk K I = 1 := by
  constructor
  · intro hI
    by_contra hne
    obtain ⟨ξ,hξ⟩ := CommGroup.exists_apply_ne_one_of_hasEnoughRootsOfUnity
      (ClassGroup (𝓞 K)) ℂ hne
    let m := Modulus.one K
    let ψ : DirichletChar K m := QuotientGroup.lift _
      ((ξ.comp (ClassGroup.mk K)).comp m.coprimeSubgroup.subtype) (by
        intro J hJ
        obtain ⟨a,_,ha⟩ := hJ
        change ξ (ClassGroup.mk K J.val) = 1
        rw [(mk_one J.val).mpr ⟨a,ha⟩,map_one])
    obtain ⟨d,hd⟩ := dual_one h
    obtain ⟨η,hη⟩ := d.surjective ψ
    apply hξ
    change ψ (RayClassGroup.mk m ⟨I,cop I⟩) = 1
    rw [← hη,hd]
    exact (congrArg η hI).trans (map_one η)
  · intro hI
    obtain ⟨a,rfl⟩ := (mk_one I).mp hI
    exact (hilbert_artin h).1.2 ⟨a,unit a,rfl⟩

end NumberField.NFHilbert
