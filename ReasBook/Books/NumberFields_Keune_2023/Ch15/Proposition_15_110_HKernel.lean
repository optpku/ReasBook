/-
Copyright (c) 2026 Yankun Wang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yankun Wang
-/
module

public import NumberFields_Keune_2023.Ch15.Proposition_15_110_HLevel

@[expose] public noncomputable section
universe u
open scoped NumberField nonZeroDivisors IsMulCommutative Pointwise
open IsDedekindDomain Filter Topology Module
namespace NumberField.NFHilbert
set_option backward.isDefEq.respectTransparency false
variable {K L : Type u} [Field K] [NumberField K] [Field L] [NumberField L] [Algebra K L]

open Modulus NFChange NFExist NFReciprocity NFTransport NFDescent _root_.IntermediateField ArtinAtModulus
variable [FiniteDimensional K L] [IsAbelianGalois K L]

lemma finite_chars (m : Modulus K) : Finite (m.conductorSubgroup) := by
  letI : Finite m.RayClassGroup := NFRay.finite_ray m
  obtain ⟨e⟩ := complex_dual m.RayClassGroup
  letI : Finite (DirichletChar K m) := Finite.of_injective e e.injective
  let f : DirichletChar K m → m.conductorSubgroup := fun χ => ⟨toGlobal m χ,χ,rfl⟩
  apply Finite.of_surjective f
  rintro ⟨z,χ,hχ⟩
  exact ⟨χ,Subtype.ext (Subtype.ext hχ)⟩

set_option maxHeartbeats 1800000 in
lemma kernel_one (h : NumberField.IsHilbertClassField K L) :
    DirichletCharKernel K L = (Modulus.one K).conductorSubgroup := by
  let m := Modulus.one K
  have hm := hilbert_artin h
  apply le_antisymm
  · intro χ hχ
    obtain ⟨ξ,he⟩ := (NFTransport.dual m hm).surjective ⟨χ,hχ⟩
    exact ⟨(m.dualArtin L (full K L) hm.1 ξ).val,
      congrArg (fun y : DirichletCharKernel K L => y.val.val) he⟩
  · obtain ⟨V,nV,_,fd,hg,hV⟩ := exists_global _ (finite_chars m)
    obtain ⟨hp,hw⟩ := unramified hV.le
    obtain ⟨f,_⟩ := h.2.2.2 V hg hp hw
    exact hV.ge.trans (NFCommutator.kernel_mono f)

lemma level_one_map (e : K ≃+* K) : (Modulus.one K).mapEquiv e = Modulus.one K := by
  apply modulus_ext
  · exact Ideal.map_top _
  · ext v
    simp [Modulus.mapEquiv,Modulus.one]

lemma stable (e : K ≃+* K) {χ : globalRayCharacters K}
    (h : χ ∈ (Modulus.one K).conductorSubgroup) :
    globalEquiv e χ ∈ (Modulus.one K).conductorSubgroup := by
  obtain ⟨ψ,hψ⟩ := h
  have hh := global_transport_spec e _ ψ χ hψ.symm
  have ht : globalEquiv e χ ∈ ((Modulus.one K).mapEquiv e).conductorSubgroup :=
    ⟨ψ.mapEquiv e,hh.symm⟩
  rwa [level_one_map] at ht

set_option maxHeartbeats 1800000 in
lemma galois {F : Type u} [Field F] [NumberField F] [Algebra F K] [Algebra F L]
    [IsScalarTower F K L] [IsGalois F K] (h : NumberField.IsHilbertClassField K L) :
    IsGalois F L := by
  apply (isGalois_iff_dirichletCharKernel_invariant (K := K)).mpr
  intro τ t ht
  rw [NFDescent.unique _ t ht,kernel_one h]
  apply le_antisymm
  · rintro _ ⟨χ,hχ,rfl⟩
    exact stable _ hχ
  · intro χ hχ
    exact ⟨globalEquiv τ.toRingEquiv χ,stable _ hχ,push_inverse τ.toRingEquiv χ⟩

end NumberField.NFHilbert
