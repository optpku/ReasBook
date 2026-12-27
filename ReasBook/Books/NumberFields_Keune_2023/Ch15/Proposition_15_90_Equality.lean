/-
Copyright (c) 2026 Yankun Wang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yankun Wang
-/
module

public import NumberFields_Keune_2023.Ch15.Proposition_15_90_Join

@[expose] public noncomputable section
universe u
open scoped NumberField nonZeroDivisors IsMulCommutative Pointwise
open IsDedekindDomain Filter Topology Module
namespace NumberField.NFCommutator
set_option backward.isDefEq.respectTransparency false
variable {K L : Type u} [Field K] [NumberField K] [Field L] [NumberField L] [Algebra K L]

open Modulus NFChange NFDescent NFExist NFReciprocity NFTransport _root_.IntermediateField ArtinAtModulus
variable [FiniteDimensional K L]

variable [IsGalois K L]

set_option maxHeartbeats 1800000 in
/-- Each character lies in the finite part at its own ray level.  This avoids
assuming global finiteness of the norm kernel in the nonabelian case. -/
lemma equality : DirichletCharKernel K L =
    DirichletCharKernel K (fixedField (commutator Gal(L/K))) := by
  apply le_antisymm _ (kernel_mono (fixedField (commutator Gal(L/K))).val)
  intro χ h
  obtain ⟨m,ψ,hψ⟩ := χ.property
  letI : Finite m.RayClassGroup := NFRay.finite_ray m
  obtain ⟨e⟩ := complex_dual m.RayClassGroup
  letI : Finite (DirichletChar K m) := Finite.of_injective e e.injective
  let R := (⊤ : Subgroup (DirichletChar K m)).map (toGlobal m)
  letI : Finite R := NFDescent.finite_map _ _ inferInstance
  let X := DirichletCharKernel K L ⊓ R
  have hX : X ≤ R := inf_le_right
  have hfin : Finite X := Finite.of_injective (Subgroup.inclusion hX)
    (Subgroup.inclusion_injective hX)
  have hx : χ ∈ X := ⟨h,ψ,Subgroup.mem_top _,Subtype.ext hψ⟩
  obtain ⟨V,nV,_,fd,gal,hV⟩ := exists_global X hfin
  obtain ⟨f⟩ := embeds (L := L) (V := V) (K := K) (by rw [hV]; exact inf_le_left)
  obtain ⟨g⟩ := max_abelian f
  exact kernel_mono g (hV.symm ▸ hx)

lemma kernel_finite : Finite (DirichletCharKernel K L) := by
  rw [equality]
  let E := fixedField (commutator Gal(L/K))
  letI : IsAbelianGalois K E := abelian
  obtain ⟨m,_,hm⟩ := ram_level K E
  obtain ⟨e⟩ := complex_dual Gal(E/K)
  let f := (NFTransport.dual m hm).symm.trans e
  exact Finite.of_injective f f.injective

set_option maxHeartbeats 1800000 in
lemma unique (V : IntermediateField K L) [IsAbelianGalois K V]
    (h : DirichletCharKernel K V = DirichletCharKernel K L) :
    V = fixedField (commutator Gal(L/K)) := by
  let E := fixedField (commutator Gal(L/K))
  letI : IsAbelianGalois K E := abelian
  have hle : V ≤ E := by
    apply (IntermediateField.le_iff_le _ _).mpr
    rw [← V.restrictNormalHom_ker]
    exact Abelianization.commutator_subset_ker _
  obtain ⟨e⟩ := NFDescent.class_unique (h.trans equality)
  exact IntermediateField.eq_of_le_of_finrank_eq hle e.toLinearEquiv.finrank_eq

end NumberField.NFCommutator
