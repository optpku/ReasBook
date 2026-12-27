/-
Copyright (c) 2026 Yankun Wang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yankun Wang
-/
module

public import NumberFields_Keune_2023.Ch14.Theorem_14_47_Norm

@[expose] public noncomputable section
universe u
open scoped NumberField nonZeroDivisors IsMulCommutative Pointwise
open IsDedekindDomain
namespace NumberField.NFReciprocity
open Modulus NFChange ArtinAtModulus
set_option backward.isDefEq.respectTransparency false
variable {K L : Type u} [Field K] [Field L] [NumberField K] [NumberField L] [Algebra K L] [FiniteDimensional K L]

variable {F U : Type u} [Field F] [Field U] [NumberField F] [NumberField U]
  [Algebra K F] [Algebra K U] [Algebra L U] [Algebra F U]
  [IsScalarTower K L U] [IsScalarTower K F U] [FiniteDimensional K U]
  [FiniteDimensional K F] [FiniteDimensional F U] [FiniteDimensional L U]
  [IsAbelianGalois F U]

set_option maxHeartbeats 2000000 in
lemma descend (m : Modulus K) (L : Type u) [Field L] [NumberField L]
    [Algebra K L] [FiniteDimensional K L] [Algebra L U] [IsScalarTower K L U]
    [FiniteDimensional L U]
    (n : Modulus F) (hm : m.induce F ≤ n)
    (hφ : n.IsArtinMapFor U (full F U)) (a : n.coprimeSubgroup)
    (b : m.coprimeSubgroup) (hab : relNorm K F a.val = b.val)
    (ha : full F U a.val = 1) :
    b ∈ m.relativeRaySubgroup L := by
  have h : a ∈ n.relativeRaySubgroup U := by
    rw [← ker_artinOnCoprime_eq_relativeRaySubgroup n U _ hφ]
    exact ha
  obtain ⟨j,hj,c,hc,e⟩ := Subgroup.mem_sup.mp h
  obtain ⟨J,_,hJ⟩ := hj
  have hcr : relNorm K F c.val ∈ m.raySubgroup :=
    relNorm_mem_raySubgroup m ((Subgroup.map_mono (oneModSubgroup_antitone_of_le hm) :
      n.raySubgroup ≤ (m.induce F).raySubgroup) hc)
  have h' := congrArg (fun i : n.coprimeSubgroup => relNorm K F i.val) e
  change relNorm K F (j.val * c.val) = relNorm K F a.val at h'
  change relNorm F U J = j.val at hJ
  rw [map_mul,hab,← hJ,← relNorm_tower K F U,relNorm_tower K L U] at h'
  let d : m.coprimeSubgroup := ⟨_,NFRay.ray_coprime m hcr⟩
  have hd : relNorm K L (relNorm L U J) = (b / d).val := by
    rw [Subgroup.coe_div,← h']
    exact (mul_div_cancel_right _ _).symm
  have hn : b / d ∈ m.normSubgroup L := by
    rw [← norm_eq]
    refine ⟨relNorm L U J,?_⟩
    change Units.map (relativeIdealNorm K L) (relNorm L U J) = (b / d).val
    rw [← hd]
    apply Units.ext
    rw [Units.coe_map,relativeIdealNorm_apply,relNorm_apply K L,div_eq_mul_inv]
  exact Subgroup.mem_sup.mpr ⟨b / d,hn,d,hcr,div_mul_cancel _ _⟩

set_option maxHeartbeats 2000000 in
lemma compare_norms (m : Modulus K) (L : Type u) [Field L] [NumberField L]
    [Algebra K L] [FiniteDimensional K L] [Algebra L U] [IsScalarTower K L U]
    [FiniteDimensional L U]
    (n : Modulus F) (hm : m.induce F ≤ n)
    (hφ : n.IsArtinMapFor U (full F U)) (a b : n.coprimeSubgroup)
    (x y : m.coprimeSubgroup) (ha : relNorm K F a.val = x.val)
    (hb : relNorm K F b.val = y.val)
    (he : full F U a.val = full F U b.val) :
    QuotientGroup.mk' (m.relativeRaySubgroup L) x = QuotientGroup.mk' (m.relativeRaySubgroup L) y := by
  rw [← div_eq_one,← map_div]
  apply (QuotientGroup.eq_one_iff _).mpr
  apply descend m L n hm hφ (a / b)
  · rw [Subgroup.coe_div,map_div,ha,hb,Subgroup.coe_div]
  · rw [Subgroup.coe_div,map_div,he,div_self']
end NumberField.NFReciprocity
