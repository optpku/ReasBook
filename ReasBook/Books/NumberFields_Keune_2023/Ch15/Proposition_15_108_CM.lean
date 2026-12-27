/-
Copyright (c) 2026 Yankun Wang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yankun Wang
-/
module

public import NumberFields_Keune_2023.Ch15.Proposition_15_108_NormClass
public import Mathlib.NumberTheory.NumberField.CMField

@[expose] public noncomputable section
universe u
open scoped NumberField nonZeroDivisors IsMulCommutative Pointwise
open IsDedekindDomain Filter Topology Module
namespace NumberField.NFCMClass
set_option backward.isDefEq.respectTransparency false
variable {K L : Type u} [Field K] [NumberField K] [Field L] [NumberField L] [Algebra K L]

open Modulus NFChange NFExist NFReciprocity _root_.IntermediateField ArtinAtModulus MulAction
variable [FiniteDimensional K L]

set_option maxHeartbeats 1800000 in
lemma surj_of_place [IsAbelianGalois K L] (w : InfinitePlace L)
    (hg : ∀ σ : Gal(L/K), σ • w = w) : Function.Surjective (norm K L) := by
  obtain ⟨n,_,hn⟩ := ram_level K L
  let v := w.comap (algebraMap K L)
  letI : w.1.LiesOver v.1 := ⟨rfl⟩
  let m := n.removeInfinitePlace v
  let H := m.oneModSubgroup.map ((full K L).comp (toPrincipalIdeal (𝓞 K) K))
  have hs : stabilizer Gal(L/K) w ≤ H :=
    (NFImage.infinite_test n v w (full K L) hn H).mpr (fun a ha => ⟨a,ha,rfl⟩)
  intro c
  obtain ⟨I,hI⟩ := rep n c
  obtain ⟨a,ha,he⟩ := hs (show (full K L I.val)⁻¹ ∈ stabilizer Gal(L/K) w from
    mem_stabilizer_iff.mpr (hg _))
  change full K L (toPrincipalIdeal (𝓞 K) K a) = _ at he
  let J : n.coprimeSubgroup := ⟨I.val * toPrincipalIdeal (𝓞 K) K a,
    n.coprimeSubgroup.mul_mem I.property (oneModSubgroup_le_primeToSubgroup m ha)⟩
  have hj : full K L J.val = 1 := by
    change full K L (I.val * toPrincipalIdeal (𝓞 K) K a) = 1
    rw [map_mul,he,mul_inv_cancel]
  obtain ⟨x,hx⟩ := lift_trivial n hn J hj
  refine ⟨x,hx.trans ?_⟩
  change cls K (I.val * toPrincipalIdeal (𝓞 K) K a) = c
  rw [map_mul,principal,mul_one,hI]

set_option maxHeartbeats 1800000 in
/-- A CM extension is quadratic, and every infinite place over the real
subfield has full decomposition group. Hence the ordinary class norm is onto. -/
lemma cm [IsCMField L] :
    ∃ φ : ClassGroup (𝓞 L) →* ClassGroup (𝓞 (maximalRealSubfield L)),
      Function.Surjective φ := by
  let F := maximalRealSubfield L
  letI : IsAbelianGalois F L := IsAbelianGalois.of_isCyclic F L
  let w : InfinitePlace L := Classical.arbitrary _
  have hs : Function.Surjective (norm F L) := by
    apply surj_of_place w
    intro σ
    apply (IsCMField.equivInfinitePlace L).injective
    ext x
    change w (σ⁻¹ (algebraMap F L x)) = w (algebraMap F L x)
    rw [(σ⁻¹).commutes]
  let e : ClassGroup (𝓞 L) ≃* C L := ClassGroup.equiv L
  let f : ClassGroup (𝓞 F) ≃* C F := ClassGroup.equiv F
  exact ⟨f.symm.toMonoidHom.comp ((norm F L).comp e.toMonoidHom),
    f.symm.surjective.comp (hs.comp e.surjective)⟩

end NumberField.NFCMClass
