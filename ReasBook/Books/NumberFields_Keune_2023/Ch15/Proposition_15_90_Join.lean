/-
Copyright (c) 2026 Yankun Wang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yankun Wang
-/
module

public import NumberFields_Keune_2023.Ch15.Proposition_15_90_GeneralKernel

@[expose] public noncomputable section
universe u
open scoped NumberField nonZeroDivisors IsMulCommutative Pointwise
open IsDedekindDomain Filter Topology Module
namespace NumberField.NFCommutator
set_option backward.isDefEq.respectTransparency false
variable {K L : Type u} [Field K] [NumberField K] [Field L] [NumberField L] [Algebra K L]

open Modulus NFChange NFDescent NFExist NFReciprocity NFTransport _root_.IntermediateField ArtinAtModulus
variable [FiniteDimensional K L]
set_option maxHeartbeats 1800000 in
lemma join_galois (K L M : Type u) [Field K] [Field L] [Field M]
    [NumberField K] [NumberField L] [NumberField M] [Algebra K L] [Algebra K M]
    [IsGalois K L] [IsAbelianGalois K M] :
    ∃ (N : Type u) (_ : Field N) (_ : NumberField N) (_ : Algebra K N) (_ : IsGalois K N)
      (A B : IntermediateField K N), Nonempty (L ≃ₐ[K] A) ∧ Nonempty (M ≃ₐ[K] B) ∧ A ⊔ B = ⊤ := by
  let f : L →ₐ[K] AlgebraicClosure K := IsAlgClosed.lift
  let g : M →ₐ[K] AlgebraicClosure K := IsAlgClosed.lift
  let S := f.fieldRange
  let T := g.fieldRange
  let eS : L ≃ₐ[K] S := f.equivFieldRange
  let eT : M ≃ₐ[K] T := g.equivFieldRange
  letI : IsGalois K S := IsGalois.of_algEquiv eS
  letI : IsAbelianGalois K T := IsAbelianGalois.of_algHom eT.symm.toAlgHom
  letI : FiniteDimensional K S := FiniteDimensional.of_injective eS.symm.toLinearMap eS.symm.injective
  letI : FiniteDimensional K T := FiniteDimensional.of_injective eT.symm.toLinearMap eT.symm.injective
  let N := S ⊔ T
  letI : Normal K N := IntermediateField.normal_sup (F := K) (K := AlgebraicClosure K) S T
  letI : FiniteDimensional K N := by
    change FiniteDimensional K ↥(S ⊔ T)
    infer_instance
  letI : NumberField N := NumberField.of_module_finite K N
  letI : IsGalois K N := by constructor
  have hS : S ≤ N := le_sup_left
  have hT : T ≤ N := le_sup_right
  let A : IntermediateField K N := IntermediateField.restrict hS
  let B : IntermediateField K N := IntermediateField.restrict hT
  let a := eS.trans (IntermediateField.restrict_algEquiv hS)
  let b := eT.trans (IntermediateField.restrict_algEquiv hT)
  have hs : A ⊔ B = ⊤ := by
    apply IntermediateField.lift_injective N
    exact (IntermediateField.lift_sup K N A B).trans
      ((congrArg₂ (fun R W : IntermediateField K (AlgebraicClosure K) => R ⊔ W)
        (IntermediateField.lift_restrict hS) (IntermediateField.lift_restrict hT)).trans
        (IntermediateField.lift_top K N).symm)
  exact ⟨↥N,inferInstance,inferInstance,inferInstance,inferInstance,A,B,⟨a⟩,⟨b⟩,hs⟩

variable {V : Type u} [Field V] [NumberField V] [Algebra K V] [IsAbelianGalois K V]

set_option maxHeartbeats 1800000 in
/-- An abelian extension whose characters all vanish on norms from L embeds into L,
even if Gal(L/K) is noncommutative. -/
lemma embeds [IsGalois K L] (h : DirichletCharKernel K V ≤ DirichletCharKernel K L) :
    Nonempty (V →ₐ[K] L) := by
  obtain ⟨N,fN,nN,aN,gN,A,B,⟨a⟩,⟨b⟩,hs⟩ := join_galois K L V
  let f := A.val.comp a.toAlgHom
  let g := B.val.comp b.toAlgHom
  letI : Algebra L N := f.toRingHom.toAlgebra
  letI : Algebra V N := g.toRingHom.toAlgebra
  letI : IsScalarTower K L N := IsScalarTower.of_algebraMap_eq' f.comp_algebraMap.symm
  letI : IsScalarTower K V N := IsScalarTower.of_algebraMap_eq' g.comp_algebraMap.symm
  letI : IsGalois L N := IsGalois.tower_top_of_isGalois K L N
  let res : Gal(N/L) →* Gal(V/K) :=
    (AlgEquiv.restrictNormalHom V).comp (AlgEquiv.restrictScalarsHom K)
  have hinj : Function.Injective res := by
    apply res.ker_eq_bot_iff.mp
    apply bot_unique
    intro σ hσ
    have hA : σ.restrictScalars K ∈ A.fixingSubgroup := by
      apply (mem_fixingSubgroup_iff _ _).mpr
      intro x hx
      obtain ⟨y,hy⟩ := a.surjective ⟨x,hx⟩
      have he : f y = x := congrArg A.val hy
      rw [← he]
      exact σ.commutes y
    have hB : σ.restrictScalars K ∈ B.fixingSubgroup := by
      apply (mem_fixingSubgroup_iff _ _).mpr
      intro x hx
      obtain ⟨y,hy⟩ := b.surjective ⟨x,hx⟩
      have he : g y = x := congrArg B.val hy
      rw [← he]
      exact ((σ.restrictScalars K).restrictNormal_commutes V y).symm.trans
        (congrArg (fun τ : Gal(V/K) => algebraMap V N (τ y)) (MonoidHom.mem_ker.mp hσ))
    have hh : σ.restrictScalars K ∈ A.fixingSubgroup ⊓ B.fixingSubgroup := ⟨hA,hB⟩
    rw [← fixingSubgroup_sup,hs,fixingSubgroup_top,Subgroup.mem_bot] at hh
    exact Subgroup.mem_bot.mpr (AlgEquiv.restrictScalars_injective K hh)
  letI : IsAbelianGalois L N :=
    { is_comm.comm := fun σ τ => hinj (by rw [map_mul,map_mul,mul_comm]) }
  let g' : V →ₐ[K] f.fieldRange := g.codRestrict f.fieldRange.toSubalgebra (by
    intro v
    change g v ∈ Set.range (algebraMap L N)
    apply (IsGalois.mem_range_algebraMap_iff_fixed (F := L) (g v)).mpr
    intro σ
    have he : res σ = 1 := restrict_eq_one h σ
    rw [show σ = 1 from hinj (he.trans (map_one res).symm)]
    rfl)
  exact ⟨f.equivFieldRange.symm.toAlgHom.comp g'⟩

end NumberField.NFCommutator
