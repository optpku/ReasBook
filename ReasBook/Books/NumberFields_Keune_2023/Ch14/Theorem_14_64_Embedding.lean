/-
Copyright (c) 2026 Yankun Wang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yankun Wang
-/
module

public import NumberFields_Keune_2023.Ch14.Theorem_14_64_Action

@[expose] public noncomputable section
universe u
open scoped NumberField nonZeroDivisors IsMulCommutative Pointwise
open IsDedekindDomain
namespace NumberField.NFWeber
open Modulus NFChange ArtinAtModulus NFReciprocity
set_option backward.isDefEq.respectTransparency false

open IntermediateField

set_option maxHeartbeats 2000000 in
open scoped Classical in
lemma small (K : Type) [Field K] [NumberField K] [IsAbelianGalois ℚ K] :
    ∃ (m : ℕ) (_ : NeZero m), Nonempty (K →ₐ[ℚ] CyclotomicField m ℚ) := by
  obtain ⟨m,hm⟩ := NFCharacter.level ℚ K
  let n := m.finitePart.absNorm
  letI : NeZero n := ⟨(Ideal.absNorm_pos_iff_mem_nonZeroDivisors.mpr
    (mem_nonZeroDivisors_iff_ne_zero.mpr m.finitePart_ne_bot)).ne'⟩
  obtain ⟨z,hz⟩ := HasEnoughRootsOfUnity.exists_primitiveRoot (AlgebraicClosure K) n
  let V := K⟮z⟯
  letI := adjoin.finiteDimensional (Algebra.IsIntegral.isIntegral (R := K) z)
  letI : NumberField V := NumberField.of_module_finite K V
  let x : V := ⟨z,mem_adjoin_simple_self K z⟩
  have hx : IsPrimitiveRoot x n := IsPrimitiveRoot.coe_submonoidClass_iff.mp hz
  let A := ℚ⟮x⟯
  letI := hx.intermediateField_adjoin_isCyclotomicExtension ℚ
  letI := IsCyclotomicExtension.isAbelianGalois {n} ℚ A
  have ht : A ⊔ (IsScalarTower.toAlgHom ℚ K V).fieldRange = ⊤ := by
    let f := V.val.restrictScalars ℚ
    apply IntermediateField.map_injective f
    have ha : A.map f = ℚ⟮z⟯ := by unfold A; rw [adjoin_map,Set.image_singleton]; rfl
    rw [IntermediateField.map_sup,ha,AlgHom.map_fieldRange]
    have h : f.comp (IsScalarTower.toAlgHom ℚ K V) = IsScalarTower.toAlgHom ℚ K (AlgebraicClosure K) := by
      ext a
      exact (IsScalarTower.algebraMap_apply K V (AlgebraicClosure K) a).symm
    rw [h,joined,← AlgHom.fieldRange_eq_map]
    ext a
    change a ∈ V ↔ ∃ b : V, (b : AlgebraicClosure K) = a
    exact ⟨fun h => ⟨⟨a,h⟩,rfl⟩,by rintro ⟨b,rfl⟩;exact b.property⟩
  letI := composite A ht
  have htop : A = ⊤ := by
    have hbot : A.fixingSubgroup = ⊥ := by
      apply eq_bot_iff.mpr
      intro σ hσ
      apply Subgroup.mem_bot.mpr
      apply detect A ht
      · rw [← MonoidHom.mem_ker,IntermediateField.restrictNormalHom_ker]
        exact hσ
      obtain ⟨a,ha,he,hg⟩ := realize m hm hx σ
      have hp : x ^ a = x ^ 1 := he.symm.trans
        (((mem_fixingSubgroup_iff _ _).mp hσ x (mem_adjoin_simple_self ℚ x)).trans (pow_one _).symm)
      have hf : IsOfFinOrder x := isOfFinOrder_iff_pow_eq_one.mpr ⟨n,NeZero.pos n,hx.pow_eq_one⟩
      have ho := hf.pow_eq_pow_iff_modEq.mp hp
      rw [← hx.eq_orderOf] at ho
      exact hg.trans (hm.1.2 ⟨_,positive_ray m a ha ho,rfl⟩)
    rw [← IsGalois.fixedField_fixingSubgroup A,hbot,fixedField_bot]
  let e := IsCyclotomicExtension.algEquiv {n} ℚ A (CyclotomicField n ℚ)
  let g : K →ₐ[ℚ] A := (IsScalarTower.toAlgHom ℚ K V).codRestrict A.toSubalgebra
    (fun a => show _ ∈ A from by rw [htop]; trivial)
  exact ⟨n,inferInstance,⟨e.toAlgHom.comp g⟩⟩

set_option maxHeartbeats 2000000 in
open scoped Classical in
lemma embedding (K : Type u) [Field K] [NumberField K] [IsAbelianGalois ℚ K] :
    ∃ (m : ℕ) (_ : NeZero m), Nonempty (K →ₐ[ℚ] CyclotomicField m ℚ) := by
  let f : K →ₐ[ℚ] AlgebraicClosure ℚ := IsAlgClosed.lift
  let E := f.fieldRange
  letI : FiniteDimensional ℚ E := f.toLinearMap.finiteDimensional_range
  letI : NumberField E := NumberField.of_module_finite ℚ E
  letI : IsAbelianGalois ℚ E := IsAbelianGalois.of_algHom f.equivFieldRange.symm.toAlgHom
  obtain ⟨n,hn,⟨g⟩⟩ := small E
  exact ⟨n,hn,⟨g.comp f.equivFieldRange.toAlgHom⟩⟩
end NumberField.NFWeber
