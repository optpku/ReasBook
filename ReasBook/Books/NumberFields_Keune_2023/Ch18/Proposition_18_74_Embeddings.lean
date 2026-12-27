/-
Copyright (c) 2026 Yankun Wang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yankun Wang
-/
module

public import NumberFields_Keune_2023.Ch18.Lemma_18_64_NormRelation
public import Mathlib.NumberTheory.NumberField.InfinitePlace.Basic
public import Mathlib.FieldTheory.Galois.Basic

@[expose] public noncomputable section
open scoped NumberField
open Module IntermediateField
namespace NumberField.ClassRelation
open InfinitePlace
universe u
set_option backward.isDefEq.respectTransparency false

open ComplexEmbedding
variable {K L : Type u} [Field K] [Field L] [Algebra K L] [NumberField K] [NumberField L]
    [FiniteDimensional K L] [IsGalois K L]
local notation "𝔊" => Gal(L/K)
local notation "F[" U "]" => (fixedField U)

set_option maxHeartbeats 740000 in
open scoped Classical in
lemma fiber_card (L : Type u) [Field L] [NumberField L] [Algebra K L]
    [FiniteDimensional K L] [IsGalois K L] (φ : K →+* ℂ) :
    Fintype.card {ψ : L →+* ℂ // ψ.comp (algebraMap K L) = φ} = finrank K L := by
  let ψ := ComplexEmbedding.lift L φ
  let f : Gal(L/K) → {ψ : L →+* ℂ // ψ.comp (algebraMap K L) = φ} :=
    fun σ => ⟨ψ.comp σ, RingHom.ext fun x => by
      change ψ (σ (algebraMap K L x)) = φ x
      rw [σ.commutes,ComplexEmbedding.lift_algebraMap_apply]⟩
  have h : Function.Bijective f := by
    constructor
    · intro σ τ he
      exact AlgEquiv.ext fun x => ψ.injective (RingHom.congr_fun (congrArg Subtype.val he) x)
    · intro y
      obtain ⟨σ,hσ⟩ := ComplexEmbedding.exists_comp_symm_eq_of_comp_eq ψ y.1
        ((lift_comp_algebraMap L φ).trans y.2.symm)
      exact ⟨σ.symm,Subtype.ext hσ⟩
  rw [← Fintype.card_congr (Equiv.ofBijective f h),← Nat.card_eq_fintype_card,
    IsGalois.card_aut_eq_finrank]

set_option maxHeartbeats 740000 in
open scoped Classical in
lemma real_fibers (U : Subgroup 𝔊) :
    (Nat.card U : ℤ) * nrRealPlaces F[U] =
    ∑ ψ : L →+* ℂ, if ComplexEmbedding.IsReal (ψ.comp (algebraMap F[U] L)) then (1:ℤ) else 0 := by
  let f (ψ : L →+* ℂ) := ψ.comp (algebraMap F[U] L)
  have he (φ : F[U] →+* ℂ) :
      (∑ ψ : {ψ // f ψ = φ}, if ComplexEmbedding.IsReal (f ψ.1) then (1:ℤ) else 0) =
      (Nat.card U : ℤ) * (if ComplexEmbedding.IsReal φ then 1 else 0) := by
    simp_rw [show ∀ ψ : {ψ // f ψ = φ}, f ψ.1 = φ from fun ψ => ψ.2]
    rw [Finset.sum_const,Finset.card_univ,nsmul_eq_mul,fiber_card L φ,finrank_fixedField_eq_card]
  rw [← Fintype.sum_fiberwise f,Finset.sum_congr rfl (fun φ _ => he φ),← Finset.mul_sum,
    Finset.sum_boole,← Finset.card_subtype,Finset.subtype_univ,Finset.card_univ,card_real_embeddings]

set_option maxHeartbeats 740000 in
lemma restricted_real (U : Subgroup 𝔊) (ψ : L →+* ℂ) :
    ComplexEmbedding.IsReal (ψ.comp (algebraMap F[U] L)) ↔
      ∃ g : 𝔊, g ∈ U ∧ ComplexEmbedding.IsConj ψ g := by
  constructor
  · intro h
    obtain ⟨σ,hσ⟩ := ComplexEmbedding.exists_comp_symm_eq_of_comp_eq ψ
      (ComplexEmbedding.conjugate ψ) (k:=F[U]) (ComplexEmbedding.isReal_iff.mp h).symm
    refine ⟨σ.symm.restrictScalars K,?_,hσ.symm⟩
    exact (fixingSubgroup_fixedField U).le ((fixedField U).fixingSubgroupEquiv.symm σ.symm).2
  · rintro ⟨g,hg,h⟩
    apply ComplexEmbedding.isReal_iff.mpr
    ext1 x
    change ComplexEmbedding.conjugate ψ x.val = ψ x.val
    rw [h,RingHom.comp_apply]
    exact congrArg ψ (show g x.val = x.val from x.2 (⟨g,hg⟩ : U))

set_option maxHeartbeats 740000 in
open scoped Classical in
lemma coeff_zero {G : Type*} [Group G] [Fintype G] (n : Subgroup G →₀ ℤ)
    (hn : IsNormRelation n) (g : G) :
    (∑ U ∈ n.support, if g ∈ U then n U else 0) = 0 := by
  unfold IsNormRelation at hn
  have h := congrArg (fun x : MonoidAlgebra ℤ G => x.coeff g) hn
  simp only [MonoidAlgebra.coeff_sum,Finsupp.finsetSum_apply,
    MonoidAlgebra.coeff_smul,Finsupp.smul_apply,normElement_coeff,
    MonoidAlgebra.coeff_zero,Finsupp.zero_apply] at h
  simpa only [zsmul_eq_mul,mul_ite,mul_one,mul_zero,Int.cast_id] using h

set_option maxHeartbeats 740000 in
open scoped Classical in
lemma real_zero (n : Subgroup 𝔊 →₀ ℤ) (hn : IsNormRelation n) :
    ∑ U ∈ n.support, n U * (Nat.card U : ℤ) * (nrRealPlaces F[U] : ℤ) = 0 := by
  simp_rw [mul_assoc,real_fibers,Finset.mul_sum,restricted_real]
  rw [Finset.sum_comm]
  refine Finset.sum_eq_zero fun ψ _ => ?_
  by_cases h : ∃ g : 𝔊, ComplexEmbedding.IsConj ψ g
  · obtain ⟨g,hg⟩ := h
    have he (U : Subgroup 𝔊) :
        (∃ τ : 𝔊, τ ∈ U ∧ ComplexEmbedding.IsConj ψ τ) ↔ g ∈ U :=
      ⟨fun ⟨τ,hτ,hc⟩ => (hc.ext hg) ▸ hτ,fun ht => ⟨g,ht,hg⟩⟩
    simp_rw [he,mul_ite,mul_one,mul_zero]
    exact coeff_zero n hn g
  push Not at h
  simp [h]

set_option maxHeartbeats 740000 in
open scoped Classical in
lemma degree_zero (n : Subgroup 𝔊 →₀ ℤ) (hn : IsNormRelation n) :
    ∑ U ∈ n.support, n U * (Nat.card U : ℤ) *
      ((nrRealPlaces F[U] : ℤ) + 2 * nrComplexPlaces F[U]) = 0 := by
  have he (U : Subgroup 𝔊) : (Nat.card U : ℤ) *
      ((nrRealPlaces F[U] : ℤ) + 2 * nrComplexPlaces F[U]) = finrank ℚ L := by
    norm_cast
    rw [card_add_two_mul_card_eq_rank,← finrank_fixedField_eq_card U,mul_comm,finrank_mul_finrank]
  have hh : ∑ U ∈ n.support, n U = 0 := by simpa using coeff_zero n hn 1
  simp_rw [mul_assoc,he,← Finset.sum_mul,hh,zero_mul]

set_option maxHeartbeats 740000 in
lemma complex_zero (n : Subgroup 𝔊 →₀ ℤ) (hn : IsNormRelation n) :
    ∑ U ∈ n.support, n U * (Nat.card U : ℤ) * (nrComplexPlaces F[U] : ℤ) = 0 := by
  have h := degree_zero n hn
  simp only [mul_add,Finset.sum_add_distrib,real_zero n hn,zero_add,
    mul_left_comm (n _ * _) 2,← Finset.mul_sum] at h
  exact (mul_eq_zero.mp h).resolve_left (by decide)

end NumberField.ClassRelation
