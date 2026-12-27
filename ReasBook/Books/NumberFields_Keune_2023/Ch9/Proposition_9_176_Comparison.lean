/-
Copyright (c) 2026 Yankun Wang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yankun Wang
-/
module

public import NumberFields_Keune_2023.Ch9.Proposition_9_176_Weight
public import NumberFields_Keune_2023.Ch9.Proposition_9_176_Counting

@[expose] public noncomputable section
namespace NFCDF
open NumberField Finset Module
open scoped NumberField IntermediateField
set_option backward.isDefEq.respectTransparency false
variable (n : ℕ) [NeZero n] (L : Type*) [Field L] [NumberField L]
    [IsCyclotomicExtension {n} ℚ L] [IsAbelianGalois ℚ L]

set_option maxHeartbeats 1900000 in
open scoped Classical in
lemma layer (K : IntermediateField ℚ L) {ζ : L} (hζ : IsPrimitiveRoot ζ n)
    {a b : ℕ} (he : n = a * b) :
    (∑ σ ∈ univ.filter (fun σ : Gal(L/ℚ) => σ ∉ K.fixingSubgroup),
      if σ ∈ (ℚ⟮ζ^a⟯ : IntermediateField ℚ L).fixingSubgroup then b.totient else 0) =
      (∑ χ : chars n L K, if χ.val.conductor ∣ b then 0 else 1) * finrank K L := by
  let F := (ℚ⟮ζ^a⟯ : IntermediateField ℚ L)
  haveI : NeZero b := ⟨fun h => NeZero.ne n (by rw [he,h,mul_zero])⟩
  have hi : IsPrimitiveRoot (ζ^a) b := hζ.pow (NeZero.pos n) he
  haveI : IsCyclotomicExtension {b} ℚ F := hi.intermediateField_adjoin_isCyclotomicExtension ℚ
  have hd : b ∣ n := ⟨a,he.trans (mul_comm _ _)⟩
  have hc := count n L K F
  rw [IsCyclotomicExtension.Rat.finrank b F] at hc
  have hx (χ : chars n L K) : (if χ.val.conductor ∣ b then 0 else 1 : ℕ) =
      if χ.val ∉ chars n L F then 1 else 0 := by
    have h := IsCyclotomicExtension.Rat.mem_intermediateFieldEquivSubgroupChar_iff_conductor_dvd
      n L ℂ F hd χ.val
    change χ.val ∈ chars n L F ↔ _ at h
    split_ifs <;> tauto
  simp_rw [hx]
  rw [← sum_filter,← sum_filter,sum_const,sum_const,smul_eq_mul,smul_eq_mul,mul_one]
  exact hc

set_option maxHeartbeats 1900000 in
open scoped Classical in
lemma match_prime (K : IntermediateField ℚ L) {ζ : L} (hζ : IsPrimitiveRoot ζ n)
    {p m e : ℕ} (hp : p.Prime) (hc : p.Coprime m) (h : n = p ^ e * m) :
    ((discr K).natAbs ^ finrank K L).factorization p =
      ((∏ χ : chars n L K, χ.val.conductor) ^ finrank K L).factorization p := by
  let S := univ.filter (fun σ : Gal(L/ℚ) => σ ∉ K.fixingSubgroup)
  have hne : ∀ σ ∈ S, weight hζ.toInteger σ ≠ 0 := by
    apply prod_ne_zero_iff.mp
    rw [show (∏ σ ∈ S, weight hζ.toInteger σ) = _ from (complement hζ K).symm]
    exact pow_ne_zero _ (Int.natAbs_ne_zero.mpr (discr_ne_zero _))
  have hm : m ≠ 0 := fun hm => NeZero.ne n (by rw [h,hm,mul_zero])
  rw [complement hζ K,Nat.factorization_prod_apply hne,Nat.factorization_pow,
    Finsupp.smul_apply,smul_eq_mul,Nat.factorization_prod_apply
      (fun χ _ => DirichletCharacter.conductor_ne_zero _),mul_comm]
  have ex (χ : chars n L K) := exponent_layers hp hc hm
    (show χ.val.conductor ∣ p^e*m by rw [← h];exact DirichletCharacter.conductor_dvd_level _)
  simp_rw [ex]
  conv_rhs => rw [sum_comm,sum_mul]
  have hh : ∑ σ ∈ S, (weight hζ.toInteger σ).factorization p =
      ∑ σ ∈ S, ∑ i ∈ range e, if σ ∈ (ℚ⟮ζ^(p^(e-i))⟯ : IntermediateField ℚ L).fixingSubgroup
        then (p^i*m).totient else 0 := by
    refine sum_congr rfl fun σ hσ => weight_val hp hc h hζ σ ?_
    exact fun e => (mem_filter.mp hσ).2 (e.symm ▸ K.fixingSubgroup.one_mem)
  rw [hh,sum_comm]
  refine sum_congr rfl fun i hi => layer n L K hζ ?_
  exact (level_mul h (mem_range.mp hi).le).symm.trans (mul_comm _ _)

set_option maxHeartbeats 1900000 in
open scoped Classical in
lemma formula (K : IntermediateField ℚ L) :
    (discr K).natAbs = ∏ χ : chars n L K, χ.val.conductor := by
  have hζ := IsCyclotomicExtension.zeta_spec n ℚ L
  apply Nat.pow_left_injective (Module.finrank_pos (R := K) (M := L)).ne'
  apply Nat.eq_of_factorization_eq
    (pow_ne_zero _ (Int.natAbs_ne_zero.mpr (discr_ne_zero _)))
    (pow_ne_zero _ (prod_ne_zero_iff.mpr (fun χ _ => DirichletCharacter.conductor_ne_zero _)))
  intro p
  by_cases hp : p.Prime
  · exact match_prime n L K hζ hp (Nat.coprime_ordCompl hp (NeZero.ne n))
      (Nat.ordProj_mul_ordCompl_eq_self n p).symm
  · rw [Nat.factorization_eq_zero_of_not_prime _ hp,Nat.factorization_eq_zero_of_not_prime _ hp]
end NFCDF
