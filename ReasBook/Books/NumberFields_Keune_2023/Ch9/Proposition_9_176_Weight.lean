/-
Copyright (c) 2026 Yankun Wang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yankun Wang
-/
module

public import NumberFields_Keune_2023.Ch9.Proposition_9_176_Norm
public import NumberFields_Keune_2023.Ch9.Proposition_9_176_Levels

@[expose] public noncomputable section
open scoped NumberField IntermediateField
namespace NFCDF
open NumberField IsCyclotomicExtension Finset
set_option backward.isDefEq.respectTransparency false
variable {n p m e : ℕ} [NeZero n] {L : Type*} [Field L] [NumberField L]
    [IsCyclotomicExtension {n} ℚ L] [IsAbelianGalois ℚ L]
    {ζ : L}

set_option maxHeartbeats 1600000 in
lemma fixes_gen (σ : Gal(L/ℚ)) (t : L) :
    σ ∈ (ℚ⟮t⟯ : IntermediateField ℚ L).fixingSubgroup ↔ σ t = t := by
  rw [IntermediateField.mem_fixingSubgroup_iff]
  refine ⟨fun h => h _ (IntermediateField.mem_adjoin_simple_self _ _),fun h x hx => ?_⟩
  induction hx using IntermediateField.adjoin_induction with
  | mem y hy => exact (Set.mem_singleton_iff.mp hy).symm ▸ h
  | algebraMap y => exact σ.commutes _
  | add x y _ _ hx hy => rw [map_add,hx,hy]
  | inv x _ hx => rw [map_inv₀,hx]
  | mul x y _ _ hx hy => rw [map_mul,hx,hy]

lemma fixed_power (hζ : IsPrimitiveRoot ζ n) (σ : Gal(L/ℚ)) (i : ℕ) :
    σ ∈ (ℚ⟮ζ^i⟯ : IntermediateField ℚ L).fixingSubgroup ↔ orderOf (σ ζ / ζ) ∣ i := by
  rw [fixes_gen,orderOf_dvd_iff_pow_eq_one,div_pow,div_eq_one_iff_eq (pow_ne_zero _ (hζ.ne_zero
    (NeZero.ne n))),map_pow]

set_option maxHeartbeats 1600000 in
lemma ord_root (hζ : IsPrimitiveRoot ζ n) (σ : Gal(L/ℚ)) (hs : σ ≠ 1) :
    orderOf (σ ζ / ζ) ∣ n ∧ 1 < orderOf (σ ζ / ζ) := by
  have h : orderOf (σ ζ / ζ) ∣ n := by
    rw [← fixed_power hζ,fixes_gen,hζ.pow_eq_one,map_one]
  have h0 := Nat.pos_of_dvd_of_pos h (NeZero.pos n)
  refine ⟨h,lt_of_le_of_ne h0 fun he => hs ?_⟩
  have hz : σ ζ = ζ := by
    have hx := (fixed_power hζ σ 1).mpr (by rw [← he])
    simpa only [pow_one] using (fixes_gen σ _).mp hx
  apply AlgEquiv.ext
  intro x
  have ht : x ∈ Algebra.adjoin ℚ ({ζ} : Set L) := by
    rw [adjoin_primitive_root_eq_top hζ];trivial
  change σ x = x
  induction ht using Algebra.adjoin_induction with
  | mem y hy => rwa [Set.mem_singleton_iff.mp hy]
  | algebraMap y => exact σ.commutes _
  | add x y _ _ hx hy => rw [map_add,hx,hy]
  | mul x y _ _ hx hy => rw [map_mul,hx,hy]

set_option maxHeartbeats 1600000 in
open scoped Classical in
lemma weight_val (hp : p.Prime) (hc : p.Coprime m) (h : n = p ^ e * m)
    (hζ : IsPrimitiveRoot ζ n) (σ : Gal(L/ℚ)) (hs : σ ≠ 1) :
    (weight hζ.toInteger σ).factorization p =
      ∑ i ∈ range e, if σ ∈ (ℚ⟮ζ^(p^(e-i))⟯ : IntermediateField ℚ L).fixingSubgroup then
        (p^i*m).totient else 0 := by
  haveI : Fact p.Prime := ⟨hp⟩
  let t := σ ζ / ζ
  obtain ⟨hd,hd'⟩ := ord_root hζ σ hs
  haveI : NeZero (orderOf t) := ⟨by exact (show 0 < orderOf t from lt_trans zero_lt_one hd').ne'⟩
  rw [weight_span hζ σ hs (IsPrimitiveRoot.orderOf t)]
  simp_rw [fixed_power hζ]
  by_cases he : ∃ b : ℕ, orderOf t = p^b
  · obtain ⟨b,hb⟩ := he
    have hb' : 0 < b := Nat.pos_of_ne_zero fun e => by rw [e,pow_zero] at hb;exact hd'.ne hb.symm
    have hdv : p^b ∣ p^e := hc.pow_left b |>.dvd_of_dvd_mul_right (by rw [← h,← hb];exact hd)
    have hle := (Nat.pow_dvd_pow_iff_le_right hp.one_lt).mp hdv
    suffices ht : ∀ k : ℕ, b = k+1 → ∀ (h' : IsPrimitiveRoot t (p^(k+1))),
        (Ideal.absNorm (Ideal.span {h'.toInteger-1})).factorization p =
          ∑ i ∈ range e, if p^(k+1) ∣ p^(e-i) then (p^i*m).totient else 0 by
      obtain ⟨k,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hb'.ne'
      have hr : IsPrimitiveRoot t (p^(k+1)) := hb ▸ IsPrimitiveRoot.orderOf t
      have hx := ht k rfl hr
      have hy : (IsPrimitiveRoot.orderOf t).toInteger = hr.toInteger := rfl
      rw [hy,hx]
      simp only [t] at hb
      simp only [hb]
    intro k hk h'
    haveI : Fact p.Prime := ⟨hp⟩
    haveI := h'.intermediateField_adjoin_isCyclotomicExtension ℚ
    rw [pure_norm h',Nat.factorization_pow_self hp,← hk,value_layers hp hc hb' hle]
    apply Nat.eq_of_mul_eq_mul_left (Module.finrank_pos (R := ℚ) (M := ℚ⟮t⟯))
    rw [Module.finrank_mul_finrank,IsCyclotomicExtension.Rat.finrank n L,
      IsCyclotomicExtension.Rat.finrank (p^(k+1)) ℚ⟮t⟯,← hk,totient_ratio hp hc hb' hle,h]
  · rw [no_factor (IsPrimitiveRoot.orderOf t) hd' hp he]
    symm
    exact sum_eq_zero fun i _ => if_neg fun hdv => he (by
      obtain ⟨k,_,hk⟩ := (Nat.dvd_prime_pow hp).mp hdv
      exact ⟨k,hk⟩)
end NFCDF
