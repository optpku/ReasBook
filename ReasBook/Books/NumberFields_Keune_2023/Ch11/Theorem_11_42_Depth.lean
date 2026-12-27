/-
Copyright (c) 2026 Yankun Wang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yankun Wang
-/
module

public import NumberFields_Keune_2023.Ch11.Theorem_11_42_Adic

@[expose] public noncomputable section
namespace NFUnits
open IsLocalRing Module Multiplicative
open scoped Pointwise WithZero
set_option backward.isDefEq.respectTransparency false
variable {p : ℕ} [hp : Fact p.Prime] {A : Type*} [CommRing A] [IsDomain A] [CharZero A]
  [IsDiscreteValuationRing A] [CharP (ResidueField A) p]
  {M : Type*} [AddCommGroup M] [Module ℤ_[p] M] (u : Multiplicative M →* A)

lemma first_order (x : A) (n : ℕ) :
    ∃ b : A, x^n - 1 = (x-1)*((n:A) + (x-1)*b) := by
  have h : x-1 ∣ ∑ i ∈ Finset.range n, (x^i-1) :=
    Finset.dvd_sum fun i _ => sub_one_dvd_pow_sub_one _ _
  simp only [Finset.sum_sub_distrib,Finset.sum_const,Finset.card_range,nsmul_eq_mul,mul_one] at h
  obtain ⟨b,hb⟩ := h
  refine ⟨b,?_⟩
  rw [← geom_sum_mul,← hb]
  ring

lemma depth_gain (x : A) (h : x - 1 ∈ maximalIdeal A) (n : ℕ) :
    x^(p^n) - 1 ∈ maximalIdeal A ^ (n+1) := by
  induction n with
  | zero => simpa using h
  | succ n ih =>
    rw [pow_succ p,pow_mul]
    obtain ⟨b,hb⟩ := first_order (x^(p^n)) p
    rw [hb,pow_succ (maximalIdeal A)]
    exact Ideal.mul_mem_mul ih ((maximalIdeal A).add_mem (p_mem A)
      ((maximalIdeal A).mul_mem_right _ ((Ideal.pow_le_self (by omega : n+1 ≠ 0)) ih)))

set_option maxHeartbeats 1500000 in
lemma no_kernel (x : A) (hx : (p : A) ^ 2 ∣ x - 1) (he : x ^ p = 1) : x = 1 := by
  obtain ⟨b,hb⟩ := first_order x p
  rw [he,sub_self] at hb
  obtain h|h := mul_eq_zero.mp hb.symm
  · exact sub_eq_zero.mp h
  have hdiv : (p:A)^2 ∣ (p:A) := by
    conv_rhs => rw [eq_neg_of_add_eq_zero_left h]
    exact dvd_neg.mpr (dvd_mul_of_dvd_left hx _)
  rw [sq] at hdiv
  obtain ⟨c,hc⟩ := hdiv
  have hu : IsUnit (p:A) := IsUnit.of_mul_eq_one c
    (mul_left_cancel₀ (Nat.cast_ne_zero.mpr hp.out.ne_zero : (p:A) ≠ 0) (by
      rw [← mul_assoc,mul_one];exact hc.symm))
  exact ((mem_maximalIdeal _).mp (p_mem A) hu).elim

lemma pow_smul (x : M) (n : ℕ) :
    u (ofAdd ((n:ℤ_[p]) • x)) = (u (ofAdd x)) ^ n := by
  rw [Nat.cast_smul_eq_nsmul,ofAdd_nsmul,map_pow]

set_option maxHeartbeats 1500000 in
lemma depth_bound (h : ∀ x : M, u (ofAdd x)-1 ∈ maximalIdeal A) :
    ∃ k : ℕ, ∀ x : M, (p:A)^2 ∣ u (ofAdd ((p:ℤ_[p])^k • x))-1 := by
  obtain ⟨π,hπ⟩ := IsDiscreteValuationRing.exists_irreducible A
  obtain ⟨k,hk⟩ := IsDiscreteValuationRing.ideal_eq_span_pow_irreducible
    (Ideal.span_singleton_eq_bot.not.mpr (pow_ne_zero 2 (Nat.cast_ne_zero.mpr hp.out.ne_zero : (p:A) ≠ 0))) hπ
  refine ⟨k,fun x => ?_⟩
  rw [← Nat.cast_pow (α := ℤ_[p]),pow_smul,← Ideal.mem_span_singleton,hk,← Ideal.span_singleton_pow,
    ← (IsDiscreteValuationRing.irreducible_iff_uniformizer _).mp hπ]
  exact Ideal.pow_le_pow_right (Nat.le_succ k) (depth_gain (p := p) _ (h x) k)

end NFUnits
