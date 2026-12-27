/-
Copyright (c) 2026 Yankun Wang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yankun Wang
-/
module

public import Mathlib.Tactic
public import Mathlib.Data.Nat.Choose.Dvd
public import Mathlib.NumberTheory.NumberField.Discriminant.Different
public import Mathlib.FieldTheory.Galois.Basic

@[expose] public noncomputable section

namespace NumberFieldText.Ch9

open Finset

set_option maxHeartbeats 1700000 in
lemma geom_shift {R : Type*} [Ring R] (t : R) (n : ℕ) :
    ∑ i ∈ Finset.range n, t ^ i =
      ∑ j ∈ Finset.range n, (n.choose (j + 1) : R) * (t - 1) ^ j := by
  induction n with
  | zero => simp
  | succ n ih =>
    have ht : t ^ n =
        ∑ j ∈ Finset.range (n + 1),
          (n.choose j : R) * (t - 1) ^ j := by
      simpa only [sub_add_cancel, one_pow, mul_one, Nat.cast_comm] using
        (Commute.one_right (t - 1)).add_pow n
    rw [Finset.sum_range_succ, ih, ht]
    simp only [Nat.choose_succ_succ', Nat.cast_add, add_mul,
      Finset.sum_add_distrib]
    rw [Finset.sum_range_succ
      (fun j : ℕ => (n.choose (j + 1) : R) * (t - 1) ^ j) n]
    have hz : n.choose (n + 1) = 0 :=
      Nat.choose_eq_zero_of_lt (Nat.lt_succ_self n)
    simp only [hz, Nat.cast_zero, zero_mul, add_zero]
    exact add_comm _ _

set_option maxHeartbeats 1700000 in
lemma trace_congr {S : Type*} [CommRing S] (I : Ideal S) (p : ℕ)
    [Fact p.Prime] (f : AddMonoid.End S) (x : S)
    (h : ∀ j : ℕ, 0 < j → ((f - 1) ^ j) x ∈ I) :
    (∑ i ∈ Finset.range p, (f ^ i) x) - (p : S) * x -
      ((f - 1) ^ (p - 1)) x ∈
        Ideal.span ({(p : S)} : Set S) * I := by
  have hp : p.Prime := Fact.out
  let ev : AddMonoid.End S →+ S :=
    { toFun := fun g => g x
      map_zero' := rfl
      map_add' := fun _ _ => rfl }
  have hexp : (∑ i ∈ Finset.range p, (f ^ i) x) =
      ∑ j ∈ Finset.range p,
        (p.choose (j + 1) : S) * ((f - 1) ^ j) x := by
    have he := congrArg ev (geom_shift f p)
    rw [map_sum, map_sum] at he
    refine he.trans ?_
    refine Finset.sum_congr rfl ?_
    intro j _
    rw [← nsmul_eq_mul, map_nsmul]
    exact nsmul_eq_mul _ _
  rw [hexp]
  have hp2 : 2 ≤ p := hp.two_le
  obtain ⟨m, hm⟩ : ∃ m : ℕ, p = m + 2 := by
    exact ⟨p - 2, by omega⟩
  subst p
  have hmiddle :
      (∑ j ∈ Finset.range m,
        ((m + 2).choose (j + 1 + 1) : S) *
          ((f - 1) ^ (j + 1)) x) ∈
        Ideal.span ({((m + 2 : ℕ) : S)} : Set S) * I := by
    by_cases htwo : m + 2 = 2
    · -- For p = 2 there are no intermediate binomial coefficients.
      have hm0 : m = 0 := by omega
      subst m
      simp
    · refine Submodule.sum_mem _ ?_
      intro j hj
      have hjm : j < m := Finset.mem_range.mp hj
      have hdvd : m + 2 ∣ (m + 2).choose (j + 1 + 1) :=
        hp.dvd_choose_self (by omega) (by omega)
      apply Ideal.mul_mem_mul
      · obtain ⟨a, ha⟩ := hdvd
        rw [ha, Nat.cast_mul, mul_comm]
        exact Ideal.mul_mem_left _ _
          (Ideal.subset_span (Set.mem_singleton _))
      · exact h (j + 1) (by omega)
  have hsub : m + 2 - 1 = m + 1 := by omega
  have hone : (1 : AddMonoid.End S) x = x := rfl
  rw [Finset.sum_range_succ, Finset.sum_range_succ']
  simp only [Nat.zero_add, Nat.choose_self, Nat.choose_one_right, Nat.cast_one,
    one_mul, pow_zero, hone, hsub]
  convert hmiddle using 1
  abel_nf
  simp [add_comm]

end NumberFieldText.Ch9

namespace NumberFieldText.Ch9

open Algebra FractionalIdeal
open scoped NumberField nonZeroDivisors

variable (K : Type*) [Field K] [NumberField K]

set_option maxHeartbeats 1700000 in
private lemma trace_div_mem_range_iff
    (x a : 𝓞 K) (m : ℕ) (hm : 0 < m) :
    Algebra.traceForm ℚ K
        (algebraMap (𝓞 K) K x / (m : K))
        (algebraMap (𝓞 K) K a) ∈ (algebraMap ℤ ℚ).range ↔
      (m : ℤ) ∣ Algebra.intTrace ℤ (𝓞 K) (x * a) := by
  have hmq : (m : ℚ) ≠ 0 := by exact_mod_cast hm.ne'
  have ht :
      algebraMap ℤ ℚ (Algebra.intTrace ℤ (𝓞 K) (x * a)) =
        Algebra.trace ℚ K (algebraMap (𝓞 K) K (x * a)) := by
    apply Algebra.algebraMap_intTrace
  have he :
      (algebraMap (𝓞 K) K x / (m : K)) * algebraMap (𝓞 K) K a =
        (m : ℚ)⁻¹ • algebraMap (𝓞 K) K (x * a) := by
    rw [Algebra.smul_def, map_inv₀, map_natCast, map_mul, div_eq_mul_inv]
    ring
  rw [Algebra.traceForm_apply, he, map_smul, ← ht, smul_eq_mul]
  change (∃ z : ℤ, algebraMap ℤ ℚ z =
    (m : ℚ)⁻¹ * algebraMap ℤ ℚ (Algebra.intTrace ℤ (𝓞 K) (x * a))) ↔ _
  change (∃ z : ℤ, (z : ℚ) = (m : ℚ)⁻¹ * (Algebra.intTrace ℤ (𝓞 K) (x * a) : ℚ)) ↔ _
  constructor
  · rintro ⟨z, hz⟩
    refine ⟨z, ?_⟩
    rw [eq_comm, inv_mul_eq_iff_eq_mul₀ hmq] at hz
    exact_mod_cast hz
  · rintro ⟨z, hz⟩
    refine ⟨z, ?_⟩
    rw [eq_comm, inv_mul_eq_iff_eq_mul₀ hmq]
    exact_mod_cast hz

set_option maxHeartbeats 1700000 in
private lemma trace_dual_one_ne_zero :
    FractionalIdeal.dual ℤ ℚ
      (1 : FractionalIdeal (𝓞 K)⁰ K) ≠ 0 := by
  have ho : (1 : K) ∈ FractionalIdeal.dual ℤ ℚ
      (1 : FractionalIdeal (𝓞 K)⁰ K) := by
    rw [FractionalIdeal.mem_dual] <;> try exact one_ne_zero
    intro a ha
    rw [FractionalIdeal.mem_one_iff] at ha
    obtain ⟨b, rfl⟩ := ha
    rw [Algebra.traceForm_apply, one_mul]
    refine ⟨Algebra.intTrace ℤ (𝓞 K) b, ?_⟩
    apply Algebra.algebraMap_intTrace
  intro h
  rw [h] at ho
  simpa using ho

set_option maxHeartbeats 1700000 in
private lemma le_span_mul_dual_iff
    (I : Ideal (𝓞 K)) (m : ℕ) (hm : 0 < m) :
    ((I : FractionalIdeal (𝓞 K)⁰ K) ≤
      ((Ideal.span ({(m : 𝓞 K)} : Set (𝓞 K)) : Ideal (𝓞 K)) :
        FractionalIdeal (𝓞 K)⁰ K) *
      FractionalIdeal.dual ℤ ℚ (1 : FractionalIdeal (𝓞 K)⁰ K)) ↔
    ∀ x ∈ I, algebraMap (𝓞 K) K x / (m : K) ∈
      FractionalIdeal.dual ℤ ℚ (1 : FractionalIdeal (𝓞 K)⁰ K) := by
  let M : Ideal (𝓞 K) := Ideal.span ({(m : 𝓞 K)} : Set (𝓞 K))
  let D : FractionalIdeal (𝓞 K)⁰ K :=
    FractionalIdeal.dual ℤ ℚ (1 : FractionalIdeal (𝓞 K)⁰ K)
  have hmk : (m : K) ≠ 0 := by exact_mod_cast hm.ne'
  change ((I : FractionalIdeal (𝓞 K)⁰ K) ≤
    (M : FractionalIdeal (𝓞 K)⁰ K) * D) ↔
    ∀ x ∈ I, algebraMap (𝓞 K) K x / (m : K) ∈ D
  constructor
  · intro h x hx
    have hz : algebraMap (𝓞 K) K x ∈
        (M : FractionalIdeal (𝓞 K)⁰ K) * D :=
      h (FractionalIdeal.mem_coeIdeal_of_mem (𝓞 K)⁰ hx)
    change algebraMap (𝓞 K) K x ∈
      (((M : FractionalIdeal (𝓞 K)⁰ K) * D : FractionalIdeal (𝓞 K)⁰ K) : Submodule (𝓞 K) K) at hz
    rw [FractionalIdeal.coe_mul] at hz
    refine Submodule.mul_induction_on hz ?_ ?_
    · intro u hu v hv
      change u ∈ (M : FractionalIdeal (𝓞 K)⁰ K) at hu
      rw [FractionalIdeal.mem_coeIdeal] at hu
      obtain ⟨b, hb, rfl⟩ := hu
      change b ∈ Ideal.span ({(m : 𝓞 K)} : Set (𝓞 K)) at hb
      rw [Ideal.mem_span_singleton] at hb
      obtain ⟨c, rfl⟩ := hb
      have he :
          algebraMap (𝓞 K) K ((m : 𝓞 K) * c) * v / (m : K) = c • v := by
        rw [map_mul, map_natCast, Algebra.smul_def]
        field_simp
      rw [he]
      exact (D : Submodule (𝓞 K) K).smul_mem c hv
    · intro u v hu hv
      rw [add_div]
      exact (D : Submodule (𝓞 K) K).add_mem hu hv
  · intro h z hz
    rw [FractionalIdeal.mem_coeIdeal] at hz
    obtain ⟨x, hx, rfl⟩ := hz
    have hmM : (m : K) ∈ (M : FractionalIdeal (𝓞 K)⁰ K) := by
      have hmM' : (m : 𝓞 K) ∈ M := Ideal.subset_span (Set.mem_singleton _)
      simpa only [map_natCast] using
        (FractionalIdeal.mem_coeIdeal_of_mem (S := (𝓞 K)⁰) (P := K) hmM')
    have he : algebraMap (𝓞 K) K x =
        (m : K) * (algebraMap (𝓞 K) K x / (m : K)) := by
      field_simp
    change algebraMap (𝓞 K) K x ∈
      (((M : FractionalIdeal (𝓞 K)⁰ K) * D : FractionalIdeal (𝓞 K)⁰ K) : Submodule (𝓞 K) K)
    rw [FractionalIdeal.coe_mul, he]
    exact Submodule.mul_mem_mul hmM (h x hx)

set_option maxHeartbeats 1700000 in
lemma trace_iff (I : Ideal (𝓞 K)) (m : ℕ) (hm : 0 < m) :
    (∀ x ∈ I, (m : ℤ) ∣ Algebra.intTrace ℤ (𝓞 K) x) ↔
      I * differentIdeal ℤ (𝓞 K) ≤
        Ideal.span ({(m : 𝓞 K)} : Set (𝓞 K)) := by
  have hD : FractionalIdeal.dual ℤ ℚ
      (1 : FractionalIdeal (𝓞 K)⁰ K) ≠ 0 :=
    trace_dual_one_ne_zero K
  rw [← FractionalIdeal.coeIdeal_le_coeIdeal K,
      FractionalIdeal.coeIdeal_mul,
      coeIdeal_differentIdeal ℤ ℚ K,
      ← FractionalIdeal.le_div_iff_mul_le (inv_ne_zero hD),
      div_inv_eq_mul,
      le_span_mul_dual_iff K I m hm]
  constructor
  · intro h x hx
    rw [FractionalIdeal.mem_dual] <;> try exact one_ne_zero
    intro a ha
    rw [FractionalIdeal.mem_one_iff] at ha
    obtain ⟨b, rfl⟩ := ha
    exact (trace_div_mem_range_iff K x b m hm).mpr
      (h (x * b) (I.mul_mem_right b hx))
  · intro h x hx
    have hd := h x hx
    rw [FractionalIdeal.mem_dual] at hd <;> try exact one_ne_zero
    have ht := hd (algebraMap (𝓞 K) K 1)
      (FractionalIdeal.coe_mem_one (𝓞 K)⁰ (1 : 𝓞 K))
    have hdiv := (trace_div_mem_range_iff K x 1 m hm).mp ht
    simpa only [mul_one] using hdiv

end NumberFieldText.Ch9

namespace NumberFieldText.Ch9

open Module
open scoped NumberField

private lemma isSquare_of_odd_pow_rat (x y : ℚ) (n : ℕ)
    (hn : Odd n) (he : x ^ n = y ^ 2) : IsSquare x := by
  by_cases hx : x = 0
  · exact ⟨0, by simp [hx]⟩
  obtain ⟨m, hm⟩ := hn
  rw [hm, Nat.mul_comm 2 m, pow_succ, pow_mul] at he
  refine ⟨y / x ^ m, ?_⟩
  rw [← pow_two, div_pow, ← he]
  exact (mul_div_cancel_left₀ x (pow_ne_zero 2 (pow_ne_zero m hx))).symm

set_option maxHeartbeats 1700000 in
private lemma discr_basis_eq_sq (K : Type*) [Field K] [NumberField K]
    [IsGalois ℚ K] {ι : Type*} [Fintype ι] [DecidableEq ι]
    (b : Basis ι ℚ K) :
    ∃ D : K, algebraMap ℚ K (Algebra.discr ℚ b) = D ^ 2 := by
  classical
  have hc : Fintype.card ι = Fintype.card (Gal(K/ℚ)) := by
    rw [← Module.finrank_eq_card_basis b, ← Nat.card_eq_fintype_card, IsGalois.card_aut_eq_finrank]
  let e : ι ≃ Gal(K/ℚ) := Fintype.equivOfCardEq hc
  let M : Matrix ι ι K := Matrix.of fun i j => (e j) (b i)
  refine ⟨M.det, ?_⟩
  rw [Algebra.discr_def, RingHom.map_det]
  calc
    _ = (M * M.transpose).det := by
      apply congrArg Matrix.det
      ext i j
      change algebraMap ℚ K (Algebra.traceMatrix ℚ b i j) =
        (M * M.transpose) i j
      rw [Algebra.traceMatrix_apply, Algebra.traceForm_apply,
        trace_eq_sum_automorphisms, Matrix.mul_apply]
      change (∑ σ : Gal(K/ℚ), σ (b i * b j)) =
        ∑ k : ι, (e k) (b i) * (e k) (b j)
      simpa only [map_mul] using
        (Equiv.sum_comp e (fun σ : Gal(K/ℚ) => σ (b i * b j))).symm
    _ = M.det ^ 2 := by
      rw [Matrix.det_mul, Matrix.det_transpose, pow_two]

set_option maxHeartbeats 1700000 in
lemma discr_square_odd (K : Type*) [Field K] [NumberField K]
    [IsGalois ℚ K] (h : Odd (finrank ℚ K)) :
    IsSquare (NumberField.discr K) := by
  classical
  have hD : ∃ D : K,
      algebraMap ℚ K (NumberField.discr K : ℚ) = D ^ 2 := by
    rw [NumberField.coe_discr]
    exact discr_basis_eq_sq K (NumberField.integralBasis K)
  obtain ⟨D, hD⟩ := hD
  have hn : (NumberField.discr K : ℚ) ^ finrank ℚ K =
      (Algebra.norm ℚ D) ^ 2 := by
    have he := congrArg (Algebra.norm ℚ) hD
    rw [Algebra.norm_algebraMap, map_pow] at he
    exact he
  exact Rat.isSquare_intCast_iff.mp
    (isSquare_of_odd_pow_rat (NumberField.discr K : ℚ)
      (Algebra.norm ℚ D) (finrank ℚ K) h hn)

end NumberFieldText.Ch9
