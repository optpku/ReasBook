/-
Copyright (c) 2026 Yankun Wang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yankun Wang
-/
module

public import NumberFields_Keune_2023.Ch4.Theorem_4_37
public import Mathlib.RingTheory.ClassGroup.Basic
public import Mathlib.Tactic

@[expose] public noncomputable section
namespace NumberField.Quadratic

open scoped NumberField nonZeroDivisors

variable {K : Type*} [Field K] [NumberField K]

def nfSpan (u z : K) := Submodule.span ℤ ({u,u*z} : Set K)

def nfRep (I : (Ideal (𝓞 K))⁰) (u z : K) : Prop :=
  ∀ y : K, y ∈ ((I.1 : Ideal (𝓞 K)) : FractionalIdeal (𝓞 K)⁰ K) ↔
    y ∈ nfSpan u z

set_option maxHeartbeats 1800000 in
lemma nf_scale_mem {I : (Ideal (𝓞 K))⁰} {u z : K}
    (h : nfRep I u z) (x y : K) :
    y ∈ FractionalIdeal.spanSingleton (𝓞 K)⁰ x *
      ((I.1 : Ideal (𝓞 K)) : FractionalIdeal (𝓞 K)⁰ K) ↔
    y ∈ nfSpan (x * u) z := by
  rw [FractionalIdeal.mem_singleton_mul]
  constructor
  · rintro ⟨a, ha, rfl⟩
    have ha' := (h a).mp ha
    unfold nfSpan at ha' ⊢
    obtain ⟨b, hb, rfl⟩ := (scale_frac_span_mem z u a).mp ha'
    exact (scale_frac_span_mem z (x * u) (x * (u * b))).mpr
      ⟨b, hb, mul_assoc x u b⟩
  · intro hy
    unfold nfSpan at hy
    obtain ⟨b, hb, rfl⟩ := (scale_frac_span_mem z (x * u) y).mp hy
    refine ⟨u * b, (h (u * b)).mpr ?_, by ring⟩
    unfold nfSpan
    exact (scale_frac_span_mem z u (u * b)).mpr ⟨b, hb, rfl⟩

set_option maxHeartbeats 1800000 in
lemma nf_frac {I : (Ideal (𝓞 K))⁰} {u z : K}
    (hu : u ≠ 0) (h : nfRep I u z) :
    ∃ J : FractionalIdeal (𝓞 K)⁰ K,
      (J : Submodule (𝓞 K) K).restrictScalars ℤ =
        Submodule.span ℤ ({(1 : K), z} : Set K) := by
  refine ⟨FractionalIdeal.spanSingleton (𝓞 K)⁰ u⁻¹ *
    ((I.1 : Ideal (𝓞 K)) : FractionalIdeal (𝓞 K)⁰ K), ?_⟩
  ext y
  change y ∈ FractionalIdeal.spanSingleton (𝓞 K)⁰ u⁻¹ *
      ((I.1 : Ideal (𝓞 K)) : FractionalIdeal (𝓞 K)⁰ K) ↔
    y ∈ Submodule.span ℤ ({(1 : K), z} : Set K)
  rw [nf_scale_mem h, inv_mul_cancel₀ hu]
  simp only [nfSpan, one_mul]

lemma nf_class {I J : (Ideal (𝓞 K))⁰} {u v z : K}
    (hu : u ≠ 0) (hv : v ≠ 0)
    (h : nfRep I u z) (h' : nfRep J v z) :
    ClassGroup.mk0 I = ClassGroup.mk0 J := by
  rw [ClassGroup.mk0_eq_mk0_iff_exists_fraction_ring K]
  refine ⟨v / u, div_ne_zero hv hu, ?_⟩
  ext y
  rw [nf_scale_mem h, div_mul_cancel₀ v hu, h' y]

set_option maxHeartbeats 1800000 in
lemma nf_homothetic {I J : (Ideal (𝓞 K))⁰} {u v z w : K}
    (hu : u ≠ 0) (hv : v ≠ 0)
    (h : nfRep I u z) (h' : nfRep J v w)
    (he : ClassGroup.mk0 I = ClassGroup.mk0 J) :
    ∃ t : K, t ≠ 0 ∧ nfSpan t z = nfSpan v w := by
  rw [ClassGroup.mk0_eq_mk0_iff_exists_fraction_ring K] at he
  obtain ⟨x, hx, hmul⟩ := he
  refine ⟨x * u, mul_ne_zero hx hu, ?_⟩
  ext y
  rw [← nf_scale_mem h x y, hmul, h' y]

end NumberField.Quadratic
