/-
Copyright (c) 2026 Yankun Wang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yankun Wang
-/
module

public import Mathlib.NumberTheory.NumberField.Cyclotomic.Basic
public import Mathlib.RingTheory.ClassGroup.ExtendedHom
public import Mathlib.Analysis.Complex.Polynomial.Basic
public import Mathlib.Tactic

@[expose] public noncomputable section
namespace NumberFieldText.Ch7

variable {A B : Type*} [CommRing A] [CommRing B] [Algebra A B]

set_option maxHeartbeats 1600000 in
lemma cy_decomp (z : B) (t : A)
    (he : z * z = algebraMap A B t * z - 1)
    (hg : Algebra.adjoin ℤ ({z} : Set B) = ⊤) (w : B) :
    ∃ a b : A, w = algebraMap A B a + algebraMap A B b * z := by
  let S : Subalgebra ℤ B :=
    { carrier := {x | ∃ a b : A,
        x = algebraMap A B a + algebraMap A B b * z}
      zero_mem' := by
        exact ⟨0, 0, by simp⟩
      one_mem' := by
        exact ⟨1, 0, by simp⟩
      add_mem' := by
        rintro _ _ ⟨a, b, rfl⟩ ⟨c, d, rfl⟩
        refine ⟨a + c, b + d, ?_⟩
        simp only [map_add]
        ring
      mul_mem' := by
        rintro _ _ ⟨a, b, rfl⟩ ⟨c, d, rfl⟩
        refine ⟨a * c - b * d, a * d + b * c + b * d * t, ?_⟩
        simp only [map_add, map_sub, map_mul]
        linear_combination (algebraMap A B b * algebraMap A B d) * he
      algebraMap_mem' := by
        intro n
        exact ⟨(n : A), 0, by simp⟩ }
  have hS : Algebra.adjoin ℤ ({z} : Set B) ≤ S := by
    apply Algebra.adjoin_le
    intro x hx
    obtain rfl := Set.mem_singleton_iff.mp hx
    exact ⟨0, 1, by simp⟩
  have hw : w ∈ Algebra.adjoin ℤ ({z} : Set B) := by
    rw [hg]
    simp
  exact hS hw

set_option maxHeartbeats 1600000 in
lemma cy_coeff (z : B)
    (hg : ∀ w : B, ∃ a b : A,
      w = algebraMap A B a + algebraMap A B b * z)
    (I : Ideal A) (w : B)
    (hw : w ∈ Ideal.map (algebraMap A B) I) :
    ∃ a ∈ I, ∃ b ∈ I,
      w = algebraMap A B a + algebraMap A B b * z := by
  let P : B → Prop := fun x =>
    ∃ a ∈ I, ∃ b ∈ I,
      x = algebraMap A B a + algebraMap A B b * z
  have hzero : P 0 := by
    exact ⟨0, I.zero_mem, 0, I.zero_mem, by simp⟩
  have hadd : ∀ x y : B, P x → P y → P (x + y) := by
    rintro _ _ ⟨a, ha, b, hb, rfl⟩ ⟨c, hc, d, hd, rfl⟩
    refine ⟨a + c, I.add_mem ha hc,
      b + d, I.add_mem hb hd, ?_⟩
    simp only [map_add]
    ring
  let J : Ideal B :=
    { carrier := {x | ∀ r : B, P (r * x)}
      zero_mem' := by
        intro r
        rw [mul_zero]
        exact hzero
      add_mem' := by
        intro x y hx hy r
        rw [mul_add]
        exact hadd _ _ (hx r) (hy r)
      smul_mem' := by
        intro r x hx s
        rw [smul_eq_mul, ← mul_assoc]
        exact hx (s * r) }
  have hle : Ideal.map (algebraMap A B) I ≤ J := by
    apply Ideal.map_le_iff_le_comap.mpr
    intro i hi
    change ∀ r : B, P (r * algebraMap A B i)
    intro r
    obtain ⟨a, b, hr⟩ := hg r
    refine ⟨a * i, I.mul_mem_left a hi,
      b * i, I.mul_mem_left b hi, ?_⟩
    rw [hr, map_mul, map_mul]
    ring
  have h : ∀ r : B, P (r * w) := hle hw
  simpa only [one_mul] using h 1

set_option maxHeartbeats 1600000 in
lemma cy_descent (z : B)
    (hg : ∀ w : B, ∃ a b : A,
      w = algebraMap A B a + algebraMap A B b * z)
    (hi : ∀ a b : A,
      algebraMap A B a + algebraMap A B b * z = 0 →
        a = 0 ∧ b = 0)
    (I : Ideal A) (a : A) (ha : a ∈ I)
    (hle : Ideal.map (algebraMap A B) I ≤
      Ideal.span {algebraMap A B a}) :
    I = Ideal.span {a} := by
  apply le_antisymm
  · intro x hx
    have hx' : algebraMap A B x ∈ Ideal.span {algebraMap A B a} :=
      hle (Ideal.mem_map_of_mem (algebraMap A B) hx)
    obtain ⟨y, hy⟩ := Ideal.mem_span_singleton.mp hx'
    obtain ⟨c, d, hc⟩ := hg y
    have heq : algebraMap A B (x - a * c) +
        algebraMap A B (-(a * d)) * z = 0 := by
      simp only [map_sub, map_mul, map_neg]
      rw [hy, hc]
      ring
    have hxc : x = a * c := sub_eq_zero.mp (hi _ _ heq).1
    exact Ideal.mem_span_singleton.mpr ⟨c, hxc⟩
  · exact I.span_singleton_le_iff_mem.mpr ha

end NumberFieldText.Ch7
