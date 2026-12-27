/-
Copyright (c) 2026 Yankun Wang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yankun Wang
-/
module

public import NumberFields_Keune_2023.Ch4.Theorem_4_100_Roots
public import NumberFields_Keune_2023.Ch4.Proposition_4_114_ClassMap
public import Mathlib.Tactic

@[expose] public noncomputable section
namespace RealQuadratic

def cfRel (D : ℤ) (x y : ℝ) : Prop :=
  ∃ a b c : ℤ, a ≠ 0 ∧
    (a : ℝ) * (x + y) = -(b : ℝ) ∧
    (a : ℝ) * x * y = (c : ℝ) ∧
    b ^ 2 - 4 * a * c = D

set_option maxHeartbeats 1600000 in
lemma cf_step_rel {x : ℝ} {D : ℤ} (h : IsQuadratic x)
    (hr : cfRel D x (conj x)) :
    IsQuadratic (Real.gaussMap x) ∧
    conj (Real.gaussMap x) = (conj x - (⌊x⌋ : ℝ))⁻¹ ∧
    cfRel D (Real.gaussMap x) (conj (Real.gaussMap x)) := by
  obtain ⟨a, b, c, ha, hb, hc, hd⟩ := hr
  let q : ℤ := ⌊x⌋
  let A : ℤ := a * q ^ 2 + b * q + c
  let B : ℤ := 2 * a * q + b
  let C : ℤ := a
  have hx : x - (q : ℝ) ≠ 0 :=
    sub_ne_zero.mpr ((cf_irr h).ne_int q)
  have hy : conj x - (q : ℝ) ≠ 0 :=
    sub_ne_zero.mpr ((cf_other h).1.ne_int q)
  have ha' : (a : ℝ) ≠ 0 := by
    exact_mod_cast ha
  have hA : (A : ℝ) =
      (a : ℝ) * (x - (q : ℝ)) * (conj x - (q : ℝ)) := by
    dsimp [A]
    push_cast
    linear_combination (q : ℝ) * hb - hc
  have hA0 : A ≠ 0 := by
    have hA' : (A : ℝ) ≠ 0 := by
      rw [hA]
      exact mul_ne_zero (mul_ne_zero ha' hx) hy
    exact_mod_cast hA'
  have hB : (A : ℝ) *
      ((x - (q : ℝ))⁻¹ + (conj x - (q : ℝ))⁻¹) = -(B : ℝ) := by
    calc
      _ = (a : ℝ) * (conj x - (q : ℝ)) +
          (a : ℝ) * (x - (q : ℝ)) := by
        rw [hA, mul_add]
        congr 1
        · field_simp
        · field_simp
      _ = -(B : ℝ) := by
        dsimp [B]
        push_cast
        linear_combination hb
  have hC : (A : ℝ) * (x - (q : ℝ))⁻¹ *
      (conj x - (q : ℝ))⁻¹ = (C : ℝ) := by
    rw [hA]
    change (a : ℝ) * (x - (q : ℝ)) * (conj x - (q : ℝ)) *
      (x - (q : ℝ))⁻¹ * (conj x - (q : ℝ))⁻¹ = (a : ℝ)
    field_simp
  have hD : B ^ 2 - 4 * A * C = D := by
    dsimp [A, B, C]
    rw [← hd]
    ring
  have hi : Irrational (Real.gaussMap x) :=
    (cf_irr h).gaussMap
  have hp : IsQuadratic (Real.gaussMap x) ∧
      conj (Real.gaussMap x) = (conj x - (q : ℝ))⁻¹ :=
    cf_of_pair (x := Real.gaussMap x)
      (y := (conj x - (q : ℝ))⁻¹)
      (a := A) (b := B) (c := C) hi hA0 hB hC
  refine ⟨hp.1, hp.2, ?_⟩
  rw [hp.2]
  exact ⟨A, B, C, hA0, hB, hC, hD⟩

lemma cf_step {x : ℝ} (h : IsQuadratic x) :
    IsQuadratic (Real.gaussMap x) ∧
    conj (Real.gaussMap x) = (conj x - (⌊x⌋ : ℝ))⁻¹ := by
  obtain ⟨a, b, c, ha, hb, hc⟩ := cf_pair h
  have hr : cfRel (b ^ 2 - 4 * a * c) x (conj x) :=
    ⟨a, b, c, ha, hb, hc, rfl⟩
  obtain ⟨h₁, h₂, _⟩ := cf_step_rel h hr
  exact ⟨h₁, h₂⟩

lemma cf_iter {x : ℝ} (h : IsQuadratic x) (n : ℕ) :
    IsQuadratic ((Real.gaussMap^[n]) x) := by
  induction n with
  | zero =>
    exact h
  | succ n ih =>
    rw [Function.iterate_succ_apply']
    exact (cf_step ih).1

set_option maxHeartbeats 1600000 in
lemma cf_rel_iter {x : ℝ} (h : IsQuadratic x) :
    ∃ D : ℤ, ∀ n : ℕ,
      cfRel D ((Real.gaussMap^[n]) x)
        (conj ((Real.gaussMap^[n]) x)) := by
  obtain ⟨a, b, c, ha, hb, hc⟩ := cf_pair h
  refine ⟨b ^ 2 - 4 * a * c, ?_⟩
  intro n
  induction n with
  | zero =>
    exact ⟨a, b, c, ha, hb, hc, rfl⟩
  | succ n ih =>
    rw [Function.iterate_succ_apply']
    exact (cf_step_rel (cf_iter h n) ih).2.2

set_option maxHeartbeats 1600000 in
lemma cf_event {x : ℝ} (h : IsQuadratic x) :
    ∃ n : ℕ, 1 < (Real.gaussMap^[n]) x ∧
      -1 < conj ((Real.gaussMap^[n]) x) ∧
      conj ((Real.gaussMap^[n]) x) < 0 := by
  let X : ℕ → ℝ := fun n => (Real.gaussMap^[n]) x
  let Y : ℕ → ℝ := fun n => conj (X n)
  have hx : ∀ n, Irrational (X n) := by
    intro n
    exact cf_irr (cf_iter h n)
  have hy : ∀ n, Irrational (Y n) := by
    intro n
    exact (cf_other (cf_iter h n)).1
  have hne : X 0 ≠ Y 0 :=
    (cf_other h).2
  have ex : ∀ n, X (n + 1) = (X n - (⌊X n⌋ : ℝ))⁻¹ := by
    intro n
    dsimp only [X]
    rw [Function.iterate_succ_apply']
    rfl
  have ey : ∀ n, Y (n + 1) = (Y n - (⌊X n⌋ : ℝ))⁻¹ := by
    intro n
    dsimp only [Y, X]
    rw [Function.iterate_succ_apply']
    exact (cf_step (cf_iter h n)).2
  exact exists_reduced_pair_of_complete_quotients X Y hx hy hne ex ey

end RealQuadratic
