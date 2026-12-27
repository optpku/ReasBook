/-
Copyright (c) 2026 Yankun Wang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yankun Wang
-/
module

public import NumberFields_Keune_2023.Ch4.Theorem_4_100_Period
public import Mathlib.Tactic

@[expose] public noncomputable section
namespace RealQuadratic

set_option maxHeartbeats 1600000 in
lemma cf_returns_digits {x : ℝ} (hi : Irrational x) {n : ℕ}
    (hp : Function.Periodic (ContinuedFraction.digits x) n) :
    (Real.gaussMap^[n]) x = x := by
  by_contra hne
  let X : ℕ → ℝ := fun k => (Real.gaussMap^[k]) x
  let Y : ℕ → ℝ := fun k => (Real.gaussMap^[k + n]) x
  have hX : ∀ k, Irrational (X k) := fun k =>
    hi.gaussMap_iterate k
  have hY : ∀ k, Irrational (Y k) := fun k =>
    hi.gaussMap_iterate (k + n)
  have hXY : X 0 ≠ Y 0 := by
    simpa [X, Y] using Ne.symm hne
  have hd : ∀ k, ⌊Y k⌋ = ⌊X k⌋ := by
    intro k
    exact hp k
  have eX : ∀ k, X (k + 1) = (X k - ⌊X k⌋)⁻¹ := by
    intro k
    dsimp only [X]
    rw [Function.iterate_succ_apply']
    rfl
  have eY : ∀ k, Y (k + 1) = (Y k - ⌊X k⌋)⁻¹ := by
    intro k
    rw [← hd k]
    dsimp only [Y]
    rw [Nat.add_right_comm k 1 n, Function.iterate_succ_apply']
    rfl
  obtain ⟨k, hkX, _, hkY⟩ :=
    exists_reduced_pair_of_complete_quotients X Y hX hY hXY eX eY
  have hfloor : (⌊X k⌋ : ℝ) ≤ Y k := by
    rw [← hd k]
    exact Int.floor_le _
  have hlt : X k < (⌊X k⌋ : ℝ) + 1 := Int.lt_floor_add_one _
  linarith

set_option maxHeartbeats 1600000 in
lemma cf_red_of_pure {x : ℝ} (h : IsQuadratic x)
    (hp : ContinuedFraction.HasPurelyPeriodicExpansion x) :
    IsReduced x := by
  obtain ⟨n, hn, hper⟩ := hp
  have hret : (Real.gaussMap^[n]) x = x :=
    cf_returns_digits (cf_irr h) hper
  have hmul : ∀ m : ℕ, (Real.gaussMap^[m * n]) x = x := by
    intro m
    induction m with
    | zero => simp
    | succ m ih =>
      rw [Nat.succ_mul, Function.iterate_add_apply, hret, ih]
  obtain ⟨N, hN₁, hN₂, hN₃⟩ := cf_event h
  have hred : IsReduced ((Real.gaussMap^[N]) x) :=
    ⟨cf_iter h N, hN₁, hN₂, hN₃⟩
  have hle : N ≤ N * n := by
    calc
      N = N * 1 := (Nat.mul_one N).symm
      _ ≤ N * n := Nat.mul_le_mul_left N hn
  have hred' := cf_red_iter hred (N * n - N)
  rw [← Function.iterate_add_apply, Nat.sub_add_cancel hle, hmul N] at hred'
  exact hred'

end RealQuadratic
