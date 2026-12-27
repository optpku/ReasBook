/-
Copyright (c) 2026 Yankun Wang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yankun Wang
-/
module

public import NumberFields_Keune_2023.Ch5.Lemma_5_49_MixedLog
public import Mathlib.Analysis.Normed.Group.Bounded
public import Mathlib.Topology.Bornology.Basic
public import Mathlib.Topology.Bornology.Constructions

/-! # Lemma 5.27 · Keune, *Number Fields* -/

@[expose] public section

theorem isBounded_preimage_mixedLog (r s : ℕ) {B : Set (Fin (r + s) → ℝ)}
    (hB : Bornology.IsBounded B) :
    Bornology.IsBounded ((fun x : (Fin r → ℝˣ) × (Fin s → ℂˣ) ↦
      (fun i ↦ (x.1 i : ℝ), fun j ↦ (x.2 j : ℂ))) '' (mixedLog r s ⁻¹' B)) := by
  obtain ⟨C, hC⟩ := hB.exists_norm_le
  let A := max C 0
  have hA : 0 ≤ A := le_max_right _ _
  apply isBounded_iff_forall_norm_le.mpr
  refine ⟨Real.exp A, ?_⟩
  rintro _ ⟨x, hx, rfl⟩
  have hcoord (k : Fin (r + s)) : mixedLog r s x k ≤ A := by
    exact (le_abs_self _).trans (((norm_le_pi_norm (mixedLog r s x) k).trans
      (hC _ hx)).trans (le_max_left _ _))
  change max ‖fun i ↦ (x.1 i : ℝ)‖ ‖fun j ↦ (x.2 j : ℂ)‖ ≤ Real.exp A
  apply max_le
  · apply (pi_norm_le_iff_of_nonneg (Real.exp_pos A).le).mpr
    intro i
    have hi := hcoord (Fin.castAdd s i)
    rw [mixedLog_apply_castAdd] at hi
    exact (Real.log_le_iff_le_exp (abs_pos.mpr (x.1 i).ne_zero)).mp hi
  · apply (pi_norm_le_iff_of_nonneg (Real.exp_pos A).le).mpr
    intro j
    have hj := hcoord (Fin.natAdd r j)
    rw [mixedLog_apply_natAdd, mixedLog_complex_eq_two_mul_log] at hj
    apply (Real.log_le_iff_le_exp (norm_pos_iff.mpr (x.2 j).ne_zero)).mp
    linarith

theorem isBounded_preimage_mixedLog_singleton (r s : ℕ) (c : Fin (r + s) → ℝ) :
    Bornology.IsBounded ((fun x : (Fin r → ℝˣ) × (Fin s → ℂˣ) ↦
      (fun i ↦ (x.1 i : ℝ), fun j ↦ (x.2 j : ℂ))) '' (mixedLog r s ⁻¹' {c})) :=
  isBounded_preimage_mixedLog r s Bornology.isBounded_singleton
