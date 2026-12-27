/-
Copyright (c) 2026 Yankun Wang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yankun Wang
-/
module

public import NumberFields_Keune_2023.Ch4.Theorem_4_100_Period
public import NumberFields_Keune_2023.Ch4.Definition_4_101_Conjugate
public import NumberFields_Keune_2023.Ch4.Lemma_4_98_SqrtField
public import NumberFields_Keune_2023.Ch4.Proposition_4_96_EventualPeriodic
public import NumberFields_Keune_2023.Ch4.Theorem_4_102_ContinuedFraction

/-! # Theorem 4.57 · Keune, *Number Fields* -/

@[expose] public section

noncomputable section

namespace RealQuadratic

theorem hasEventuallyPeriodicExpansion_of_isQuadratic {γ : ℝ} (hγ : IsQuadratic γ) :
    ContinuedFraction.HasEventuallyPeriodicExpansion γ := cf_period hγ

theorem pairStep_conjPair {γ : ℝ} (hγ : IsQuadratic γ) :
    ContinuedFraction.pairStep (conjPair γ) = conjPair (Real.gaussMap γ) := by
  exact Prod.ext rfl (cf_step hγ).2.symm

theorem gaussMap_conj_of_floor_eq {γ : ℝ} (hγ : IsQuadratic γ) (h : ⌊γ⌋ = ⌊conj γ⌋) :
    Real.gaussMap (conj γ) = conj (Real.gaussMap γ) := by
  rw [(cf_step hγ).2, h]
  rfl

theorem exists_domain_conj_iterate {γ : ℝ} (hγ : IsQuadratic γ) :
    ∃ N : ℕ, ∀ n, N ≤ n → 1 < (Real.gaussMap^[n]) γ ∧
      -1 < conj ((Real.gaussMap^[n]) γ) ∧ conj ((Real.gaussMap^[n]) γ) < 0 := by
  obtain ⟨N, hx, hy, hz⟩ := cf_event hγ
  refine ⟨N, fun n hn => ?_⟩
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hn
  rw [Nat.add_comm, Function.iterate_add_apply]
  obtain ⟨_, h₁, h₂, h₃⟩ := cf_red_iter ⟨cf_iter hγ N, hx, hy, hz⟩ k
  exact ⟨h₁, h₂, h₃⟩

end RealQuadratic
