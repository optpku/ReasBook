/-
Copyright (c) 2026 Yankun Wang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yankun Wang
-/
module

public import NumberFields_Keune_2023.Ch8.Theorem_8_44
public import Mathlib.Tactic

@[expose] public noncomputable section
namespace NumberField

set_option maxHeartbeats 1600000 in
lemma zeta_pole {a : ℝ} (ha : 0 ≤ a) (ha1 : a < 1)
    (c : ℝ) (hc : c ≠ 0) (g F : ℂ → ℂ)
    (hF : DifferentiableOn ℂ F {s : ℂ | a < s.re})
    (h : ∀ s : ℂ, 1 < s.re → F s + (c : ℂ) * riemannZeta s = g s) :
    ∃ G : ℂ → ℂ, MeromorphicOn G {s : ℂ | a < s.re} ∧
      (∀ s : ℂ, 1 < s.re → G s = g s) ∧
      (∀ s : ℂ, a < s.re → meromorphicOrderAt G s < 0 → s = 1) ∧
      meromorphicOrderAt G 1 = -1 := by
  let C : ℂ → ℂ := fun _ => (c : ℂ)
  have hC (s : ℂ) : AnalyticAt ℂ C s := analyticAt_const
  have hCne : C 1 ≠ 0 := by
    change (c : ℂ) ≠ 0
    exact_mod_cast hc
  have hopen : IsOpen {s : ℂ | a < s.re} :=
    isOpen_lt continuous_const Complex.continuous_re
  have hFa (s : ℂ) (hs : a < s.re) : AnalyticAt ℂ F s :=
    hF.analyticOnNhd hopen s hs
  have hFa1 : AnalyticAt ℂ F 1 := hFa 1 (by simpa using ha1)
  refine ⟨F + C * riemannZeta, ?_, ?_, ?_, ?_⟩
  · intro s hs
    have hs' : 0 < s.re := lt_of_le_of_lt ha hs
    exact (hFa s hs).meromorphicAt.add
      ((hC s).meromorphicAt.mul
        (riemannZeta_meromorphicOn_rightHalfPlane s hs'))
  · intro s hs
    exact h s hs
  · intro s hs hp
    by_contra hne
    have hs' : 0 < s.re := lt_of_le_of_lt ha hs
    have hZ : AnalyticAt ℂ riemannZeta s :=
      riemannZeta_analyticAt_rightHalfPlane hs' hne
    have hG : AnalyticAt ℂ (F + C * riemannZeta) s :=
      (hFa s hs).add ((hC s).mul hZ)
    exact (not_lt_of_ge hG.meromorphicOrderAt_nonneg) hp
  · have horder : meromorphicOrderAt (C * riemannZeta) 1 = -1 := by
      rw [meromorphicOrderAt_mul_of_ne_zero (hC 1) hCne]
      simpa using riemannZeta_simplePole_at_one
    have hlt : meromorphicOrderAt (C * riemannZeta) 1 <
        meromorphicOrderAt F 1 := by
      rw [horder]
      exact lt_of_lt_of_le (WithTop.coe_lt_coe.mpr (show (-1 : ℤ) < 0 by decide)) hFa1.meromorphicOrderAt_nonneg
    rw [meromorphicOrderAt_add_eq_right_of_lt hFa1.meromorphicAt hlt]
    exact horder

end NumberField
