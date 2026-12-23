/-
Authors: Chenyi Li, Siyuan Shao, Yijie Wang, Feiming Wang, Weiran Shi, Yuhao Jiang, Zebo Liu, Wentao Long
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: optpku/ReasBook@f9674e6420188b5921fdbff7917aaf0e10cfa8a0:ReasBook/Books/IntroductoryLecturesOnConvexOptimization_Nesterov_2004/README.md (Contributors).
-/


import Incoming.IntroductoryLecturesOnConvexOptimization_Nesterov_2004.Chap04.Proposition_4_4_10.Slow

/-!
# Failure of the initial-distance interpretation of (4.4.37)

For the radius of the level set in §4.1.5 see
`NewtonComparison.sublevel_entry_sharp`. Here we test the distance
to the initial point on p. 319 with every step subject to (4.1.16).
The lower bound applies both to entry into the characteristic ball
and to reaching the objective threshold in §4.1.5. It concerns neither
a preassigned constant parameter nor the existence of an asymptotic
quadratic convergence rate with unspecified constant.
-/

noncomputable section

namespace CubicRadius

open Set

private theorem bound {Y T r : ℝ} (ht : T = 25 * r) (hr : 1 ≤ r)
    (hY : Y = T^2) {u : Plane} {k : ℕ}
    (h : u 1 ≤ -Y + (k : ℝ) / (100 * T))
    (hk : ((k+1 : ℕ) : ℝ) ≤ r * (25 / 4 * Real.sqrt (40000 * Y^2))) :
    1 ≤ ‖u‖ := by
  have hp : 0 < T := by linarith
  have hy : 2 ≤ Y := by nlinarith [show 25 ≤ T by linarith]
  have he : Real.sqrt (40000 * Y^2) = 200 * Y := by
    rw [show 40000 * Y^2 = (200 * Y)^2 by ring, Real.sqrt_sq (by linarith)]
  rw [he] at hk
  push_cast at hk
  have hd : (k : ℝ) / (100 * T) ≤ Y/2 := by
    rw [div_le_iff₀ (by positivity : 0 < 100 * T), ht]
    linarith only [hk]
  have hv : u 1 ≤ -1 := by linarith
  have hn : 1 ≤ ‖u 1‖ := by
    rw [Real.norm_eq_abs, abs_of_nonpos (by linarith)]
    linarith
  exact hn.trans (PiLp.norm_apply_le _ _)

private theorem level {f : Plane → ℝ} {L : NNReal} (hs : StrongConvexOn univ 1 f)
    (hz : IsMinOn f univ 0) (hl : 1 ≤ (L : ℝ)) {u : Plane} (hu : 1 ≤ ‖u‖) :
    (1:ℝ) / (18 * (L:ℝ)^2) < f u - f 0 := by
  have h := hs.quadratic_growth_of_isMinOn_of_mem (mem_univ _) hz u (mem_univ _)
  rw [sub_zero] at h
  have hg : 1/2 ≤ f u - f 0 := by nlinarith [sq_nonneg (‖u‖-1)]
  refine lt_of_lt_of_le ?_ hg
  have hL : 0 < (L : ℝ) := by linarith
  rw [div_lt_iff₀ (by positivity)]
  nlinarith

/-- No universal multiple of (4.4.37) controls entry for the full range
of accepted steps in (4.1.16) if the characteristic uses only the initial
distance. The minimum is at zero and the initial distance is one. -/
theorem unbounded_entry_ratio (r : ℝ) (hr : 1 ≤ r) :
    ∃ (f : Plane → ℝ) (L : NNReal) (M : ℝ) (s : ℝ → Plane → Plane)
      (m : CubicRegularizationMethod f s M L axis),
      StrongConvexOn univ 1 f ∧ f ∈ C22[L] ∧ IsMinOn f univ 0 ∧
      1 ≤ modifiedNewtonCharacteristicQuantity 1 L axis 0 ∧
      (∀ j : ℕ, m.regularization (j+1) = L) ∧
      ∀ k : ℕ, (k:ℝ) ≤ r * (25 / 4 * Real.sqrt
          (modifiedNewtonCharacteristicQuantity 1 L axis 0)) →
        1 ≤ ‖m k‖ ∧ ¬ InModifiedNewtonQuadraticConvergenceRegion m 1 L 0 k ∧
          (1:ℝ) / (18 * (L:ℝ)^2) < f (m k) - f 0 := by
  let T := 25 * r
  let Y := T^2
  let A := 100 * Y^2
  let B := A + 1/3
  let b := 16 / 3 * Y / B
  let L : NNReal := ⟨40000 * Y^2, by positivity⟩
  have ht : 25 ≤ T := by unfold T; linarith
  have hY : 1 ≤ Y := by unfold Y; nlinarith
  have hy : 1 ≤ Y^2 := by nlinarith
  have hA : 0 ≤ A := by unfold A; positivity
  have hB : 0 < B := by unfold B; positivity
  have hb : 0 ≤ b := by unfold b; positivity
  have he : B * b = 16 / 3 * Y := by unfold b; field_simp
  have hb' : b ≤ 1 := by
    apply (div_le_iff₀ hB).mpr
    unfold B A
    nlinarith
  have hn : ‖tilted b‖ ≤ 2 := by
    apply le_of_sq_le_sq _ (by norm_num)
    rw [norm_pair, tilted₀, tilted₁]
    nlinarith
  have hl : (L : ℝ) = 40000 * Y^2 := rfl
  have hL : 1 ≤ (L : ℝ) := by linarith
  have hf : cost A B b ∈ C22[L] := by
    apply smooth_obj _ _ _ _ hA hB.le (by simp) hn
    rw [hl]
    unfold B A
    linarith
  have hs : StrongConvexOn univ 1 (cost A B b) := strong_obj _ _ _ _ hA hB.le
  have hz : IsMinOn (cost A B b) univ 0 := zero_min _ _ _ _ hA hB.le
  obtain ⟨s,m,h₁,hr'⟩ := extend hf (hs.convexOn fun _ => by positivity)
    (initialM_spec hY).1 (landing_stationary hY rfl he)
    (landing_accepted hY rfl rfl he hb)
  have hx : modifiedNewtonCharacteristicQuantity 1 L axis 0 = (L : ℝ) := by simp
  refine ⟨_, L, _, s, m, hs, hf, hz, by rwa [hx], hr', ?_⟩
  intro k hk
  rw [hx] at hk
  have hu : 1 ≤ ‖m k‖ := by
    cases k with
    | zero => rw [m.x_zero, norm_axis]
    | succ k =>
      have hp := trajectory (show 0 < T by linarith) rfl hA hb hl hf m h₁ hr' k
      exact bound rfl hr rfl hp.2.2 hk
  refine ⟨hu, ?_, level hs hz hL hu⟩
  change ¬ ((L : ℝ) * ‖m k - 0‖ / 1 < 1)
  rw [sub_zero, div_one]
  exact not_lt.mpr (one_le_mul_of_one_le_of_one_le hL hu)

end CubicRadius
