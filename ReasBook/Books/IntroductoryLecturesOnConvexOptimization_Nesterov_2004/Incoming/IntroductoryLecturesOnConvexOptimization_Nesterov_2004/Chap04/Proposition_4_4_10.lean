/-
Authors: Chenyi Li, Siyuan Shao, Yijie Wang, Feiming Wang, Weiran Shi, Yuhao Jiang, Zebo Liu, Wentao Long
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: optpku/ReasBook@f9674e6420188b5921fdbff7917aaf0e10cfa8a0:ReasBook/Books/IntroductoryLecturesOnConvexOptimization_Nesterov_2004/README.md (Contributors).
-/


import Incoming.IntroductoryLecturesOnConvexOptimization_Nesterov_2004.Chap04.Proposition_4_4_10.Common
import Incoming.IntroductoryLecturesOnConvexOptimization_Nesterov_2004.Chap04.Lemma_4_1_7
import ReasLib.Optimization.Algorithms.Newton.CubicEntry
import ReasLib.Optimization.Algorithms.Newton.CubicTrial

/-!
# Quadratic entry for the cubic Newton iteration (4.1.16)

The bound (4.4.37) specializes the radius estimate of §4.1.5. We expose
the radius and the accepted model parameters explicitly. A separate
estimate needs neither a bound on the orbit nor a fixed parameter.
-/

open scoped Gradient

noncomputable section

universe u

variable {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] {f : E → ℝ} {σ L₀ : ℝ} {L : NNReal} {x₀ xStar : E}
  {stepMap : ℝ → E → E}

/-- Membership is tested on the actual iterate. -/
def InModifiedNewtonQuadraticConvergenceRegion
    (x : ℕ → E) (σ : ℝ) (L : NNReal) (xStar : E) (k : ℕ) : Prop :=
  x k ∈ modifiedNewtonQuadraticConvergenceRegion σ L xStar

namespace NewtonComparison

variable (m : CubicRegularizationMethod f stepMap L₀ L x₀)

include m in
theorem positive : 0 < (L : ℝ) := m.L0_pos.trans_le m.L0_le_L

/-- The model coefficient only needs to dominate the sum of both Taylor errors. -/
theorem model (hf : f ∈ C22[L]) {K : ℝ}
    (hK : ∀ k, (L : ℝ) + m.regularization k ≤ 2 * K) :
    CubicComparison.Model f m.x K := by
  intro k y
  have h := m.objective_succ_le_feasible_comparison
    (hf.toHessianLipschitzOn isOpen_univ convex_univ) (i := k)
    (Set.mem_univ _) (Set.mem_univ y)
  exact h.trans (add_le_add le_rfl
    (mul_le_mul_of_nonneg_right (by linarith [hK k]) (by positivity)))

theorem default_bound (k : ℕ) :
    (L : ℝ) + m.regularization k ≤ 2 * (3 / 2 * (L : ℝ)) := by
  linarith only [m.regularization_le_two_mul_L k]

theorem default_model (hf : f ∈ C22[L]) :
    CubicComparison.Model f m.x (3 / 2 * (L : ℝ)) :=
  model m hf (default_bound m)

theorem level (hf : f ∈ C22[L]) (k : ℕ) : f (m k) ≤ f x₀ := by
  induction k with
  | zero => exact (congrArg f m.x_zero).le
  | succ k ih =>
    have h := default_model m hf k (m k)
    exact (show f (m (k+1)) ≤ f (m k) by simpa using h).trans ih

/-- The tangent and model estimates together save half the worst-case
Taylor coefficient for a convex function. -/
theorem improved_model (hf : f ∈ C22[L]) (hc : ConvexOn ℝ Set.univ f) :
    CubicComparison.Model f m.x (3 / 4 * (L : ℝ)) := by
  intro k y
  have hl := hf.toHessianLipschitzOn isOpen_univ convex_univ
  have hmin := m.step_isMinOn k
  have he := linearized_gradient_eq_neg_cubic_penalty_of_isMinOn hl hmin
  have ha := m.objective_step_le_value k
  rw [cubicRegularizationProblem_optimalValue_toReal_eq_of_isMinOn hmin] at ha
  have ht := CubicComparison.accepted_step_le hl hc (m.regularization_pos k).le
    (m.regularization_le_two_mul_L k) he ha y
  rw [← m.x_succ k] at ht
  rwa [show 3 / 4 * (L : ℝ) / 3 = (L : ℝ) / 4 by ring]

variable (hσ : 0 < σ) (hs : StrongConvexOn Set.univ σ f)
  (hf : f ∈ C22[L]) (hz : IsMinOn f Set.univ xStar)

include hs hf hz

/-- Direct comparison at the minimizer gives the radius recurrence. -/
theorem distance_sq (k : ℕ) :
    σ * ‖m (k+1) - xStar‖ ^ 2 ≤ (L : ℝ) * ‖m k - xStar‖ ^ 3 := by
  have h₁ := hs.quadratic_growth_of_isMinOn_of_mem (Set.mem_univ xStar) hz
    (m (k+1)) (Set.mem_univ _)
  have h₂ := default_model m hf k xStar
  rw [norm_sub_rev xStar] at h₂
  linarith only [h₁, h₂]

include hσ

/-- Once the distance does not increase, stationarity supplies the quadratic rate. -/
theorem rate (k : ℕ) (h : ‖m (k+1) - xStar‖ ≤ ‖m k - xStar‖) :
    ‖m (k+1) - xStar‖ ≤ (6 * (L : ℝ) / σ) * ‖m k - xStar‖ * ‖m k - xStar‖ := by
  have hT := m.step_isMinOn k
  rw [← m.x_succ k] at hT
  have hg := gradient_norm_le_of_isMinOn_cubicRegularizationQuadraticApproximation
    (hf.toHessianLipschitzOn isOpen_univ convex_univ)
    (m.regularization_pos k).le hT (Set.mem_univ _) (Set.mem_univ _)
  have hd : ‖m (k+1) - m k‖ ≤ 2 * ‖m k - xStar‖ := by
    have ht := norm_sub_le_norm_sub_add_norm_sub (m (k+1)) xStar (m k)
    rw [norm_sub_rev xStar] at ht
    linarith only [ht, h]
  have hh := mul_le_mul
    (show ((L : ℝ) + m.regularization k) / 2 ≤ 3 / 2 * L by linarith [default_bound m k])
    (pow_le_pow_left₀ (norm_nonneg _) hd 2) (sq_nonneg _) (by positivity)
  rw [div_mul_eq_mul_div, div_mul_eq_mul_div, le_div_iff₀ hσ]
  linarith only [error_le_grad hs hf hz (m (k+1)), hg, hh]

/-- A uniform contraction on the initial local ball, for the full range of
accepted regularizations. -/
theorem local_contraction {d : ℝ} (hd : 0 ≤ d) (k : ℕ) (hk : ‖m k - xStar‖ ≤ d) :
    ‖m (k+1) - xStar‖ ≤ Real.sqrt ((L : ℝ) * d / σ) * ‖m k - xStar‖ := by
  apply le_of_sq_le_sq _ (by positivity)
  rw [mul_pow, Real.sq_sqrt (by positivity), div_mul_eq_mul_div, le_div_iff₀ hσ]
  linarith only [distance_sq m hs hf hz k, mul_le_mul_of_nonneg_left hk
    (show 0 ≤ (L : ℝ) * ‖m k - xStar‖ ^ 2 by positivity)]

theorem tail {k : ℕ} (hk : InModifiedNewtonQuadraticConvergenceRegion m σ L xStar k) :
    HasQuadraticConvergenceFrom m xStar k := by
  let d := ‖m k - xStar‖
  let c := Real.sqrt ((L : ℝ) * d / σ)
  change (L : ℝ) * d / σ < 1 at hk
  have hd : 0 ≤ d := norm_nonneg _
  have hc : 0 ≤ c := Real.sqrt_nonneg _
  have hc' : c < 1 := by
    simpa only [Real.sqrt_one] using Real.sqrt_lt_sqrt (by positivity) hk
  have hL := positive m
  have hb (n : ℕ) : ‖m (n+k) - xStar‖ ≤ d ∧ ‖m (n+k) - xStar‖ ≤ c ^ n * d := by
    induction n with
    | zero => simp [d]
    | succ n ih =>
      have h := local_contraction m hσ hs hf hz hd (n+k) ih.1
      rw [Nat.succ_add, pow_succ']
      exact ⟨h.trans ((mul_le_of_le_one_left (norm_nonneg _) hc'.le).trans ih.1),
        h.trans (by rw [mul_assoc]; exact mul_le_mul_of_nonneg_left ih.2 hc)⟩
  refine ⟨6 * (L : ℝ) / σ, by positivity, ?_, Nat.zero_le k, ?_⟩
  · apply tendsto_iff_norm_sub_tendsto_zero.mpr
    apply (Filter.tendsto_add_atTop_iff_nat k).mp
    have ht : Filter.Tendsto (fun n : ℕ => c ^ n * d) Filter.atTop (nhds 0) := by
      simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one hc hc').mul_const d
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds ht
      (fun _ => norm_nonneg _) (fun n => (hb n).2)
  · intro j hj
    have hdj := (hb (j-k)).1
    rw [Nat.sub_add_cancel hj] at hdj
    exact rate m hσ hs hf hz j
      ((local_contraction m hσ hs hf hz hd j hdj).trans
        (mul_le_of_le_one_left (norm_nonneg _) hc'.le))

/-- A radius bound and a uniform model coefficient imply the square-root
complexity bound. The entry index is obtained from the iteration itself. -/
theorem entry {K D : ℝ} (hK : (L : ℝ) ≤ K)
    (hreg : ∀ i, (L : ℝ) + m.regularization i ≤ 2 * K)
    (hd : 1 ≤ K * D / σ) (hb : ∀ k, ‖m k - xStar‖ ≤ D) :
    ∃ k : ℕ, (k : ℝ) ≤ 25 / 4 * Real.sqrt (K * D / σ) ∧
      InModifiedNewtonQuadraticConvergenceRegion m σ L xStar k ∧
      HasQuadraticConvergenceFrom m xStar k := by
  obtain ⟨k, hc, hu⟩ := (model m hf hreg).entry hσ ((positive m).trans_le hK) hs hz hd hb
  have ht : InModifiedNewtonQuadraticConvergenceRegion m σ L xStar k :=
    lt_of_le_of_lt (div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_right hK (norm_nonneg _)) hσ.le) hu
  exact ⟨k, hc, ht, tail m hσ hs hf hz ht⟩

/-- The §4.1.5 sublevel radius works for every parameter choice in (4.1.16). -/
theorem sublevel_entry {D : ℝ} (hd : 1 ≤ (3 / 2 * (L : ℝ)) * D / σ)
    (hb : ∀ y, f y ≤ f x₀ → ‖y - xStar‖ ≤ D) :
    ∃ k : ℕ, (k : ℝ) ≤ 25 / 4 * Real.sqrt (3 / 2 * (L : ℝ) * D / σ) ∧
      InModifiedNewtonQuadraticConvergenceRegion m σ L xStar k ∧
      HasQuadraticConvergenceFrom m xStar k :=
  entry m hσ hs hf hz (by linarith [positive m]) (default_bound m) hd
    (fun k => hb _ (level m hf k))

/-- The initial distance alone gives a bound even if the trajectory leaves
the initial ball. This estimate uses every allowed parameter in (4.1.16). -/
theorem initial_entry :
    ∃ k : ℕ, (k : ℝ) ≤ 1 + 13 / 4 * Real.sqrt (Real.sqrt
        (2 / 3 * (3 / 2 * modifiedNewtonCharacteristicQuantity σ L x₀ xStar) ^ 3)) ∧
      InModifiedNewtonQuadraticConvergenceRegion m σ L xStar k ∧
      HasQuadraticConvergenceFrom m xStar k := by
  have hL := positive m
  obtain ⟨k, hb, hu⟩ := (default_model m hf).entry_initial hσ (by positivity) hs hz
  have hi : (L : ℝ) ≤ 3 / 2 * L := by linarith
  have ht : InModifiedNewtonQuadraticConvergenceRegion m σ L xStar k :=
    lt_of_le_of_lt (div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_right hi (norm_nonneg _)) hσ.le) hu
  refine ⟨k, ?_, ht, tail m hσ hs hf hz ht⟩
  rw [m.x_zero] at hb
  rw [modifiedNewtonCharacteristicQuantity_def, ← mul_div_assoc, ← mul_assoc]
  exact hb

/-- For the full range `Mₖ ≤ 2L`, a radius `4D/3` is sufficient for
the complexity bound with parameter `LD/σ`. -/
theorem entry_with_prefix {D : ℝ} (hd : 1 ≤ (L : ℝ) * D / σ)
    (hb : ∀ k : ℕ, (k : ℝ) + 1 ≤ 3 * Real.sqrt ((L : ℝ) * D / σ) →
      8 / 9 * σ * D^2 < f (m k) - f xStar → ‖m k - xStar‖ ≤ 4 / 3 * D) :
    ∃ k : ℕ, (k : ℝ) ≤ 25 / 4 * Real.sqrt ((L : ℝ) * D / σ) ∧
      InModifiedNewtonQuadraticConvergenceRegion m σ L xStar k ∧
      HasQuadraticConvergenceFrom m xStar k := by
  have hL := positive m
  have hmod := improved_model m hf (hs.convexOn (fun r => by positivity))
  have he : (3 / 4 * (L : ℝ)) * (4 / 3 * D) / σ = (L : ℝ) * D / σ := by ring
  obtain ⟨k, hc, hu⟩ := hmod.entry_of_prefix hσ (by positivity) hs hz
    (he.symm ▸ hd : 1 ≤ (3 / 4 * (L : ℝ)) * (4 / 3 * D) / σ) (by
      intro i hi hg
      rw [he] at hi
      exact hb i hi (by linarith only [hg]))
  have ht : InModifiedNewtonQuadraticConvergenceRegion m σ L xStar k := by
    change (L : ℝ) * ‖m k - xStar‖ / σ < 1
    rw [mul_assoc, mul_div_assoc] at hu
    linarith only [hu]
  rw [he] at hc
  exact ⟨k, hc, ht, tail m hσ hs hf hz ht⟩

/-- For the full range `Mₖ ≤ 2L`, a radius `4D/3` is sufficient for
the complexity bound with parameter `LD/σ`. -/
theorem entry_with_radius {D : ℝ} (hd : 1 ≤ (L : ℝ) * D / σ)
    (hb : ∀ k, ‖m k - xStar‖ ≤ 4 / 3 * D) :
    ∃ k : ℕ, (k : ℝ) ≤ 25 / 4 * Real.sqrt ((L : ℝ) * D / σ) ∧
      InModifiedNewtonQuadraticConvergenceRegion m σ L xStar k ∧
      HasQuadraticConvergenceFrom m xStar k :=
  entry_with_prefix m hσ hs hf hz hd (fun i _ _ => hb i)

/-- With the level-set radius used in §4.1.5, the printed coefficient
works for all the parameters in (4.1.16). -/
theorem sublevel_entry_sharp {D : ℝ} (hd : 1 ≤ (L : ℝ) * D / σ)
    (hb : ∀ y, f y ≤ f x₀ → ‖y - xStar‖ ≤ D) :
    ∃ k : ℕ, (k : ℝ) ≤ 25 / 4 * Real.sqrt ((L : ℝ) * D / σ) ∧
      InModifiedNewtonQuadraticConvergenceRegion m σ L xStar k ∧
      HasQuadraticConvergenceFrom m xStar k := by
  have hn := (norm_nonneg _).trans (hb _ le_rfl)
  exact entry_with_radius m hσ hs hf hz hd fun k => by linarith [hb _ (level m hf k), hn]

/-- It suffices to test the objective after one step. -/
theorem entry_of_first_value (hd : 1 ≤ modifiedNewtonCharacteristicQuantity σ L x₀ xStar)
    (hb : f (m 1) - f xStar ≤ 8 / 9 * σ * ‖x₀ - xStar‖^2) :
    ∃ k : ℕ, (k : ℝ) ≤ 25 / 4 * Real.sqrt
        (modifiedNewtonCharacteristicQuantity σ L x₀ xStar) ∧
      InModifiedNewtonQuadraticConvergenceRegion m σ L xStar k ∧
      HasQuadraticConvergenceFrom m xStar k := by
  apply entry_with_prefix m hσ hs hf hz (D := ‖x₀ - xStar‖) hd
  intro i _ hi
  cases i with
  | zero =>
    rw [m.x_zero]
    linarith [norm_nonneg (x₀ - xStar)]
  | succ i =>
    have hm : Antitone fun j => f (m j) := antitone_nat_of_succ_le fun j => by
      simpa using default_model m hf j (m j)
    exact False.elim (hi.not_ge ((sub_le_sub (hm (show 1 ≤ i+1 by omega)) (le_refl (f xStar))).trans hb))

/-- No radius hypothesis is needed for the bound in terms of the
initial characteristic quantity raised to the power three quarters. -/
theorem entry_initial_sharp :
    ∃ k : ℕ, (k : ℝ) ≤ 1 + 13 / 4 * Real.sqrt (Real.sqrt
        (9 / 32 * (modifiedNewtonCharacteristicQuantity σ L x₀ xStar) ^ 3)) ∧
      InModifiedNewtonQuadraticConvergenceRegion m σ L xStar k ∧
      HasQuadraticConvergenceFrom m xStar k := by
  have hL := positive m
  have hmod := improved_model m hf (hs.convexOn (fun r => by positivity))
  obtain ⟨k, hc, hu⟩ := hmod.entry_initial_three_quarters hσ (by positivity) hs hz
  have ht : InModifiedNewtonQuadraticConvergenceRegion m σ L xStar k := by
    change (L : ℝ) * ‖m k - xStar‖ / σ < 1
    rw [mul_assoc, mul_div_assoc] at hu
    linarith only [hu]
  refine ⟨k, ?_, ht, tail m hσ hs hf hz ht⟩
  rw [m.x_zero] at hc
  rw [modifiedNewtonCharacteristicQuantity_def,
    show (9 : ℝ) / 32 * ((L : ℝ) * ‖x₀ - xStar‖ / σ) ^ 3 =
      2 / 3 * (3 / 4 * L * ‖x₀ - xStar‖ / σ) ^ 3 by ring]
  exact hc

omit hs hf hz hσ in
private theorem initial_budget {ξ : ℝ} (h : 1 ≤ ξ) (h' : ξ ≤ 44) :
    1 + 13 / 4 * Real.sqrt (Real.sqrt (9 / 32 * ξ ^ 3)) ≤ 25 / 4 * Real.sqrt ξ := by
  have hx : 0 < ξ := by linarith
  let t := Real.sqrt (Real.sqrt ξ)
  have he : t^2 = Real.sqrt ξ := Real.sq_sqrt (Real.sqrt_nonneg _)
  have h₄ : t^4 = ξ := by
    rw [show (4 : ℕ) = 2 * 2 by decide, pow_mul, he, Real.sq_sqrt hx.le]
  have ht : 1 ≤ t := by
    simpa [t] using Real.sqrt_le_sqrt (Real.sqrt_le_sqrt h)
  have hu : t ≤ 2.576 := by
    by_contra! hu
    linarith [pow_lt_pow_left₀ hu (by norm_num) (by decide : 4 ≠ 0)]
  have ha : Real.sqrt (Real.sqrt (9 / 32 * ξ ^ 3)) ≤ 0.7283 * t^3 := by
    apply Real.sqrt_le_iff.mpr
    refine ⟨by positivity, Real.sqrt_le_iff.mpr ⟨by positivity, ?_⟩⟩
    rw [← h₄]
    linarith only [show 0 ≤ t^12 by positivity]
  rw [← he]
  have hc : 0 ≤ (t - 1) * (2.576 - t) * (13 / 4 * 0.7283 * (t + 1 + 2.576) - 25 / 4) :=
    mul_nonneg (mul_nonneg (sub_nonneg.mpr ht) (sub_nonneg.mpr hu)) (by linarith)
  linarith only [ha, hc, hu, ht]

/-- The square-root bound in (4.4.37), with no condition on the orbit
or on the chosen parameters beyond (4.1.16), for `1 ≤ ζ ≤ 44`. -/
theorem entry_moderate
    (hξ : 1 ≤ modifiedNewtonCharacteristicQuantity σ L x₀ xStar)
    (hb : modifiedNewtonCharacteristicQuantity σ L x₀ xStar ≤ 44) :
    ∃ k : ℕ, (k : ℝ) ≤ 25 / 4 * Real.sqrt
        (modifiedNewtonCharacteristicQuantity σ L x₀ xStar) ∧
      InModifiedNewtonQuadraticConvergenceRegion m σ L xStar k ∧
      HasQuadraticConvergenceFrom m xStar k := by
  obtain ⟨k, hc, hrest⟩ := entry_initial_sharp m hσ hs hf hz
  exact ⟨k, hc.trans (initial_budget hξ hb), hrest⟩

end NewtonComparison

variable (hσ : 0 < σ) (hs : StrongConvexOn Set.univ σ f)
  (hf : f ∈ C22[L]) (hz : IsMinOn f Set.univ xStar)
  (method : CubicRegularizationMethod f stepMap L₀ L x₀)

include hσ hs hf hz

theorem hasQuadraticConvergenceFrom_of_inModifiedNewtonQuadraticConvergenceRegion
    {k : ℕ} (hk : InModifiedNewtonQuadraticConvergenceRegion method σ L xStar k) :
    HasQuadraticConvergenceFrom method xStar k :=
  NewtonComparison.tail method hσ hs hf hz hk

/-- The easy case of (4.4.37), with no additional radius condition. -/
theorem modifiedNewton_hasQuadraticConvergenceFrom_zero_of_characteristicQuantity_lt_one
    (hxi : modifiedNewtonCharacteristicQuantity σ L x₀ xStar < 1) :
    HasQuadraticConvergenceFrom method xStar 0 := by
  apply NewtonComparison.tail method hσ hs hf hz
  change modifiedNewtonCharacteristicQuantity σ L (method 0) xStar < 1
  rw [method.x_zero]
  exact hxi

variable (hball : 44 < modifiedNewtonCharacteristicQuantity σ L x₀ xStar →
    ∀ i : ℕ, 0 < i → (i : ℝ) + 1 ≤ 3 * Real.sqrt
        (modifiedNewtonCharacteristicQuantity σ L x₀ xStar) →
      8 / 9 * σ * ‖x₀ - xStar‖^2 < f (method i) - f xStar →
      ‖method i - xStar‖ ≤ 4 / 3 * ‖x₀ - xStar‖)
  (hxi : 1 ≤ modifiedNewtonCharacteristicQuantity σ L x₀ xStar)

include hball hxi

/-- Proposition 4.4.10 with the initial distance on p. 319. In the
large-characteristic regime the radius is needed only on a finite
prefix while the gap is large. All parameters in (4.1.16) are covered. -/
theorem modifiedNewton_existsQuadraticRegionEntry_le_sqrtCharacteristic :
    ∃ k : ℕ, (k : ℝ) ≤ 25 / 4 * Real.sqrt
        (modifiedNewtonCharacteristicQuantity σ L x₀ xStar) ∧
      InModifiedNewtonQuadraticConvergenceRegion method σ L xStar k ∧
      HasQuadraticConvergenceFrom method xStar k := by
  rcases le_or_gt (modifiedNewtonCharacteristicQuantity σ L x₀ xStar) 44 with hb | hb
  · exact NewtonComparison.entry_moderate method hσ hs hf hz hxi hb
  · apply NewtonComparison.entry_with_prefix method hσ hs hf hz (D := ‖x₀ - xStar‖) hxi
    intro i hi hg
    rcases Nat.eq_zero_or_pos i with rfl | hp
    · rw [method.x_zero]
      linarith [norm_nonneg (x₀ - xStar)]
    exact hball hb i hp hi hg

theorem modifiedNewton_firstQuadraticRegionEntryIndex_le_sqrt_characteristicQuantity
    {N1 : ℕ}
    (hN1 : IsLeast {k : ℕ |
      InModifiedNewtonQuadraticConvergenceRegion method σ L xStar k} N1) :
    (N1 : ℝ) ≤ 25 / 4 * Real.sqrt (modifiedNewtonCharacteristicQuantity σ L x₀ xStar) := by
  obtain ⟨k, hb, ht, -⟩ := modifiedNewton_existsQuadraticRegionEntry_le_sqrtCharacteristic
    hσ hs hf hz method hball hxi
  exact (Nat.cast_le.mpr (hN1.2 ht)).trans hb

theorem modifiedNewton_firstQuadraticConvergenceIndex_le_sqrt_characteristicQuantity
    {N1 : ℕ} (hN1 : IsLeast {k : ℕ | HasQuadraticConvergenceFrom method xStar k} N1) :
    (N1 : ℝ) ≤ 25 / 4 * Real.sqrt (modifiedNewtonCharacteristicQuantity σ L x₀ xStar) := by
  obtain ⟨k, hb, -, ht⟩ := modifiedNewton_existsQuadraticRegionEntry_le_sqrtCharacteristic
    hσ hs hf hz method hball hxi
  exact (Nat.cast_le.mpr (hN1.2 ht)).trans hb
