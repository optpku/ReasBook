/-
Authors: Chenyi Li, Siyuan Shao, Yijie Wang, Feiming Wang, Weiran Shi, Yuhao Jiang, Zebo Liu, Wentao Long
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: optpku/ReasBook@f9674e6420188b5921fdbff7917aaf0e10cfa8a0:ReasBook/Books/IntroductoryLecturesOnConvexOptimization_Nesterov_2004/README.md (Contributors).
-/

import Incoming.IntroductoryLecturesOnConvexOptimization_Nesterov_2004.Compat
import Incoming.IntroductoryLecturesOnConvexOptimization_Nesterov_2004.Chap05.Definition_5_1_1
import Incoming.IntroductoryLecturesOnConvexOptimization_Nesterov_2004.Chap05.Proposition_5_2_1
import Incoming.IntroductoryLecturesOnConvexOptimization_Nesterov_2004.Chap05.Theorem_5_1_8
import Incoming.IntroductoryLecturesOnConvexOptimization_Nesterov_2004.Chap05.Theorem_5_2_1
import Incoming.IntroductoryLecturesOnConvexOptimization_Nesterov_2004.Chap05.Theorem_5_2_3
import ReasLib.Analysis.Convex.SelfConcordantOmegaInverse

open scoped Gradient NewtonDecrement SelfConcordantAuxiliaryFunction
  IntermediateNewtonQuadraticConvergenceRegion

noncomputable section

universe u

variable {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-- The scaled suboptimality `Δ_f(x) = M_f^2 (f(x) - f^*)` used in the path-following bounds. -/
def selfConcordantScaledSuboptimality
    (f : E → ℝ) (Mf : NNReal) (x : E) (fStar : ℝ) : ℝ :=
  (Mf : ℝ) ^ (2 : ℕ) * (f x - fStar)

-- Proof sketch: unfold `selfConcordantScaledSuboptimality`.
/-- Expanding `selfConcordantScaledSuboptimality f M_f x f*` gives `M_f^2 (f(x) - f*)`. -/
theorem selfConcordantScaledSuboptimality_def
    (f : E → ℝ) (Mf : NNReal) (x : E) (fStar : ℝ) :
    selfConcordantScaledSuboptimality f Mf x fStar =
      (Mf : ℝ) ^ (2 : ℕ) * (f x - fStar) := by
  -- This wrapper theorem is purely definitional.
  rfl

/-- The diameter of the initial sublevel set `{x ∈ dom | f x ≤ f(y₀)}` measured in the local norm
at the base point `y₀`. -/
def pathFollowingLevelSetDiameter
    {dom : Set E} (f : E → ℝ) (y0 : dom) : ℝ :=
  sSup
    ((fun p : E × E ↦ hessianLocalNorm f (y0 : E) (p.1 - p.2)) ''
      {p : E × E |
        p.1 ∈ dom ∧ p.2 ∈ dom ∧ f p.1 ≤ f (y0 : E) ∧ f p.2 ≤ f (y0 : E)})

-- Proof sketch: unfold `pathFollowingLevelSetDiameter`.
/-- Expanding `pathFollowingLevelSetDiameter f y₀` gives the supremum of the local-norm distances
between pairs of points in the initial sublevel set. -/
theorem pathFollowingLevelSetDiameter_def
    {dom : Set E} (f : E → ℝ) (y0 : dom) :
    pathFollowingLevelSetDiameter f y0 =
      sSup
        ((fun p : E × E ↦ hessianLocalNorm f (y0 : E) (p.1 - p.2)) ''
          {p : E × E |
            p.1 ∈ dom ∧ p.2 ∈ dom ∧ f p.1 ≤ f (y0 : E) ∧ f p.2 ≤ f (y0 : E)}) := by
  -- This wrapper theorem is purely definitional.
  rfl

/-- The inverse lies on the nonnegative branch and solves the defining equation. -/
theorem selfConcordantOmegaInverse_def {s : ℝ} (hs : 0 ≤ s) :
    0 ≤ (selfConcordantOmegaInverse s : ℝ) ∧ ω (selfConcordantOmegaInverse s) = s :=
  ⟨selfConcordantOmegaInverse_nonneg s, selfConcordantOmega_inverse hs⟩

/-- The path-following threshold argument
`((1 - β(τ)) (1 - 2 β(τ))) / 2` always lies in `(-1, ∞)`. -/
theorem pathFollowingQuadraticRegionTimeThreshold_mem_Ioi (τ : ℝ) :
    -1 <
      ((1 - pathFollowingCenteringBeta τ) * (1 - 2 * pathFollowingCenteringBeta τ)) / 2 := by
  have hsquare : 0 ≤ (4 * pathFollowingCenteringBeta τ - 3) ^ (2 : ℕ) := sq_nonneg _
  nlinarith

/-- The threshold on `t_k` ensuring that the `k`-th path-following iterate has entered the
quadratic-convergence region of the intermediate Newton method. -/
def pathFollowingQuadraticRegionTimeThreshold
    {dom : Set E} (f : E → ℝ) (Mf : NNReal) (y0 : dom) (xStar : E) (τ : ℝ) : ℝ :=
  ω
      (⟨((1 - pathFollowingCenteringBeta τ) * (1 - 2 * pathFollowingCenteringBeta τ)) / 2,
        pathFollowingQuadraticRegionTimeThreshold_mem_Ioi τ⟩ : Set.Ioi (-1 : ℝ)) /
    ((Mf : ℝ) * pathFollowingLevelSetDiameter f y0 *
      selfConcordantOmegaInverse
        (selfConcordantScaledSuboptimality f Mf (y0 : E) (f xStar)))

-- Proof sketch: unfold `pathFollowingQuadraticRegionTimeThreshold`.
/-- Expanding `pathFollowingQuadraticRegionTimeThreshold` gives the scalar threshold on `t_k`
obtained by rearranging the entry condition from the proof of `(5.2.22)`. -/
theorem pathFollowingQuadraticRegionTimeThreshold_def
    {dom : Set E} (f : E → ℝ) (Mf : NNReal) (y0 : dom) (xStar : E) (τ : ℝ) :
    pathFollowingQuadraticRegionTimeThreshold f Mf y0 xStar τ =
      ω
          (⟨((1 - pathFollowingCenteringBeta τ) * (1 - 2 * pathFollowingCenteringBeta τ)) / 2,
            pathFollowingQuadraticRegionTimeThreshold_mem_Ioi τ⟩ : Set.Ioi (-1 : ℝ)) /
        ((Mf : ℝ) * pathFollowingLevelSetDiameter f y0 *
          selfConcordantOmegaInverse
            (selfConcordantScaledSuboptimality f Mf (y0 : E) (f xStar))) := by
  -- This wrapper theorem is purely definitional.
  rfl

/-- The explicit lower bound on the iteration index in `(5.2.22)` forcing the path-following
iterates into the quadratic-convergence region. -/
def pathFollowingQuadraticRegionEntryBound
    {dom : Set E} (f : E → ℝ) (Mf : NNReal) (y0 : dom) (xStar : E) (τ : ℝ) : ℝ :=
  Real.sqrt
    (selfConcordantScaledSuboptimality f Mf (y0 : E) (f xStar) /
        (pathFollowingGammaRadius τ * pathFollowingKappa τ) *
      Real.log
        (((Mf : ℝ) * pathFollowingLevelSetDiameter f y0 *
            selfConcordantOmegaInverse
              (selfConcordantScaledSuboptimality f Mf (y0 : E) (f xStar))) /
          ω
            (⟨((1 - pathFollowingCenteringBeta τ) * (1 - 2 * pathFollowingCenteringBeta τ)) / 2,
              pathFollowingQuadraticRegionTimeThreshold_mem_Ioi τ⟩ : Set.Ioi (-1 : ℝ))))

-- Proof sketch: unfold `pathFollowingQuadraticRegionEntryBound`.
/-- Expanding `pathFollowingQuadraticRegionEntryBound` recovers the square-root bound from
display `(5.2.22)`, written with `pathFollowingGammaRadius τ` and `pathFollowingKappa τ`. -/
theorem pathFollowingQuadraticRegionEntryBound_def
    {dom : Set E} (f : E → ℝ) (Mf : NNReal) (y0 : dom) (xStar : E) (τ : ℝ) :
    pathFollowingQuadraticRegionEntryBound f Mf y0 xStar τ =
      Real.sqrt
        (selfConcordantScaledSuboptimality f Mf (y0 : E) (f xStar) /
            (pathFollowingGammaRadius τ * pathFollowingKappa τ) *
          Real.log
            (((Mf : ℝ) * pathFollowingLevelSetDiameter f y0 *
                selfConcordantOmegaInverse
                  (selfConcordantScaledSuboptimality f Mf (y0 : E) (f xStar))) /
              ω
                (⟨((1 - pathFollowingCenteringBeta τ) *
                    (1 - 2 * pathFollowingCenteringBeta τ)) / 2,
                  pathFollowingQuadraticRegionTimeThreshold_mem_Ioi τ⟩ : Set.Ioi (-1 : ℝ)))) := by
  -- This wrapper theorem is purely definitional.
  rfl

/-- Helper for Theorem 5 2 4: once the path-following iterates enter
`𝒟[f | dom, M_f]`, the one-step stability hypothesis propagates that membership to every later
iterate. -/
lemma intermediateNewtonQuadraticConvergenceRegion_stable_from_le
    {dom : Set E} {Mf : NNRealˣ} {f : E → ℝ} [IsSelfConcordantOnWith dom (Mf : NNReal) f]
    [HasPositiveDefiniteHessianOn dom f]
    {τ : ℝ} (y0 : dom)
    (process : SelfConcordantPathFollowingProcess f Mf y0 τ)
    (hstable :
      ∀ k : ℕ,
        process.y k ∈ 𝒟[f | dom, Mf] →
          process.y (k + 1) ∈ 𝒟[f | dom, Mf])
    {m n : ℕ} (hmn : m ≤ n)
    (hm : process.y m ∈ 𝒟[f | dom, Mf]) :
    process.y n ∈ 𝒟[f | dom, Mf] := by
  -- Rewrite the later index as `m + d` so that repeated use of `hstable` matches the source
  -- forward-invariance argument.
  rcases Nat.exists_eq_add_of_le hmn with ⟨d, rfl⟩
  induction d with
  | zero =>
      simpa using hm
  | succ d ih =>
      -- One more application of the one-step stability hypothesis advances the induction.
      have hstep : process.y ((m + d) + 1) ∈ 𝒟[f | dom, Mf] := hstable (m + d) (ih (Nat.le_add_right _ _))
      simpa [Nat.add_assoc] using hstep

/-- Helper for Theorem 5 2 4: if the initial point `y₀` is not yet in the intermediate Newton
quadratic-convergence region, then its scaled gap above the minimizer value is strictly positive.
-/
lemma scaled_suboptimality_pos_of_not_mem_intermediateNewtonQuadraticConvergenceRegion
    {dom : Set E} {Mf : NNRealˣ} {f : E → ℝ} [IsSelfConcordantOnWith dom (Mf : NNReal) f]
    [HasPositiveDefiniteHessianOn dom f]
    (y0 : dom) (xStar : E) (hmin : IsMinOn f dom xStar)
    (hy0_not : (y0 : E) ∉ 𝒟[f | dom, Mf]) :
    0 < selfConcordantScaledSuboptimality f (Mf : NNReal) (y0 : E) (f xStar) := by
  have hp : 0 < (Mf : ℝ) := NNReal.coe_pos.mpr (pos_iff_ne_zero.mpr (Units.ne_zero Mf))
  have hmin_y0 : f xStar ≤ f (y0 : E) := (isMinOn_iff.mp hmin) _ y0.2
  have hgap_nonneg : 0 ≤ f (y0 : E) - f xStar := sub_nonneg.mpr hmin_y0
  have hscaled_nonneg :
      0 ≤ selfConcordantScaledSuboptimality f (Mf : NNReal) (y0 : E) (f xStar) := by
    -- The scaled gap is a nonnegative scalar multiple of the nonnegative objective gap.
    rw [selfConcordantScaledSuboptimality_def]
    positivity
  by_contra hscaled_not_pos
  have hscaled_eq_zero :
      selfConcordantScaledSuboptimality f (Mf : NNReal) (y0 : E) (f xStar) = 0 := by
    exact le_antisymm (le_of_not_gt hscaled_not_pos) hscaled_nonneg
  have hgap_eq_zero : f (y0 : E) - f xStar = 0 := by
    rw [selfConcordantScaledSuboptimality_def] at hscaled_eq_zero
    exact (mul_eq_zero.mp hscaled_eq_zero).resolve_left (by positivity)
  have hy0_min : IsMinOn f dom (y0 : E) := by
    -- Vanishing gap identifies `y₀` itself as a minimizer on `dom`.
    refine isMinOn_iff.mpr ?_
    intro z hz
    have hmin_z : f xStar ≤ f z := (isMinOn_iff.mp hmin) z hz
    have hy0_eq : f (y0 : E) = f xStar := by
      linarith
    linarith
  have hgrad0 : ∇ f (y0 : E) = 0 :=
    gradient_eq_zero_at_selfconcordant_minimizer
      (dom := dom) (f := f)
      (inferInstance : IsSelfConcordantOnWith dom (Mf : NNReal) f).isOpen_domain y0 hy0_min
  have hy0_mem : (y0 : E) ∈ 𝒟[f | dom, Mf] := by
    -- A minimizer is stationary, so its Newton decrement is zero and therefore lies below the
    -- region threshold `1 / (2 M_f)`.
    rw [mem_intermediateNewtonQuadraticConvergenceRegion_iff (dom := dom) (f := f)
      (Mf := Mf) y0.2]
    have hlambda_eq_zero : λ[f; (y0 : E) | y0.2] = 0 := by
      rw [NewtonDecrement.ofPosDefMem_def]
      simp [hgrad0]
    rw [hlambda_eq_zero]
    exact div_pos one_pos (mul_pos (by norm_num) hp)
  exact hy0_not hy0_mem


variable {D : Set E} {f : E → ℝ} {M : NNRealˣ}
  [hs : IsSelfConcordantOnWith D (M : NNReal) f] [HasPositiveDefiniteHessianOn D f]

/-- The lower estimate in (5.2.3) holds without the small-decrement assumption. -/
theorem selfConcordant_omega_decrement_le_scaled_gap
    [Fact (ClosedConvexFunction (fenchelPrimalExtension D f))]
    {x : E} (hx : x ∈ D) (xStar : D) (hmin : IsMinOn f D (xStar : E)) :
    let a := (M : ℝ) * λ[f; x | hx]
    a - Real.log (1 + a) ≤ (M : ℝ)^2 * (f x - f xStar) := by
  have hp : 0 < (M : ℝ) := NNReal.coe_pos.mpr (pos_iff_ne_zero.mpr (Units.ne_zero M))
  have hg := gradient_eq_zero_at_selfconcordant_minimizer hs.isOpen_domain xStar hmin
  have hv := (selfConcordant_value_bounds_of_dualLocalNorm_gradient_sub
    (Mf := (M : NNReal)) (f := f) xStar.2 hx).1
  dsimp only at hv ⊢
  simp only [firstOrderTaylorModelAt, firstOrderTaylorModelAt_apply, hg, sub_zero, inner_zero_left, add_zero,
    Units.ne_zero, ↓reduceIte, selfConcordantOmega, selfConcordantOmegaArg] at hv
  have ht := mul_le_mul_of_nonneg_left hv (sq_nonneg (M : ℝ))
  rw [mul_add, ← mul_assoc _ (1 / _), mul_one_div_cancel (by positivity), one_mul] at ht
  rw [mul_sub]
  exact le_sub_iff_add_le'.mpr ht

/-- At a centered point, the loss relative to an arbitrary comparator for
the tilted objective is at most ω_*(β). No central-path attainment is needed. -/
theorem selfConcordant_gap_le_omegaStar_of_decrement_le
    {x z : E} (hx : x ∈ D) (hz : z ∈ D) {β : ℝ} (hu : β < 1)
    (hc : λ[f; x | hx] ≤ β / (M : ℝ)) :
    (M : ℝ)^2 * (f x - f z) ≤ -β - Real.log (1 - β) := by
  have hp : 0 < (M : ℝ) := NNReal.coe_pos.mpr (pos_iff_ne_zero.mpr (Units.ne_zero M))
  let r := hessianLocalNorm f x (z - x)
  have hr : 0 ≤ r := hessianLocalNorm_nonneg _ _ _
  have ht := selfConcordant_taylorLowerBound_fromBaseByLocalDistance_nonzero
    (g := f) (Units.ne_zero M) hx hz
  have hl := selfConcordant_gradientPairing_le_dualLocalNorm_mul_baseDistance (g := f) (z := z) hx
  have hpair : inner ℝ (∇ f x) (x - z) ≤ β / (M : ℝ) * r :=
    hl.trans (mul_le_mul_of_nonneg_right hc hr)
  have he := selfConcordant_fenchelEliminate_baseDistance (Units.ne_zero M) hr
    ((div_lt_div_iff_of_pos_right hp).mpr hu)
  dsimp only at ht he
  rw [show inner ℝ (∇ f x) (z - x) = -inner ℝ (∇ f x) (x - z) by
        rw [← inner_neg_right, neg_sub]] at ht
  have hh : f x - f z ≤ (1 / (M : ℝ)^2) *
      (-β - Real.log (1 - β)) := by
    refine le_trans ?_ (show β / (M : ℝ) * r - (1 / (M : ℝ)^2) *
        ((M : ℝ) * r - Real.log (1 + (M : ℝ) * r)) ≤ _ from ?_)
    · unfold r at *
      simp only [selfConcordantOmega, selfConcordantOmegaArg] at ht
      linarith only [ht, hpair]
    · simp only [selfConcordantOmega, selfConcordantOmegaStar, selfConcordantOmegaArg,
        selfConcordantOmegaStarArg, mul_div_cancel₀ _ hp.ne'] at he
      exact he
  have hb := mul_le_mul_of_nonneg_left hh (sq_nonneg (M : ℝ))
  rwa [← mul_assoc, mul_one_div_cancel (by positivity), one_mul] at hb

end
