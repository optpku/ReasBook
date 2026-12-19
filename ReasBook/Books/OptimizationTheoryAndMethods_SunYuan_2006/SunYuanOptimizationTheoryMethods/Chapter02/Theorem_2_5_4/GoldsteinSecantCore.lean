/-
Authors: Chenyi Li, Wanli Ma, Zichen Wang
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: optpku/ReasBook@f9674e6420188b5921fdbff7917aaf0e10cfa8a0:ReasBook/Books/OptimizationTheoryAndMethods_SunYuan_2006/README.md (Contributors).
-/

import SunYuanOptimizationTheoryMethods.Chapter02.Algorithm_2_5_3
import SunYuanOptimizationTheoryMethods.Chapter02.Theorem_2_5_4.SecantSlopeCore

open Filter Convex

section Theorem254

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable {f : E → ℝ}
variable {g : E → E}

/-- Helper for Chapter02 Theorem 2.5.4: the Goldstein contradiction only needs a
varying-base secant approximation along accepted normalized steps tending to `0`.
This is the source-faithful bridge that replaces the stronger accepted-segment-closure route. -/
lemma acceptedNormalizedSecantApprox_eventuallyLite
    (A : InexactLineSearchMethod f g)
    (h_hasGradient :
      ∀ y ∈ initialSublevelSet f A.x0, HasGradientVectorAt f (g y) y)
    (h_gradUniform : UniformContinuousOn g (initialSublevelSet f A.x0))
    (hmem : ∀ k : ℕ, A k ∈ initialSublevelSet f A.x0)
    (β : ℕ → ℝ)
    (u : ℕ → E)
    {φ : ℕ → ℕ}
    (hβ_tendsto : Tendsto β atTop (nhds (0 : ℝ)))
    (hβ_pos : ∀ n : ℕ, 0 < β n)
    (hu_norm : ∀ n : ℕ, ‖u n‖ = 1)
    (hsegment_eventually :
      ∃ N0, ∀ n ≥ N0, ∀ s ∈ Set.Icc (0 : ℝ) (β n),
        A (φ n) + s • u n ∈ initialSublevelSet f A.x0)
    (hstep_segment : ∀ n : ℕ, A (φ n + 1) = A (φ n) + β n • u n) :
    ∀ ε' > 0, ∃ N, ∀ n ≥ N,
      |((f (A (φ n + 1)) - f (A (φ n))) / β n) -
          inner ℝ (g (A (φ n))) (u n)| < ε' := by
  intro ε' hε'
  let ε'' : ℝ := ε' / 2
  have hε''_pos : 0 < ε'' := by
    dsimp [ε'']
    linarith
  rcases (Metric.uniformContinuousOn_iff.mp h_gradUniform) ε'' hε''_pos with
    ⟨δ, hδ_pos, hδ_spec⟩
  obtain ⟨N, hN⟩ := Metric.tendsto_atTop.1 hβ_tendsto δ hδ_pos
  rcases hsegment_eventually with ⟨N0, hsegment⟩
  refine ⟨max N N0, ?_⟩
  intro n hn
  have hnβ : n ≥ N := le_trans (le_max_left _ _) hn
  have hnsegment : n ≥ N0 := le_trans (le_max_right _ _) hn
  have hβ_nonneg : 0 ≤ β n := (hβ_pos n).le
  have hβ_small : β n < δ := by
    simpa [Real.dist_eq, abs_of_nonneg hβ_nonneg] using hN n hnβ
  have hx : A (φ n) ∈ initialSublevelSet f A.x0 := hmem (φ n)
  have hgrad_bound :
      ∀ s ∈ Set.Icc (0 : ℝ) (β n),
        ‖g (A (φ n) + s • u n) - g (A (φ n))‖ ≤ ε'' := by
    intro s hs
    have hs_mem : A (φ n) + s • u n ∈ initialSublevelSet f A.x0 :=
      hsegment n hnsegment s hs
    have hdist_small :
        dist (A (φ n) + s • u n) (A (φ n)) < δ := by
      calc
        dist (A (φ n) + s • u n) (A (φ n)) = ‖s • u n‖ := by
          rw [dist_eq_norm, add_sub_cancel_left]
        _ = |s| * ‖u n‖ := norm_smul s (u n)
        _ = s := by
          rw [abs_of_nonneg hs.1, hu_norm n]
          ring
        _ < δ := lt_of_le_of_lt hs.2 hβ_small
    have hclose :
        dist (g (A (φ n) + s • u n)) (g (A (φ n))) < ε'' :=
      hδ_spec (A (φ n) + s • u n) hs_mem (A (φ n)) hx hdist_small
    exact le_of_lt <| by
      simpa [dist_eq_norm] using hclose
  have hsecant_small :
      |((f (A (φ n) + β n • u n) - f (A (φ n))) / β n) -
          inner ℝ (g (A (φ n))) (u n)| < ε' := by
    calc
      |((f (A (φ n) + β n • u n) - f (A (φ n))) / β n) -
          inner ℝ (g (A (φ n))) (u n)| ≤
          ε'' * ‖u n‖ := by
            exact shortRaySecantSlopeError_le_gradDiffNorm
              (x0 := A.x0)
              (g := g)
              h_hasGradient
              (hβ_pos n)
              (hsegment n hnsegment)
              hgrad_bound
      _ = ε'' := by rw [hu_norm n, mul_one]
      _ < ε' := by
        dsimp [ε'']
        linarith
  -- Rewrite the normalized endpoint back to the accepted iterate update.
  rw [← hstep_segment n] at hsecant_small
  exact hsecant_small

end Theorem254
