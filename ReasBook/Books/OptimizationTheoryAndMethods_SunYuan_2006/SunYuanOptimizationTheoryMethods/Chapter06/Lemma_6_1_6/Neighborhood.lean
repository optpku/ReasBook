/-
Authors: Chenyi Li, Wanli Ma, Zichen Wang
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: optpku/ReasBook@f9674e6420188b5921fdbff7917aaf0e10cfa8a0:ReasBook/Books/OptimizationTheoryAndMethods_SunYuan_2006/README.md (Contributors).
-/

import SunYuanOptimizationTheoryMethods.Chapter06.Assumption_6_1_extra_2

noncomputable section

variable {n : ℕ}

namespace TrustRegionAlgorithm

private abbrev Point (n : ℕ) := EuclideanSpace ℝ (Fin n)

/-- A source-faithful Chapter 6 companion of Assumption `(A₀)` for Lemma `6.1.6`: besides the
base trust-region package, `f` is `C^1` on an open neighborhood containing the initial lower
level set. This is the ambient regularity used by the textbook Taylor expansion along the trial
segments `x_k + t s_k`. -/
class TrustRegionAssumptionA0TrialNeighborhood
    (f : Point n → ℝ) (x0 : Point n) (subproblem : ℕ → TrustRegionSubproblem n)
    (s : ℕ → Point n) : Prop extends TrustRegionAssumptionA0 f x0 subproblem s where
  exists_trialNeighborhood :
    ∃ trialNeighborhood : Set (Point n),
      IsOpen trialNeighborhood ∧
        lowerLevelSetOn Set.univ f x0 ⊆ trialNeighborhood ∧
          ContDiffOn ℝ 1 f trialNeighborhood

/-- The trial-neighborhood companion owner extends the base Chapter 6 Assumption `(A₀)`. -/
instance toTrustRegionAssumptionA0
    {f : Point n → ℝ} {x0 : Point n} {subproblem : ℕ → TrustRegionSubproblem n}
    {s : ℕ → Point n} [h : TrustRegionAssumptionA0TrialNeighborhood f x0 subproblem s] :
    TrustRegionAssumptionA0 f x0 subproblem s :=
  h.toTrustRegionAssumptionA0

/-- The source-faithful companion of `(A₀)` provides an open `C^1` neighborhood around the
initial lower level set. -/
theorem exists_trialNeighborhood
    {f : Point n → ℝ} {x0 : Point n} {subproblem : ℕ → TrustRegionSubproblem n}
    {s : ℕ → Point n} (h : TrustRegionAssumptionA0TrialNeighborhood f x0 subproblem s)
    :
    ∃ trialNeighborhood : Set (Point n),
      IsOpen trialNeighborhood ∧
        lowerLevelSetOn Set.univ f x0 ⊆ trialNeighborhood ∧
          ContDiffOn ℝ 1 f trialNeighborhood :=
  h.exists_trialNeighborhood

/-- A source-faithful Chapter 6 companion of Assumption `(A₀)` for Lemma `6.1.6`: besides the
base trust-region package, `f` is `C^1` on an open neighborhood containing the closure of the
initial lower level set. This is the closure-level regularity needed for the Taylor expansion
behind the uniform model-agreement bound. -/
class TrustRegionAssumptionA0ModelErrorNeighborhood
    (f : Point n → ℝ) (x0 : Point n) (subproblem : ℕ → TrustRegionSubproblem n)
    (s : ℕ → Point n) : Prop extends TrustRegionAssumptionA0 f x0 subproblem s where
  exists_closureTrialNeighborhood :
    ∃ trialNeighborhood : Set (Point n),
      IsOpen trialNeighborhood ∧
        closure (lowerLevelSetOn Set.univ f x0) ⊆ trialNeighborhood ∧
          ContDiffOn ℝ 1 f trialNeighborhood

/-- The model-error neighborhood companion extends the base Chapter 6 Assumption `(A₀)`. -/
instance toTrustRegionAssumptionA0_ofModelErrorNeighborhood
    {f : Point n → ℝ} {x0 : Point n} {subproblem : ℕ → TrustRegionSubproblem n}
    {s : ℕ → Point n} [h : TrustRegionAssumptionA0ModelErrorNeighborhood f x0 subproblem s] :
    TrustRegionAssumptionA0 f x0 subproblem s :=
  h.toTrustRegionAssumptionA0

/-- The model-error neighborhood companion exposes the closure-level `C^1` neighborhood used by
the source Taylor expansion. -/
theorem exists_closureTrialNeighborhood
    {f : Point n → ℝ} {x0 : Point n} {subproblem : ℕ → TrustRegionSubproblem n}
    {s : ℕ → Point n} (h : TrustRegionAssumptionA0ModelErrorNeighborhood f x0 subproblem s) :
    ∃ trialNeighborhood : Set (Point n),
      IsOpen trialNeighborhood ∧
        closure (lowerLevelSetOn Set.univ f x0) ⊆ trialNeighborhood ∧
          ContDiffOn ℝ 1 f trialNeighborhood :=
  h.exists_closureTrialNeighborhood

end TrustRegionAlgorithm
