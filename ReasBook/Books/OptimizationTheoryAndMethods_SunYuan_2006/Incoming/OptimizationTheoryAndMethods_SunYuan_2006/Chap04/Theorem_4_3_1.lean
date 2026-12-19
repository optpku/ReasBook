/-
Authors: Chenyi Li, Wanli Ma, Zichen Wang
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: optpku/ReasBook@f9674e6420188b5921fdbff7917aaf0e10cfa8a0:ReasBook/Books/OptimizationTheoryAndMethods_SunYuan_2006/README.md (Contributors).
-/

import SunYuanOptimizationTheoryMethods.Chapter04.Theorem_4_3_1
import SunYuanOptimizationTheoryMethods.Chapter04.Theorem_4_3_1.Harmonic

open Filter Topology

-- For the existence assertion one can dispense with any direction bound.
#check @FletcherReevesMethod.exists_stationaryAccumulationPoint
#check @fletcherReeves_hasLimitPoint
#check @fletcherReeves_terminatedAt_stationary

-- S-020-L88
-- On p. 192 the step to (4.3.5) needs a limiting descent direction.
-- Eventual boundedness on the chosen subsequence suffices to obtain it.
theorem fletcherReeves_limitPoint_stationary
    {n : ℕ} {f : ConjugateGradientPoint n → ℝ}
    (A : FletcherReevesMethod (ConjugateGradientPoint n) f)
    (hb : Bornology.IsBounded (lowerLevelSetOn Set.univ f A.x0))
    {U : Set (ConjugateGradientPoint n)} (ho : IsOpen U)
    (hc : closure (lowerLevelSetOn Set.univ f A.x0) ⊆ U)
    (hf : ContDiffOn ℝ 1 f U)
    (xStar : ConjugateGradientPoint n) (φ : ℕ → ℕ)
    (hφ : StrictMono φ) (ht : Tendsto (A.x ∘ φ) atTop (𝓝 xStar))
    (hd : ∃ R > 0, ∀ᶠ i in atTop, ‖A.d (φ i)‖ ≤ R) :
    IsStationaryPoint f xStar := by
  by_cases h : ∃ k, A.terminatedAt k
  · obtain ⟨_, hk⟩ := h
    exact fletcherReeves_limitPoint_stationary_of_terminatedAt A xStar φ ⟨hφ,ht⟩ hk
  · exact A.stationary_of_boundedDirections hb
      (fun _ hy => hf.contDiffAt (ho.mem_nhds (hc hy))) (not_exists.mp h) xStar φ ⟨hφ,ht⟩ hd
