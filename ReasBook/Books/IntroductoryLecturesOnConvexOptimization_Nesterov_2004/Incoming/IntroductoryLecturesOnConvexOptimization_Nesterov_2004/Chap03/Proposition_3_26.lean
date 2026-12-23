/-
Authors: Chenyi Li, Siyuan Shao, Yijie Wang, Feiming Wang, Weiran Shi, Yuhao Jiang, Zebo Liu, Wentao Long
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: optpku/ReasBook@f9674e6420188b5921fdbff7917aaf0e10cfa8a0:ReasBook/Books/IntroductoryLecturesOnConvexOptimization_Nesterov_2004/README.md (Contributors).
-/

import Incoming.IntroductoryLecturesOnConvexOptimization_Nesterov_2004.Chap03.Definition_3_1_5
import ReasLib.Analysis.Convex.SampledAffineMinorant
import ReasLib.Analysis.Convex.FiniteCombination

universe uE uU uι uR

open scoped BigOperators WithTopConvexAnalysis

/- IntroductoryLecturesOnConvexOptimization_Nesterov_2004:Chap03/Proposition_3_26.lean
Proposition 3.26 (1). A weighted sum of sampled affine lower models lies below the function
when the slopes are subgradients at the sample points and the weights are nonnegative with sum
one. The real subdifferential membership condition gives a supporting inequality at each sample.
Multiplying those inequalities by their weights and summing yields the bound. -/
#check (@_root_.sum_smul_sampledAffineMinorant_le :
  ∀ {ι : Type uι} {E : Type uE} [SeminormedAddCommGroup E] [InnerProductSpace ℝ E]
    [Fintype ι] {f : E → ℝ} (y g : ι → E),
    (∀ i, g i ∈ ∂ (fun z ↦ (f z : WithTop ℝ))((y i))) →
    ∀ (α : ι → ℝ), (∀ i, 0 ≤ α i) → (∑ i, α i = 1) → ∀ x : E,
      (∑ i, α i • sampledAffineMinorant (y i) (g i) (f (y i)) : E →ᵃ[ℝ] ℝ) x ≤ f x)

#check (@_root_.sampledAffineMinorant :
  ∀ {E : Type uE} [SeminormedAddCommGroup E] [InnerProductSpace ℝ E],
    E → E → ℝ → E →ᵃ[ℝ] ℝ)

#check (@_root_.sampledAffineMinorant_apply :
  ∀ {E : Type uE} [SeminormedAddCommGroup E] [InnerProductSpace ℝ E]
    (y g x : E) (fy : ℝ),
    sampledAffineMinorant y g fy x = fy + inner ℝ g (x - y))

#check (@_root_.sum_smul_sampledAffineMinorant_apply :
  ∀ {ι : Type uι} {E : Type uE} [SeminormedAddCommGroup E] [InnerProductSpace ℝ E]
    [Fintype ι] (α : ι → ℝ) (y g : ι → E) (f : E → ℝ) (x : E),
    (∑ i, α i • sampledAffineMinorant (y i) (g i) (f (y i)) : E →ᵃ[ℝ] ℝ) x =
      ∑ i, α i * (f (y i) + inner ℝ (g i) (x - y i)))

/- Proposition 3.26 (2). A convex feasible set contains the center of mass of finitely many
feasible points with nonnegative weights summing to one. Normalization gives the positive total
weight required by `Convex.centerMass_mem`. The textbook uses real scalars. -/
#check (@_root_.Convex.centerMass_mem_of_sum_eq_one :
  ∀ {ι : Type uι} {R : Type uR} [Field R] [LinearOrder R] [IsStrictOrderedRing R]
    {U : Type uU} [Fintype ι] [AddCommGroup U] [Module R U] {S : Set U},
    Convex R S → ∀ u : ι → U, (∀ i, u i ∈ S) →
    ∀ α : ι → R, (∀ i, 0 ≤ α i) → (∑ i, α i = 1) → (Finset.univ).centerMass α u ∈ S)
