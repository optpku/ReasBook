/-
Authors: Chenyi Li, Wanli Ma, Zichen Wang
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: optpku/ReasBook@f9674e6420188b5921fdbff7917aaf0e10cfa8a0:ReasBook/Books/OptimizationTheoryAndMethods_SunYuan_2006/README.md (Contributors).
-/

module

public import Mathlib.Analysis.Calculus.ContDiff.Basic
public import Mathlib.Analysis.Convex.Function
public import Mathlib.Analysis.InnerProductSpace.Basic
public import SunYuanOptimizationTheoryMethods.Chapter01.Theorem_1_3_19.HessianBounds

/-!
Reusable closedness bridges for anchored lower level sets from Chapter01 Theorem 1.3.19.
-/

universe u

public section

/-- Auxiliary closedness lemma: the anchored lower level set is closed as a subset of `S`
whenever `f` is continuous on `S`. -/
theorem isClosed_lowerLevelSetOn
    {E : Type u} [TopologicalSpace E]
    (S : Set E) (f : E → ℝ) (x0 : E)
    (hCont : ContinuousOn f S) :
    IsClosed ({y : S | f y ≤ f x0} : Set S) := by
  rw [continuousOn_iff_continuous_restrict] at hCont
  simpa using isClosed_le hCont continuous_const

/-- Auxiliary bridge: if `S` is closed, then `lowerLevelSetOn S f x0` is closed in the ambient
space. -/
theorem isClosed_lowerLevelSetOn_of_isClosed
    {E : Type u} [TopologicalSpace E]
    (S : Set E) (f : E → ℝ) (x0 : E)
    (hS_closed : IsClosed S) (hCont : ContinuousOn f S) :
    IsClosed (lowerLevelSetOn S f x0) := by
  let A : Set S := {y : S | f y ≤ f x0}
  have hA_closed : IsClosed A := isClosed_lowerLevelSetOn S f x0 hCont
  let hSubtypeClosedEmbedding := hS_closed.isClosedEmbedding_subtypeVal
  have hImage_closed : IsClosed (Subtype.val '' A) :=
    hSubtypeClosedEmbedding.isClosed_iff_image_isClosed.mp hA_closed
  have hImage_eq : Subtype.val '' A = lowerLevelSetOn S f x0 := by
    ext y
    constructor
    · intro hy
      rcases hy with ⟨z, hz, rfl⟩
      exact ⟨z.2, hz⟩
    · intro hy
      exact ⟨⟨y, hy.1⟩, by simpa [A] using hy.2, rfl⟩
  rwa [hImage_eq] at hImage_closed

namespace lowerLevelSetOn

/-- Auxiliary relative-closedness bridge for anchored lower level sets in the subtype topology on
`S`; ambient closedness follows from `isClosed_lowerLevelSetOn_of_isClosed` once `S` is known to
be closed. -/
theorem isClosed_subtype
    {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {S : Set E} {f : E → ℝ} {x0 : E}
    (hC2 : ContDiffOn ℝ 2 f S) :
    IsClosed ({y : S | f y ≤ f x0} : Set S) := by
  -- Relative closedness is purely the continuity bridge for the restricted function on `S`.
  simpa using isClosed_lowerLevelSetOn S f x0 hC2.continuousOn

end lowerLevelSetOn
