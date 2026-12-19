/-
Authors: Chenyi Li, Siyuan Shao, Yijie Wang, Feiming Wang, Weiran Shi, Yuhao Jiang, Zebo Liu, Wentao Long
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: optpku/ReasBook@f9674e6420188b5921fdbff7917aaf0e10cfa8a0:ReasBook/Books/IntroductoryLecturesOnConvexOptimization_Nesterov_2004/README.md (Contributors).
-/

import Incoming.IntroductoryLecturesOnConvexOptimization_Nesterov_2004.Compat
import Incoming.IntroductoryLecturesOnConvexOptimization_Nesterov_2004.Chap03.Definition_3_23
import Incoming.IntroductoryLecturesOnConvexOptimization_Nesterov_2004.Chap03.LinearEqualityFeasibleSet

import ReasLib.Analysis.Calculus.TangentCone.Affine
import ReasLib.Analysis.Convex.NormalCone.Affine

noncomputable section

open Matrix
open scoped NormalCone TangentCone

/- IntroductoryLecturesOnConvexOptimization_Nesterov_2004:Chap03/Proposition_3_22.lean
Proposition 3.22. At a feasible point of the affine level set `{x | L x = b}`, the positive
tangent cone is the kernel of the continuous constraint map. In finite-dimensional real
inner product spaces the inward normal cone is the adjoint range. The matrix versions below
use the ambient-universe feasible set and express the adjoint as the real transpose. -/
#check (_root_.posTangentConeAt_linearLevelSet :
  ∀ {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] (L : E →ₗ[ℝ] F),
    Continuous L → ∀ (b : F) {xBar : E}, L xBar = b →
      𝒯[{x | L x = b}] xBar = (L.ker : Set E))

#check (_root_.normalCone_linearLevelSet :
  ∀ {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]
    (L : E →ₗ[ℝ] F) (b : F) {xBar : E}, L xBar = b →
      (N[{x | L x = b}] xBar : Set E) = (L.adjoint.range : Set E))

section

variable {m n : ℕ}

/-- Proposition 3.22 (1), source-facing Chapter 3 specialization: on
`linearEqualityFeasibleSet (Set.univ : Set (EuclideanSpace ℝ (Fin n))) A.toEuclideanLin b`, the
tangent cone is `ker A`. -/
theorem posTangentConeAt_matrix_linearEqualityFeasibleSet
    (A : Matrix (Fin m) (Fin n) ℝ) (b : EuclideanSpace ℝ (Fin m)) {xBar : EuclideanSpace ℝ (Fin n)}
    (hxBar : xBar ∈ linearEqualityFeasibleSet
      (Set.univ : Set (EuclideanSpace ℝ (Fin n))) A.toEuclideanLin b) :
    𝒯[linearEqualityFeasibleSet (Set.univ : Set (EuclideanSpace ℝ (Fin n))) A.toEuclideanLin b] xBar =
      A.toEuclideanLin.ker := by
  have hxEq : A.toEuclideanLin xBar = b := (mem_linearEqualityFeasibleSet_iff.mp hxBar).2
  have hA : Continuous A.toEuclideanLin := LinearMap.continuous_of_finiteDimensional _
  simpa [linearEqualityFeasibleSet] using
    posTangentConeAt_linearLevelSet A.toEuclideanLin hA b hxEq

/-- Proposition 3.22 (2), source-facing Chapter 3 specialization: on
`linearEqualityFeasibleSet (Set.univ : Set (EuclideanSpace ℝ (Fin n))) A.toEuclideanLin b`, the
normal cone is the range of the transpose map `Aᵀ`. -/
theorem normalCone_matrix_linearEqualityFeasibleSet
    (A : Matrix (Fin m) (Fin n) ℝ) (b : EuclideanSpace ℝ (Fin m)) {xBar : EuclideanSpace ℝ (Fin n)}
    (hxBar : xBar ∈ linearEqualityFeasibleSet
      (Set.univ : Set (EuclideanSpace ℝ (Fin n))) A.toEuclideanLin b) :
    (N[linearEqualityFeasibleSet (Set.univ : Set (EuclideanSpace ℝ (Fin n))) A.toEuclideanLin b]
      xBar : Set (EuclideanSpace ℝ (Fin n))) =
      (Aᵀ.toEuclideanLin).range := by
  have hxEq : A.toEuclideanLin xBar = b := (mem_linearEqualityFeasibleSet_iff.mp hxBar).2
  have hAdj : A.toEuclideanLin.adjoint = Aᵀ.toEuclideanLin := by
    simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using
      (Matrix.toEuclideanLin_conjTranspose_eq_adjoint A).symm
  simpa [linearEqualityFeasibleSet, hAdj] using
    normalCone_linearLevelSet A.toEuclideanLin b hxEq

end

end
