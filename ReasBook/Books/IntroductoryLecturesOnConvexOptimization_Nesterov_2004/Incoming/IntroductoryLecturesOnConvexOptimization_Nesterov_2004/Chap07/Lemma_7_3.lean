/-
Authors: Chenyi Li, Siyuan Shao, Yijie Wang, Feiming Wang, Weiran Shi, Yuhao Jiang, Zebo Liu, Wentao Long
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: optpku/ReasBook@f9674e6420188b5921fdbff7917aaf0e10cfa8a0:ReasBook/Books/IntroductoryLecturesOnConvexOptimization_Nesterov_2004/README.md (Contributors).
-/

import Mathlib.Analysis.InnerProductSpace.Subspace
import Incoming.IntroductoryLecturesOnConvexOptimization_Nesterov_2004.Chap03.Definition_3_9
import Incoming.IntroductoryLecturesOnConvexOptimization_Nesterov_2004.Chap05.Definition_5_4_4_2
import Incoming.IntroductoryLecturesOnConvexOptimization_Nesterov_2004.Chap05.Theorem_5_4_4_1
import Incoming.IntroductoryLecturesOnConvexOptimization_Nesterov_2004.Chap07.Definition_7_17
import ReasLib.Analysis.Matrix.Spectrum
import ReasLib.Analysis.Matrix.SchattenOne
import ReasLib.Analysis.Matrix.SchattenOne.SupportFunction

open scoped SupportFunction RealSymmetricMatrixSpace

/-
The set Q₂ is the symmetric Schatten one unit ball. It consists of the real symmetric
matrices whose absolute eigenvalues sum to at most one, counted with multiplicity.
The Frobenius pairing gives the trace objective U ↦ trace (XU), so the real support value
is the supremum of this trace objective over Q₂. The greatest trace value is attained.
The closedness, convexity, and Frobenius-ball bounds for Q₂ belong to the shared matrix API.
-/

section
variable {n : ℕ} (X U : 𝕊^n)

#check (_root_.RealSymmetricMatrixSpace.frobeniusInner_eq_trace_mul U X :
    inner ℝ U X = Matrix.trace (X.val * U.val))

end

#check (_root_.RealSymmetricMatrixSpace.isGreatest_traceImage_schattenOneUnitBall :
    ∀ {n : ℕ} (X : 𝕊^n),
      IsGreatest ((fun U : 𝕊^n ↦ Matrix.trace (X.val * U.val)) '' symmetricSchattenOneUnitBall n)
        (ρ(X)))

#check (_root_.RealSymmetricMatrixSpace.supportFunction_toReal_schattenOneUnitBall_eq_sSup_trace :
    ∀ {n : ℕ} (X : 𝕊^n),
      (ξ[symmetricSchattenOneUnitBall n] X).toReal =
        sSup ((fun U : 𝕊^n ↦ Matrix.trace (X.val * U.val)) '' symmetricSchattenOneUnitBall n))

/- IntroductoryLecturesOnConvexOptimization_Nesterov_2004:Chap07/Lemma_7_3.lean
For a real symmetric matrix X, its spectral radius is the real value of the
Frobenius support function of Q₂ in direction X.
-/
#check (_root_.RealSymmetricMatrixSpace.spectralRadius_toReal_eq_supportFunction_schattenOneUnitBall :
    ∀ {n : ℕ} (X : 𝕊^n), ρ(X) = (ξ[symmetricSchattenOneUnitBall n] X).toReal)

/- IntroductoryLecturesOnConvexOptimization_Nesterov_2004:Chap07/Lemma_7_3/Core.lean
For every real symmetric matrix the trace pairing attains its real spectral radius on the
Schatten one unit ball. In positive dimension a signed eigenvector projector attains it.
In dimension zero the witness is zero.
-/
#check (_root_.RealSymmetricMatrixSpace.exists_mem_schattenOneUnitBall_trace_mul_eq_spectralRadius :
    ∀ {n : ℕ} (X : 𝕊^n),
      ∃ U ∈ symmetricSchattenOneUnitBall n, Matrix.trace (X.val * U.val) = ρ(X))
