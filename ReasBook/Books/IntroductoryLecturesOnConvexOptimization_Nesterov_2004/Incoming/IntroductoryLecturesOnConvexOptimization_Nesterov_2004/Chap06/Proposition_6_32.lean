/-
Authors: Chenyi Li, Siyuan Shao, Yijie Wang, Feiming Wang, Weiran Shi, Yuhao Jiang, Zebo Liu, Wentao Long
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: optpku/ReasBook@f9674e6420188b5921fdbff7917aaf0e10cfa8a0:ReasBook/Books/IntroductoryLecturesOnConvexOptimization_Nesterov_2004/README.md (Contributors).
-/

import Incoming.IntroductoryLecturesOnConvexOptimization_Nesterov_2004.Compat
import ReasLib.Analysis.Convex.AffineMinorantDual

open scoped InnerProduct

universe u v

variable {ι : Type v} [Fintype ι]
variable {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/- Proposition 6.32 [Chapter6_1.json:101]. The row vectors `g`, base points `points`, and
values `f` give the offset vector `b`, the synthesis map `Aᵀ`, and its Hilbert adjoint `A`.
The dual objective is the infimum of the weighted affine minorants plus half the squared norm. -/

#check (_root_.AffineMinorantDual.offset :
  (ι → E) → (ι → E) → (ι → ℝ) → EuclideanSpace ℝ ι)

#check (_root_.AffineMinorantDual.synthesisMap :
  (ι → E) → (EuclideanSpace ℝ ι →L[ℝ] E))

#check (_root_.AffineMinorantDual.rowMap :
  (ι → E) → (E →L[ℝ] EuclideanSpace ℝ ι))

#check (_root_.AffineMinorantDual.minimand :
  (ι → E) → (ι → E) → (ι → ℝ) → EuclideanSpace ℝ ι → E → ℝ)

#check (_root_.AffineMinorantDual.objective :
  (ι → E) → (ι → E) → (ι → ℝ) → EuclideanSpace ℝ ι → ℝ)

/- Proposition 6.32 [Chapter6_1.json:101] (1). Closed form of the dual objective. -/
#check (_root_.AffineMinorantDual.objective_eq :
  ∀ (g points : ι → E) (f : ι → ℝ) (u : EuclideanSpace ℝ ι),
    AffineMinorantDual.objective g points f u =
      -inner ℝ (AffineMinorantDual.offset g points f) u -
        (1 / 2 : ℝ) * ‖AffineMinorantDual.synthesisMap g u‖ ^ (2 : ℕ))

/- IntroductoryLecturesOnConvexOptimization_Nesterov_2004:Chap06/Proposition_6_32.lean
Proposition 6.32 [Chapter6_1.json:101] (2). The gradient of the dual objective at each weight. -/
#check (_root_.AffineMinorantDual.hasGradientAt_objective :
  ∀ (g points : ι → E) (f : ι → ℝ) (u : EuclideanSpace ℝ ι),
    HasGradientAt (AffineMinorantDual.objective g points f)
      (-AffineMinorantDual.offset g points f -
        AffineMinorantDual.rowMap g (AffineMinorantDual.synthesisMap g u)) u)
