/-
Authors: Chenyi Li, Siyuan Shao, Yijie Wang, Feiming Wang, Weiran Shi, Yuhao Jiang, Zebo Liu, Wentao Long
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: optpku/ReasBook@f9674e6420188b5921fdbff7917aaf0e10cfa8a0:ReasBook/Books/IntroductoryLecturesOnConvexOptimization_Nesterov_2004/README.md (Contributors).
-/

import Incoming.IntroductoryLecturesOnConvexOptimization_Nesterov_2004.Compat
import Incoming.IntroductoryLecturesOnConvexOptimization_Nesterov_2004.Chap07.Definition_7_23
import Incoming.IntroductoryLecturesOnConvexOptimization_Nesterov_2004.Chap07.Proposition_7_8
import ReasLib.Optimization.Algorithms.CentralSymmetricRounding

open Matrix
open scoped PositiveDefMatrixNorm

/- IntroductoryLecturesOnConvexOptimization_Nesterov_2004:Chap07/Algorithm_7_5.lean
A centrally symmetric rounding run starts from a prescribed positive-definite matrix.
At each iterate it selects a maximizer of the current matrix dual norm over the balanced
convex body. The maximal dual radius is the supremum over the whole body. Above the
threshold, the matrix undergoes a weighted rank-one update with a coefficient computed
from the normalized squared dual radius. -/
#check (_root_.CentralSymmetricRoundingMethod : ℕ → Type)

/- The weighted dual norm is the support function of the closed primal unit ball. -/
#check (_root_.positiveDefMatrixNorm_dualNorm_apply :
  ∀ {n : ℕ} (G : {G : Matrix (Fin n) (Fin n) ℝ // G.PosDef})
    (s : EuclideanSpace ℝ (Fin n)),
    ‖s‖[G,*] =
      sSup ((fun x : EuclideanSpace ℝ (Fin n) ↦ inner ℝ s x) '' {x | ‖x‖[G] ≤ 1}))

#check (_root_.CentralSymmetricRoundingMethod.mk :
  ∀ {n : ℕ}
    (one_le_dim : 1 ≤ n)
    (body : ConvexBody (EuclideanSpace ℝ (Fin n)))
    (body_balanced : Balanced ℝ (body : Set (EuclideanSpace ℝ (Fin n))))
    (gamma : ℝ)
    (one_lt_gamma : 1 < gamma)
    (initialMatrix : Matrix (Fin n) (Fin n) ℝ)
    (matrix : ℕ → Matrix (Fin n) (Fin n) ℝ)
    (maximizer : ℕ → EuclideanSpace ℝ (Fin n))
    (matrix_posDef : ∀ k : ℕ, (matrix k).PosDef)
    (matrix_zero : matrix 0 = initialMatrix)
    (maximizer_isMaxOn :
      ∀ k : ℕ,
      let G : { G : Matrix (Fin n) (Fin n) ℝ // G.PosDef } := ⟨matrix k, matrix_posDef k⟩
      maximizer k ∈ (body : Set (EuclideanSpace ℝ (Fin n))) ∧
        IsMaxOn (fun g : EuclideanSpace ℝ (Fin n) ↦ ‖g‖[G,*])
          (body : Set (EuclideanSpace ℝ (Fin n))) (maximizer k))
    (matrix_succ_of_gt_threshold :
      ∀ k : ℕ,
      let G : { G : Matrix (Fin n) (Fin n) ℝ // G.PosDef } := ⟨matrix k, matrix_posDef k⟩
      gamma * Real.sqrt (n : ℝ) < centralSymmetricRoundingRadius body G →
        matrix (k + 1) =
          centralSymmetricRoundingUpdatedMatrix (matrix k) (maximizer k)
            (centralSymmetricRoundingAlpha body G)),
    CentralSymmetricRoundingMethod n)

namespace CentralSymmetricRoundingMethod

variable {n : ℕ}

/-- A centrally symmetric rounding method can be used as its underlying matrix sequence
`G₀, G₁, G₂, ...`. -/
instance instCoeFun : CoeFun (CentralSymmetricRoundingMethod n)
    (fun _ ↦ ℕ → Matrix (Fin n) (Fin n) ℝ) where
  coe := CentralSymmetricRoundingMethod.matrix

end CentralSymmetricRoundingMethod

#check (_root_.centralSymmetricRoundingUpdatedMatrix :
  ∀ {n : ℕ} (G : Matrix (Fin n) (Fin n) ℝ) (g : EuclideanSpace ℝ (Fin n)) (α : ℝ),
    Matrix (Fin n) (Fin n) ℝ)

#check (_root_.centralSymmetricRoundingUpdatedMatrix_eq :
  ∀ {n : ℕ} (G : Matrix (Fin n) (Fin n) ℝ) (g : EuclideanSpace ℝ (Fin n)) (α : ℝ),
    centralSymmetricRoundingUpdatedMatrix G g α =
      (1 - α) • G + α • Matrix.vecMulVec g g)

#check (_root_.centralSymmetricRoundingRadius :
  ∀ {n : ℕ} (C : ConvexBody (EuclideanSpace ℝ (Fin n))) (G : { G : Matrix (Fin n) (Fin n) ℝ // G.PosDef }),
    ℝ)

#check (_root_.centralSymmetricRoundingRadius_eq_sSup :
  ∀ {n : ℕ} (C : ConvexBody (EuclideanSpace ℝ (Fin n))) (G : { G : Matrix (Fin n) (Fin n) ℝ // G.PosDef }),
    centralSymmetricRoundingRadius C G =
      sSup ((fun g : EuclideanSpace ℝ (Fin n) ↦ ‖g‖[G,*]) '' (C : Set (EuclideanSpace ℝ (Fin n)))))

#check (_root_.centralSymmetricRoundingAlpha :
  ∀ {n : ℕ} (C : ConvexBody (EuclideanSpace ℝ (Fin n))) (G : { G : Matrix (Fin n) (Fin n) ℝ // G.PosDef }),
    ℝ)

#check (_root_.centralSymmetricRoundingAlpha_eq :
  ∀ {n : ℕ} (C : ConvexBody (EuclideanSpace ℝ (Fin n))) (G : { G : Matrix (Fin n) (Fin n) ℝ // G.PosDef }) (hn : 1 ≤ n),
    centralSymmetricRoundingAlpha C G =
      ((centralSymmetricRoundingRadius C G) ^ (2 : ℕ) - n) /
        ((n : ℝ) * ((centralSymmetricRoundingRadius C G) ^ (2 : ℕ) - 1)))

#check (_root_.CentralSymmetricRoundingMethod.radius :
  ∀ {n : ℕ} (method : CentralSymmetricRoundingMethod n) (k : ℕ),
    ℝ)

#check (_root_.CentralSymmetricRoundingMethod.radius_eq :
  ∀ {n : ℕ} (method : CentralSymmetricRoundingMethod n) (k : ℕ),
    method.radius k =
      centralSymmetricRoundingRadius method.body ⟨method.matrix k, method.matrix_posDef k⟩)

#check (_root_.CentralSymmetricRoundingMethod.alpha :
  ∀ {n : ℕ} (method : CentralSymmetricRoundingMethod n) (k : ℕ),
    ℝ)

#check (_root_.CentralSymmetricRoundingMethod.alpha_eq :
  ∀ {n : ℕ} (method : CentralSymmetricRoundingMethod n) (k : ℕ),
    method.alpha k =
      centralSymmetricRoundingAlpha method.body ⟨method.matrix k, method.matrix_posDef k⟩)

#check (_root_.CentralSymmetricRoundingMethod.stoppingCriterion :
  ∀ {n : ℕ} (method : CentralSymmetricRoundingMethod n) (k : ℕ),
    Prop)

#check (_root_.CentralSymmetricRoundingMethod.Terminates :
  ∀ {n : ℕ} (method : CentralSymmetricRoundingMethod n),
    Prop)

#check (_root_.CentralSymmetricRoundingMethod.stoppingIndex :
  ∀ {n : ℕ}
    {method : CentralSymmetricRoundingMethod n}
    (hTerminate : method.Terminates),
    ℕ)

#check (_root_.CentralSymmetricRoundingMethod.stoppingIndex_isLeast :
  ∀ {n : ℕ}
    {method : CentralSymmetricRoundingMethod n}
    (hTerminate : method.Terminates),
    IsLeast
      {k : ℕ | method.stoppingCriterion k}
      (method.stoppingIndex hTerminate))

#check (_root_.CentralSymmetricRoundingMethod.stoppingIndex_spec :
  ∀ {n : ℕ}
    {method : CentralSymmetricRoundingMethod n}
    (hTerminate : method.Terminates),
    method.stoppingCriterion (method.stoppingIndex hTerminate))

#check (_root_.CentralSymmetricRoundingMethod.stoppingIndex_min :
  ∀ {n : ℕ}
    {method : CentralSymmetricRoundingMethod n}
    (hTerminate : method.Terminates) {k : ℕ}
    (hk : k < method.stoppingIndex hTerminate),
    ¬ method.stoppingCriterion k)

#check (_root_.CentralSymmetricRoundingMethod.threshold_lt_radius_of_lt_stoppingIndex :
  ∀ {n : ℕ}
    {method : CentralSymmetricRoundingMethod n}
    (hTerminate : method.Terminates) {k : ℕ}
    (hk : k < method.stoppingIndex hTerminate),
    method.gamma * Real.sqrt (n : ℝ) < method.radius k)

#check (_root_.CentralSymmetricRoundingMethod.matrix_succ_of_lt_stoppingIndex :
  ∀ {n : ℕ}
    {method : CentralSymmetricRoundingMethod n}
    (hTerminate : method.Terminates) {k : ℕ}
    (hk : k < method.stoppingIndex hTerminate),
    method (k + 1) =
      centralSymmetricRoundingUpdatedMatrix (method k) (method.maximizer k)
        (method.alpha k))
