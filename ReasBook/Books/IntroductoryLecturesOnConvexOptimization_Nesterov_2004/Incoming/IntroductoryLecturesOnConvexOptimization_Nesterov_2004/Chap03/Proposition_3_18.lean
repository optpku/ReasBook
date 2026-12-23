/-
Authors: Chenyi Li, Siyuan Shao, Yijie Wang, Feiming Wang, Weiran Shi, Yuhao Jiang, Zebo Liu, Wentao Long
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: optpku/ReasBook@f9674e6420188b5921fdbff7917aaf0e10cfa8a0:ReasBook/Books/IntroductoryLecturesOnConvexOptimization_Nesterov_2004/README.md (Contributors).
-/

import Incoming.IntroductoryLecturesOnConvexOptimization_Nesterov_2004.Chap03.Definition_3_1_5
import Incoming.IntroductoryLecturesOnConvexOptimization_Nesterov_2004.Chap03.Definition_3_18
import Incoming.IntroductoryLecturesOnConvexOptimization_Nesterov_2004.Chap03.Lemma_3_1_14
import Incoming.IntroductoryLecturesOnConvexOptimization_Nesterov_2004.Chap03.Remark_3_1_2_1
import Incoming.IntroductoryLecturesOnConvexOptimization_Nesterov_2004.Chap03.Theorem_3_1_8
import ReasLib.Analysis.Convex.GaugePolar
import ReasLib.Analysis.Convex.Subdifferential.WithTopGauge

open scoped Set MinkowskiFunctional WithTopConvexAnalysis

universe u

/- IntroductoryLecturesOnConvexOptimization_Nesterov_2004:Chap03/Proposition_3_18.lean
Proposition 3.18 (2). On the effective domain of the Minkowski functional, the
subdifferential is the active parameter set for the pointwise supremum of the
polar pairings. The polar set uses the one-sided pairing bound by one.
-/
#check (@_root_.WithTopConvexAnalysis.subdifferential_minkowskiFunctional_eq_activePolarIndices :
  ∀ {E : Type u} [SeminormedAddCommGroup E] [InnerProductSpace ℝ E]
    (Q : Set E) {x : E} [FiniteDimensional ℝ E]
    (_ : IsClosed Q)
    (_ : Convex ℝ Q)
    (_ : (0 : E) ∈ Q)
    (_ : x ∈ dom (ψ[Q])),
    ∂ ψ[Q](x) =
      pointwiseSupremumOnActiveIndices (Qᵒ⊙) (fun y g : E ↦ (inner ℝ g y : WithTop ℝ)) x)

/- Proposition 3.18, zero-point case. At zero the subdifferential is the polar set.
-/
#check (@_root_.WithTopConvexAnalysis.subdifferential_minkowskiFunctional_zero_eq_polarSet :
  ∀ {E : Type u} [SeminormedAddCommGroup E] [InnerProductSpace ℝ E]
    (Q : Set E) [FiniteDimensional ℝ E]
    (_ : IsClosed Q)
    (_ : Convex ℝ Q)
    (_ : (0 : E) ∈ Q),
    ∂ ψ[Q](0) = Qᵒ⊙)

/- Proposition 3.18, active-vector reformulation. An active polar vector pairs with
the point to give the Minkowski value.
-/
#check (@_root_.MinkowskiFunctional.activePolarIndices_eq_touching :
  ∀ {E : Type u} [SeminormedAddCommGroup E] [InnerProductSpace ℝ E]
    (Q : Set E) {x : E} [FiniteDimensional ℝ E]
    (_ : IsClosed Q)
    (_ : Convex ℝ Q)
    (_ : (0 : E) ∈ Q)
    (_ : x ∈ dom (ψ[Q])),
    pointwiseSupremumOnActiveIndices (Qᵒ⊙) (fun y g : E ↦ (inner ℝ g y : WithTop ℝ)) x =
      Qᵒ⊙ ∩ {g | (inner ℝ g x : WithTop ℝ) = ψ[Q] x})

/- Polar support-value identity on the effective domain.
-/
#check (@_root_.MinkowskiFunctional.pointwiseSupremumOn_polarSet_eq :
  ∀ {E : Type u} [SeminormedAddCommGroup E] [InnerProductSpace ℝ E]
    (Q : Set E) [FiniteDimensional ℝ E]
    (_ : IsClosed Q)
    (_ : Convex ℝ Q)
    (_ : (0 : E) ∈ Q)
    {x : E} (_ : x ∈ dom (ψ[Q])),
    pointwiseSupremumOn (Qᵒ⊙) (fun y g : E ↦ (inner ℝ g y : WithTop ℝ)) x = ψ[Q] x)

/- Finite-point description of subgradients as polar vectors attaining the Minkowski value.
-/
#check (@_root_.WithTopConvexAnalysis.subdifferential_minkowskiFunctional_eq_polar_touching :
  ∀ {E : Type u} [SeminormedAddCommGroup E] [InnerProductSpace ℝ E] (Q : Set E)
    {x : E} (_ : x ∈ dom (ψ[Q])),
    ∂ ψ[Q](x) = Qᵒ⊙ ∩ {g | (inner ℝ g x : WithTop ℝ) = ψ[Q] x})

/- Upper bound on polar pairings at finite points.
-/
#check (@_root_.MinkowskiFunctional.inner_le_of_mem_polarSet :
  ∀ {E : Type u} [SeminormedAddCommGroup E] [InnerProductSpace ℝ E] (Q : Set E)
    {g y : E} (_ : g ∈ Qᵒ⊙) (_ : y ∈ dom (ψ[Q])),
    (inner ℝ g y : WithTop ℝ) ≤ ψ[Q] y)
