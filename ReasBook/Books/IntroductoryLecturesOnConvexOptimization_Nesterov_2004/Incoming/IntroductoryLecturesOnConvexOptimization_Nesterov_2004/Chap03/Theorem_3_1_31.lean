/-
Authors: Chenyi Li, Siyuan Shao, Yijie Wang, Feiming Wang, Weiran Shi, Yuhao Jiang, Zebo Liu, Wentao Long
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: optpku/ReasBook@f9674e6420188b5921fdbff7917aaf0e10cfa8a0:ReasBook/Books/IntroductoryLecturesOnConvexOptimization_Nesterov_2004/README.md (Contributors).
-/

import Incoming.IntroductoryLecturesOnConvexOptimization_Nesterov_2004.Compat
import Incoming.IntroductoryLecturesOnConvexOptimization_Nesterov_2004.Chap03.Lemma_3_1_14
import Incoming.IntroductoryLecturesOnConvexOptimization_Nesterov_2004.Chap03.Theorem_3_1_8
import Incoming.IntroductoryLecturesOnConvexOptimization_Nesterov_2004.Chap03.Theorem_3_44
import ReasLib.Analysis.Convex.Minimax.ActiveSubgradient

open scoped BigOperators

universe u v w

/- IntroductoryLecturesOnConvexOptimization_Nesterov_2004:Chap03/Theorem_3_1_31.lean
Theorem 3.1.31, equation (3.1.78). The simplex representation by active relative
subgradients gives the minimax equality for the objective and the lower slice infima. -/
#check (_root_.ReasLib.Analysis.Convex.minimax_eq_of_active_subgradients :
    ∀ {X : Type u} {U : Type v} {ι : Type w} [Fintype ι]
    [SeminormedAddCommGroup X] [InnerProductSpace ℝ X] [AddCommGroup U] [Module ℝ U]
    {P : Set X} {S : Set U} {Ψ : X → U → ℝ} {f : X → ℝ}
    {xStar gStar : X}
    (_hf_eq :
      ∀ ⦃x : X⦄, x ∈ P →
        (f x : WithTop ℝ) = pointwiseSupremumOn S (fun x' u ↦ (Ψ x' u : WithTop ℝ)) x)
    (_hxStar_min : IsMinOn f P xStar)
    (_hgStar_mem : gStar ∈ subdifferentialWithin P f xStar)
    (_horth : ∀ ⦃x : X⦄, x ∈ P → inner ℝ gStar (x - xStar) = 0)
    (weights : Convexity.StdSimplex ℝ ι)
    (u : ι → U) (g : ι → X)
    (_hu_active :
      ∀ i : ι,
        u i ∈ activePointwiseSupremumOnIndices S
          (fun x u ↦ (Ψ x u : WithTop ℝ)) xStar)
    (_hg_mem :
      ∀ i : ι, g i ∈ subdifferentialWithin P (fun x ↦ Ψ x (u i)) xStar)
    (_hgStar_repr : gStar = ∑ i, weights.weights i • g i)
    (_hΨ_bddBelow :
      ∀ ⦃u : U⦄, u ∈ S → BddBelow ((fun x ↦ Ψ x u) '' P))
    (_hu_bar_mem :
      (Finset.univ).centerMass weights.weights u ∈ S)
    (_hbar_domination :
      ∀ ⦃x : X⦄, x ∈ P →
        (∑ i, weights.weights i * Ψ x (u i)) ≤
          Ψ x ((Finset.univ).centerMass weights.weights u)),
    sInf (f '' P) =
      sSup ((fun u ↦ sInf ((fun x ↦ Ψ x u) '' P)) '' S))
