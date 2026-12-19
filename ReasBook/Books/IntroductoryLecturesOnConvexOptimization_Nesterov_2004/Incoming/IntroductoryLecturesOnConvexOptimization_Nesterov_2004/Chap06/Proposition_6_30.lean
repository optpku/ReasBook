/-
Authors: Chenyi Li, Siyuan Shao, Yijie Wang, Feiming Wang, Weiran Shi, Yuhao Jiang, Zebo Liu, Wentao Long
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: optpku/ReasBook@f9674e6420188b5921fdbff7917aaf0e10cfa8a0:ReasBook/Books/IntroductoryLecturesOnConvexOptimization_Nesterov_2004/README.md (Contributors).
-/

import Incoming.IntroductoryLecturesOnConvexOptimization_Nesterov_2004.Chap06.Lemma_6_4
import ReasLib.Analysis.Convex.EntropyRegularization

open InnerProductSpace
open scoped BigOperators StandardSimplex

universe u

/-
The affine score vector is constructed via the inverse of `EuclideanSpace.equiv`
with coordinates `s_j = f_j + ⟪g_j, xBar - x_j⟫`. The textbook `ℝⁿ` statement
specializes the ambient real inner-product space to `E = EuclideanSpace ℝ (Fin n)`.
Evaluating the entropy-regularized simplex objective at these scores gives the
unshifted formula. The normalized objective differs by the constant `-μ₂ log m`,
so the shift preserves its maximizers.
-/

#check (_root_.ReasLib.Analysis.Convex.EntropyRegularization.affineScores :
  ∀ {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E] (m : ℕ+),
    E → (Fin (m : ℕ) → ℝ) → (Fin (m : ℕ) → E) → (Fin (m : ℕ) → E) →
      EuclideanSpace ℝ (Fin (m : ℕ)))

#check (_root_.ReasLib.Analysis.Convex.EntropyRegularization.affineScores_apply :
  ∀ {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E] (m : ℕ+)
    (xBar : E) (f : Fin (m : ℕ) → ℝ)
    (g points : Fin (m : ℕ) → E) (j : Fin (m : ℕ)),
    _root_.ReasLib.Analysis.Convex.EntropyRegularization.affineScores m xBar f g points j =
      f j + inner ℝ (g j) (xBar - points j))

#check (_root_.ReasLib.Analysis.Convex.EntropyRegularization.affineSimplexObjective_apply :
  ∀ {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E] (m : ℕ+)
    {μ₂ : ℝ} (hμ₂ : 0 < μ₂) (xBar : E) (f : Fin (m : ℕ) → ℝ)
    (g points : Fin (m : ℕ) → E) (u : Δ[m]),
    entropyRegularizedSimplexObjective m ⟨μ₂, hμ₂⟩
      (_root_.ReasLib.Analysis.Convex.EntropyRegularization.affineScores m xBar f g points) u =
        (∑ j : Fin (m : ℕ), u j * (f j + inner ℝ (g j) (xBar - points j))) -
          μ₂ * ∑ j : Fin (m : ℕ), u j * Real.log (u j))

#check (_root_.ReasLib.Analysis.Convex.EntropyRegularization.affineSimplexObjective_isMaxOn_iff :
  ∀ {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E] (m : ℕ+)
    {μ₂ : ℝ} (hμ₂ : 0 < μ₂) (xBar : E) (f : Fin (m : ℕ) → ℝ)
    (g points : Fin (m : ℕ) → E) (u : Δ[m]),
    IsMaxOn
        (fun v : Δ[m] ↦
          (∑ j : Fin (m : ℕ), v j * (f j + inner ℝ (g j) (xBar - points j))) -
            μ₂ * (Real.log (m : ℝ) + ∑ j : Fin (m : ℕ), v j * Real.log (v j)))
        Set.univ u ↔
      u = entropySimplexSoftmax m ⟨μ₂, hμ₂⟩
        (_root_.ReasLib.Analysis.Convex.EntropyRegularization.affineScores m xBar f g points))

/- IntroductoryLecturesOnConvexOptimization_Nesterov_2004:Chap06/Proposition_6_30.lean
Proposition 6.30 [Chapter6_1.json:99] states that, for `μ₂ > 0`, the objective
`∑_j u_j s_j - μ₂ (log m + ∑_j u_j log u_j)` attains its maximum on `Δ_m`
at the softmax of the affine scores and that every maximizer equals this point.
Its coordinates are `exp (s_j / μ₂) / ∑_l exp (s_l / μ₂)`, as given by
`ReasLib.Analysis.Convex.EntropyRegularization.affineSimplexSoftmax_apply`.
-/
#check (_root_.ReasLib.Analysis.Convex.EntropyRegularization.affineSimplexObjective_hasUniqueMaximizer :
  ∀ {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E] (m : ℕ+)
    {μ₂ : ℝ} (hμ₂ : 0 < μ₂) (xBar : E) (f : Fin (m : ℕ) → ℝ)
    (g points : Fin (m : ℕ) → E),
    IsMaxOn
        (fun v : Δ[m] ↦
          (∑ j : Fin (m : ℕ), v j * (f j + inner ℝ (g j) (xBar - points j))) -
            μ₂ * (Real.log (m : ℝ) + ∑ j : Fin (m : ℕ), v j * Real.log (v j)))
        Set.univ
        (entropySimplexSoftmax m ⟨μ₂, hμ₂⟩
          (_root_.ReasLib.Analysis.Convex.EntropyRegularization.affineScores m xBar f g points)) ∧
      ∀ u : Δ[m],
        IsMaxOn
            (fun v : Δ[m] ↦
              (∑ j : Fin (m : ℕ), v j * (f j + inner ℝ (g j) (xBar - points j))) -
                μ₂ * (Real.log (m : ℝ) + ∑ j : Fin (m : ℕ), v j * Real.log (v j)))
            Set.univ u →
          u = entropySimplexSoftmax m ⟨μ₂, hμ₂⟩
            (_root_.ReasLib.Analysis.Convex.EntropyRegularization.affineScores m xBar f g points))
