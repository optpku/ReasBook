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

/- Proposition 6.29 lies in the finite simplex / entropy-smoothing specialization domain.

Sampled owner declarations:
* mathlib `stdSimplex`, via the chapter notation `Δ[m]` from `Definition_6_11`;
* `normalizedEntropyProxFunction` in `Definition_6_14`, the entropy prox owner on `Δ[m]`;
* `entropyRegularizedSimplexObjective` in `Lemma_6_4`, the canonical entropy-regularized simplex
  objective for a positive temperature and a score vector;
* `entropySimplexSoftmax` and `entropyRegularizedSimplexObjective_isMaxOn_iff` in `Lemma_6_4`,
  the canonical softmax maximizer and its maximality characterization.

Best owner abstraction:
* source-facing: the affine score vector `s_j = f_j + ⟪g_j, xBar - x_j⟫`;
* core/canonical: `entropyRegularizedSimplexObjective m μ s` and `entropySimplexSoftmax m μ s`;
* bridge/view: specializing those owners to `affineScores m xBar f g points`.

Primitive data:
* the affine-score data `xBar : E`, `f : Fin m → ℝ`, `g : Fin m → E`, and `points : Fin m → E`.

Derived API:
* the Chapter 6 entropy-regularized simplex objective specialized to the affine score vector;
* the corresponding canonical softmax point and its coordinate formula;
* the source proposition's `IsMaxOn` statement, obtained from the owner theorem after removing the
  source's additive constant `μ₂ log m`.

The textbook `ℝⁿ` statement specializes the real inner-product space to
`E = EuclideanSpace ℝ (Fin n)`.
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

#check (_root_.ReasLib.Analysis.Convex.EntropyRegularization.affineSimplexSoftmax_apply :
  ∀ {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E] (m : ℕ+)
    {μ₂ : ℝ} (hμ₂ : 0 < μ₂) (xBar : E) (f : Fin (m : ℕ) → ℝ)
    (g points : Fin (m : ℕ) → E) (j : Fin (m : ℕ)),
    entropySimplexSoftmax m ⟨μ₂, hμ₂⟩
      (_root_.ReasLib.Analysis.Convex.EntropyRegularization.affineScores m xBar f g points) j =
      Real.exp ((f j + inner ℝ (g j) (xBar - points j)) / μ₂) /
        ∑ l : Fin (m : ℕ), Real.exp ((f l + inner ℝ (g l) (xBar - points l)) / μ₂))

/- IntroductoryLecturesOnConvexOptimization_Nesterov_2004:Chap06/Proposition_6_29.lean
A simplex point maximizes the normalized-entropy affine objective at positive temperature
exactly when it is the softmax of the affine scores divided by the temperature.
-/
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
