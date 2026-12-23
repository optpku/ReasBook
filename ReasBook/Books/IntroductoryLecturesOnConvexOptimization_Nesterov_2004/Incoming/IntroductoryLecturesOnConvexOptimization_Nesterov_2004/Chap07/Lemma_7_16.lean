/-
Authors: Chenyi Li, Siyuan Shao, Yijie Wang, Feiming Wang, Weiran Shi, Yuhao Jiang, Zebo Liu, Wentao Long
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: optpku/ReasBook@f9674e6420188b5921fdbff7917aaf0e10cfa8a0:ReasBook/Books/IntroductoryLecturesOnConvexOptimization_Nesterov_2004/README.md (Contributors).
-/

import Incoming.IntroductoryLecturesOnConvexOptimization_Nesterov_2004.Chap07.Definition_7_81
import Incoming.IntroductoryLecturesOnConvexOptimization_Nesterov_2004.Chap07.Definition_7_82
import Incoming.IntroductoryLecturesOnConvexOptimization_Nesterov_2004.Chap01.Proposition_1_4_5
import ReasLib.Analysis.Convex.Subdifferential.PositivityAffine

universe u v

/- Lemma 7.16 lies in the Chapter 7 whole-space subdifferential / affine-pullback domain.

Mandatory domain-style sampling before refinement:
- `StrictlyPositiveOn` and `StrictlyPositiveOn.inequality` in `Definition_7_81`, the source-facing
  owner and its atomic projection lemma;
- `subdifferential_comp_affineMap_image_adjoint_subset` in `Chap03/Lemma_3_11`, the Euclidean
  affine-pullback bridge on subgradients;
- `IsSubgradientAt.comp_affineMap` in `Chap03/Definition_3_1_5`, the owner-level affine pullback
  theorem on subgradients;
- `matrix_transpose_adjointness` in `Chap01/Proposition_1_4_5`, the Euclidean bridge rewriting
  `⟪g, A (y - x)⟫` as `⟪Aᵀ g, y - x⟫`;
- `mem_preimage_linearMap_add_iff` in `Definition_7_82`, the chapter's canonical bridge for the
  affine preimage set `Q_y = {y | A y + b ∈ Q_x}`.

Best owner abstraction:
- source-facing: the affine-pullback inequality for explicit pulled-back subgradients;
- core/canonical: `StrictlyPositiveOn` together with the Chapter 3 affine-pullback owner
  `IsSubgradientAt.comp_affineMap`;
- bridge/view: the matrix specialization `y ↦ A y + b` from `Definition_7_82`, together with the
  transpose/adjoint identification from `Chap01/Proposition_1_4_5`.

Primitive data:
- the source-facing set `Q`;
- the real-valued objective `f`;
- the affine map `g`, or in coordinates the matrix `A` and translation `b`.

Derived API:
- the affine-pullback inequality for explicit pulled-back subgradients;
- the source-facing matrix-and-translation specialization.

Source/core/bridge triage:
- source-facing: Lemma 7.16's inequality for the affine pullback against pulled-back
  subgradients;
- core/canonical: `StrictlyPositiveOn` and `IsSubgradientAt.comp_affineMap`;
- bridge/view: the matrix specialization of the affine map, the affine preimage `Q_y`, and the
  transpose-adjoint identity.
-/

/- IntroductoryLecturesOnConvexOptimization_Nesterov_2004:Chap07/Lemma_7_16.lean
For an explicit whole-space subgradient `h` of `f` at `g x`, the strict-positivity
inequality for the affine pullback uses the pulled-back vector `g.linear.adjoint h`.
-/
#check (@_root_.StrictlyPositiveOn.inequality_comp_affineMap :
    ∀ {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    {F : Type v} [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]
    {Qx : Set F} {f : F → ℝ}
    (_hf : StrictlyPositiveOn Qx f) (g : E →ᵃ[ℝ] F)
    {x y : E}
    (_hx : x ∈ g ⁻¹' Qx) (_hy : y ∈ g ⁻¹' Qx)
    {h : F} (_hh : h ∈ subdifferentialWithin Set.univ f (g x)),
    0 ≤ f (g y) + f (g x) + inner ℝ (g.linear.adjoint h) (y - x))

/- Lemma 7.16, matrix specialization: for an explicit whole-space subgradient
`g` of `f` at `A.toEuclideanLin x + b`, the strict-positivity inequality for the
affine pullback uses the pulled-back vector `A.transpose.toEuclideanLin g`.
-/
#check (@_root_.StrictlyPositiveOn.inequality_comp_matrix_add :
    ∀ {n m : ℕ}
    {Qx : Set (EuclideanSpace ℝ (Fin n))} {f : EuclideanSpace ℝ (Fin n) → ℝ}
    (_hf : StrictlyPositiveOn Qx f)
    (A : Matrix (Fin n) (Fin m) ℝ) (b : EuclideanSpace ℝ (Fin n))
    {x y : EuclideanSpace ℝ (Fin m)}
    (_hx : A.toEuclideanLin x + b ∈ Qx)
    (_hy : A.toEuclideanLin y + b ∈ Qx)
    {g : EuclideanSpace ℝ (Fin n)}
    (_hg : g ∈ subdifferentialWithin Set.univ f (A.toEuclideanLin x + b)),
    0 ≤
      f (A.toEuclideanLin y + b) + f (A.toEuclideanLin x + b) +
        inner ℝ (A.transpose.toEuclideanLin g) (y - x))
