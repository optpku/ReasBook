/-
Authors: Chenyi Li, Siyuan Shao, Yijie Wang, Feiming Wang, Weiran Shi, Yuhao Jiang, Zebo Liu, Wentao Long
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: optpku/ReasBook@f9674e6420188b5921fdbff7917aaf0e10cfa8a0:ReasBook/Books/IntroductoryLecturesOnConvexOptimization_Nesterov_2004/README.md (Contributors).
-/

import Incoming.IntroductoryLecturesOnConvexOptimization_Nesterov_2004.Chap07.Definition_7_23
import Incoming.IntroductoryLecturesOnConvexOptimization_Nesterov_2004.Chap07.Lemma_7_5

import ReasLib.Optimization.Algorithms.OneSidedRounding

section

open Matrix
open scoped PositiveDefMatrixNorm

variable {n : ℕ}

/- Algorithm 7.7 lies in the Chapter 7 translated ellipsoid-rounding / positive-definite
matrix-dual-norm domain.

Sampled owner-style declarations:
- `positiveDefMatrixNorm_dualNorm_eq_sqrt_inner_inv` in `Chap07/Definition_7_23`, the chapter
  owner of the `G`-dual norm `‖·‖[G,*]`;
- `IsGammaNRounding` in `Chap07/Definition_7_32`, the chapter owner of the resulting `γ n`
  rounding notion;
- `Matrix.vecMulVec`, the canonical rank-one outer-product owner from mathlib;
- `IsMaxOn`, the canonical owner for chosen maximizers on a set.

Best owner abstraction:
- source-facing: Algorithm 7.7's center/shape/maximizer iteration data;
- core/canonical: the Chapter 7 dual norm `‖·‖[G,*]` on positive-definite matrices;
- bridge/view: the explicit inverse-matrix formula for that dual norm and the derived maximal
  radius.

Primitive data:
- the convex set `C`, the parameter `γ`, and the initial data `v₀`, `G₀`;
- the center, shape-matrix, and maximizer sequences;
- positive definiteness of each shape matrix.

Derived API:
- the current `Gₖ`-dual distance, expressed through the chapter owner `‖·‖[G,*]`;
- the maximal radius `rₖ` as the supremum of that dual distance over `C`;
- the initial positive definiteness of `G₀`, recovered from `shape_zero` and `shape_posDef`.

The previous version duplicated the Chapter 7 dual-norm owner by defining the dual distance
directly from `G⁻¹`, introduced a one-off displacement wrapper for `g - v`, and stored the radius
sequence plus `G₀ ≻ 0` as primitive data even though both are derived from the core owner layer.
This refinement keeps the source-facing iteration data, but moves the metric surface back to the
existing Chapter 7 owner and shrinks the primitive record accordingly.
The dimension bound `2 ≤ n` is not primitive algorithm data for this owner layer, so it is left to
later theorem statements where that numerical hypothesis is actually used.
-/

/- IntroductoryLecturesOnConvexOptimization_Nesterov_2004:Chap07/Algorithm_7_7.lean
Algorithm 7.7 records centers, positive-definite shapes, and feasible maximizers of the
translated dual distance. Its center and shape updates apply when the attained radius exceeds
`γ n`. -/
#check (_root_.OneSidedRounding.Run :
  Set (EuclideanSpace ℝ (Fin n)) → ℝ → EuclideanSpace ℝ (Fin n) →
    Matrix (Fin n) (Fin n) ℝ → Type)

#check (_root_.OneSidedRounding.alphaStar :
  ℕ → ℝ → ℝ)

#check (_root_.OneSidedRounding.dualDistance :
  ∀ (G : {G : Matrix (Fin n) (Fin n) ℝ // G.PosDef}) (v g : EuclideanSpace ℝ (Fin n)),
    ℝ)

#check (_root_.OneSidedRounding.dualDistance_eq_sqrt_inner_inv :
  ∀ (G : {G : Matrix (Fin n) (Fin n) ℝ // G.PosDef}) (v g : EuclideanSpace ℝ (Fin n)),
    OneSidedRounding.dualDistance G v g =
      Real.sqrt (inner ℝ (g - v) ((Matrix.toEuclideanLin G.1⁻¹) (g - v))))

#check (_root_.OneSidedRounding.radius :
  ∀ (C : Set (EuclideanSpace ℝ (Fin n))) (G : {G : Matrix (Fin n) (Fin n) ℝ // G.PosDef})
    (v : EuclideanSpace ℝ (Fin n)),
    ℝ)

#check (_root_.OneSidedRounding.radius_eq_sSup :
  ∀ (C : Set (EuclideanSpace ℝ (Fin n))) (G : {G : Matrix (Fin n) (Fin n) ℝ // G.PosDef})
    (v : EuclideanSpace ℝ (Fin n)),
    OneSidedRounding.radius C G v =
      sSup (OneSidedRounding.dualDistance G v '' C))

#check (_root_.OneSidedRounding.argmax :
  ∀ (C : Set (EuclideanSpace ℝ (Fin n))) (G : {G : Matrix (Fin n) (Fin n) ℝ // G.PosDef})
    (v : EuclideanSpace ℝ (Fin n)),
    Set (EuclideanSpace ℝ (Fin n)))

#check (_root_.OneSidedRounding.mem_argmax_iff :
  ∀ {C : Set (EuclideanSpace ℝ (Fin n))} {G : {G : Matrix (Fin n) (Fin n) ℝ // G.PosDef}}
    {v g : EuclideanSpace ℝ (Fin n)},
    g ∈ OneSidedRounding.argmax C G v ↔
      g ∈ C ∧ IsMaxOn (OneSidedRounding.dualDistance G v) C g)

#check (_root_.OneSidedRounding.beta :
  ∀ (dim : ℕ) (r : ℝ),
    ℝ)

#check (_root_.OneSidedRounding.nextCenter :
  ∀ (dim : ℕ) (r : ℝ) (v g : EuclideanSpace ℝ (Fin n)),
    EuclideanSpace ℝ (Fin n))

#check (_root_.OneSidedRounding.nextShape :
  ∀ (dim : ℕ) (r : ℝ) (G : Matrix (Fin n) (Fin n) ℝ) (v g : EuclideanSpace ℝ (Fin n)),
    Matrix (Fin n) (Fin n) ℝ)

#check (_root_.OneSidedRounding.shouldStop :
  ∀ (gamma : ℝ) (dim : ℕ) (r : ℝ),
    Prop)

#check (_root_.OneSidedRounding.Run.currentShape :
  ∀ {C : Set (EuclideanSpace ℝ (Fin n))} {gamma : ℝ} {v0 : EuclideanSpace ℝ (Fin n)}
    {G0 : Matrix (Fin n) (Fin n) ℝ}
    (algorithm : OneSidedRounding.Run C gamma v0 G0) (k : ℕ),
    {G : Matrix (Fin n) (Fin n) ℝ // G.PosDef})

#check (_root_.OneSidedRounding.Run.radius :
  ∀ {C : Set (EuclideanSpace ℝ (Fin n))} {gamma : ℝ} {v0 : EuclideanSpace ℝ (Fin n)}
    {G0 : Matrix (Fin n) (Fin n) ℝ}
    (algorithm : OneSidedRounding.Run C gamma v0 G0) (k : ℕ),
    ℝ)

#check (_root_.OneSidedRounding.Run.oneSidedRoundingSigma :
  ∀ {C : Set (EuclideanSpace ℝ (Fin n))} {gamma : ℝ} {v0 : EuclideanSpace ℝ (Fin n)}
    {G0 : Matrix (Fin n) (Fin n) ℝ}
    (algorithm : OneSidedRounding.Run C gamma v0 G0) (k : ℕ),
    ℝ)

#check (_root_.OneSidedRounding.Run.stoppingCriterion :
  ∀ {C : Set (EuclideanSpace ℝ (Fin n))} {gamma : ℝ} {v0 : EuclideanSpace ℝ (Fin n)}
    {G0 : Matrix (Fin n) (Fin n) ℝ}
    (algorithm : OneSidedRounding.Run C gamma v0 G0) (k : ℕ),
    Prop)

#check (_root_.OneSidedRounding.Run.initial_shape_posDef :
  ∀ {C : Set (EuclideanSpace ℝ (Fin n))} {gamma : ℝ} {v0 : EuclideanSpace ℝ (Fin n)}
    {G0 : Matrix (Fin n) (Fin n) ℝ}
    (algorithm : OneSidedRounding.Run C gamma v0 G0),
    G0.PosDef)

#check (_root_.OneSidedRounding.Run.maximizer_mem_argmax_set :
  ∀ {C : Set (EuclideanSpace ℝ (Fin n))} {gamma : ℝ} {v0 : EuclideanSpace ℝ (Fin n)}
    {G0 : Matrix (Fin n) (Fin n) ℝ}
    (algorithm : OneSidedRounding.Run C gamma v0 G0) (k : ℕ),
    algorithm.maximizer k ∈
      OneSidedRounding.argmax C (algorithm.currentShape k) (algorithm.center k))

#check (_root_.OneSidedRounding.Run.maximizer_mem_and_isMaxOn :
  ∀ {C : Set (EuclideanSpace ℝ (Fin n))} {gamma : ℝ} {v0 : EuclideanSpace ℝ (Fin n)}
    {G0 : Matrix (Fin n) (Fin n) ℝ}
    (algorithm : OneSidedRounding.Run C gamma v0 G0) (k : ℕ),
    algorithm.maximizer k ∈ C ∧
      IsMaxOn
        (OneSidedRounding.dualDistance (algorithm.currentShape k) (algorithm.center k))
        C
        (algorithm.maximizer k))

#check (_root_.OneSidedRounding.Run.center_succ_of_not_stopping :
  ∀ {C : Set (EuclideanSpace ℝ (Fin n))} {gamma : ℝ} {v0 : EuclideanSpace ℝ (Fin n)}
    {G0 : Matrix (Fin n) (Fin n) ℝ}
    (algorithm : OneSidedRounding.Run C gamma v0 G0) {k : ℕ}
    (hk : ¬ algorithm.stoppingCriterion k),
    algorithm.center (k + 1) =
      OneSidedRounding.nextCenter n (algorithm.radius k)
        (algorithm.center k) (algorithm.maximizer k))

#check (_root_.OneSidedRounding.Run.shape_succ_of_not_stopping :
  ∀ {C : Set (EuclideanSpace ℝ (Fin n))} {gamma : ℝ} {v0 : EuclideanSpace ℝ (Fin n)}
    {G0 : Matrix (Fin n) (Fin n) ℝ}
    (algorithm : OneSidedRounding.Run C gamma v0 G0) {k : ℕ}
    (hk : ¬ algorithm.stoppingCriterion k),
    algorithm.shape (k + 1) =
      OneSidedRounding.nextShape n (algorithm.radius k)
        (algorithm.shape k) (algorithm.center k) (algorithm.maximizer k))

section

variable {C : Set (EuclideanSpace ℝ (Fin n))} {gamma : ℝ}
  {v0 : EuclideanSpace ℝ (Fin n)}
    {G0 : Matrix (Fin n) (Fin n) ℝ}

#check (_root_.OneSidedRounding.Run.convexSet :
  OneSidedRounding.Run C gamma v0 G0 → Convex ℝ C)
#check (_root_.OneSidedRounding.Run.interior_nonempty :
  OneSidedRounding.Run C gamma v0 G0 → (interior C).Nonempty)
#check (_root_.OneSidedRounding.Run.gamma_one_lt :
  OneSidedRounding.Run C gamma v0 G0 → 1 < gamma)
#check (_root_.OneSidedRounding.Run.center :
  OneSidedRounding.Run C gamma v0 G0 → ℕ → EuclideanSpace ℝ (Fin n))
#check (_root_.OneSidedRounding.Run.shape :
  OneSidedRounding.Run C gamma v0 G0 → ℕ → Matrix (Fin n) (Fin n) ℝ)
#check (_root_.OneSidedRounding.Run.maximizer :
  OneSidedRounding.Run C gamma v0 G0 → ℕ → EuclideanSpace ℝ (Fin n))
#check (_root_.OneSidedRounding.Run.center_zero :
  ∀ run : OneSidedRounding.Run C gamma v0 G0, run.center 0 = v0)
#check (_root_.OneSidedRounding.Run.shape_zero :
  ∀ run : OneSidedRounding.Run C gamma v0 G0, run.shape 0 = G0)
#check (_root_.OneSidedRounding.Run.shape_posDef :
  ∀ (run : OneSidedRounding.Run C gamma v0 G0) (k : ℕ), (run.shape k).PosDef)
#check (_root_.OneSidedRounding.Run.maximizer_mem_argmax :
  ∀ (run : OneSidedRounding.Run C gamma v0 G0) (k : ℕ),
    let G : {A : Matrix (Fin n) (Fin n) ℝ // A.PosDef} := ⟨run.shape k, run.shape_posDef k⟩
    run.maximizer k ∈ OneSidedRounding.argmax C G (run.center k))
#check (_root_.OneSidedRounding.Run.center_succ :
  ∀ (run : OneSidedRounding.Run C gamma v0 G0) (k : ℕ),
    let G : {A : Matrix (Fin n) (Fin n) ℝ // A.PosDef} := ⟨run.shape k, run.shape_posDef k⟩
    let r := OneSidedRounding.radius C G (run.center k)
    ¬ OneSidedRounding.shouldStop gamma n r →
      run.center (k + 1) = OneSidedRounding.nextCenter n r (run.center k) (run.maximizer k))
#check (_root_.OneSidedRounding.Run.shape_succ :
  ∀ (run : OneSidedRounding.Run C gamma v0 G0) (k : ℕ),
    let G : {A : Matrix (Fin n) (Fin n) ℝ // A.PosDef} := ⟨run.shape k, run.shape_posDef k⟩
    let r := OneSidedRounding.radius C G (run.center k)
    ¬ OneSidedRounding.shouldStop gamma n r →
      run.shape (k + 1) =
        OneSidedRounding.nextShape n r (run.shape k) (run.center k) (run.maximizer k))

end

end
