/-
Authors: Chenyi Li, Siyuan Shao, Yijie Wang, Feiming Wang, Weiran Shi, Yuhao Jiang, Zebo Liu, Wentao Long
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: optpku/ReasBook@f9674e6420188b5921fdbff7917aaf0e10cfa8a0:ReasBook/Books/IntroductoryLecturesOnConvexOptimization_Nesterov_2004/README.md (Contributors).
-/

import Incoming.IntroductoryLecturesOnConvexOptimization_Nesterov_2004.Compat
import Incoming.IntroductoryLecturesOnConvexOptimization_Nesterov_2004.Chap07.Algorithm_7_5

import ReasLib.Analysis.Matrix.WeightedGram
import ReasLib.Optimization.Algorithms.CentralSymmetricRounding

noncomputable section

open Matrix
open scoped BigOperators Matrix

universe u

variable {ι : Type u} [Fintype ι]
variable {n : ℕ}

/- This file keeps the finite-family weighted Gram-matrix owner used downstream in Chapter 7 and
adds the convex-combination invariant behind the rank-one update rule of Algorithm 7.6.

Relevant owner-style declarations sampled before refinement:
- `Matrix.vecMulVec`, the canonical rank-one outer-product owner in mathlib;
- `Matrix.vecMulVec_apply`, the canonical entrywise bridge for that owner;
- `centralSymmetricRoundingUpdatedMatrix` in `Algorithm_7_5`, the Chapter 7 owner of the
  Algorithm 7.6 rank-one matrix update;
- `TrussTopologyDesignProblem.stiffnessMatrix` in `Definition_7_22`, the chapter's specialized
  weighted-sum-of-rank-one-matrices owner for truss data.

Best owner abstraction:
- source-facing: `weightedGramMatrix` and the convex-combination invariant for repeated rank-one
  updates from a fixed finite family;
- core/canonical: `vecMulVec` for the rank-one summands;
- bridge/view: the entrywise evaluation lemma and the simplex-weight statements below.

Primitive data:
- a finite family `a : ι → ℝⁿ` or `a : Fin m → ℝⁿ`;
- a weight function `w : ι → ℝ`;
- the update coefficients `αₖ ∈ [0, 1]` and the chosen generators `a_{jₖ}`.

Derived API:
- the textbook notation `B[a](w)`;
- the entrywise formula for `B[a](w)`;
- the one-step and iterated preservation of the simplex-weighted Gram-matrix form.

The right public owner here is the general weighted Gram matrix itself. `Definition_7_22`
specializes the same pattern to truss geometry, and `Proposition_7_7` already depends on this
general owner. The current item is therefore expressed as a theorem on repeated
`centralSymmetricRoundingUpdatedMatrix` steps rather than by introducing a second wrapper around
Algorithm 7.6. -/

/-- The weighted Gram matrix `∑ᵢ wᵢ aᵢ aᵢᵀ` associated to a finite family of vectors in `ℝⁿ`. -/
def weightedGramMatrix (a : ι → EuclideanSpace ℝ (Fin n)) (w : ι → ℝ) : Matrix (Fin n) (Fin n) ℝ :=
  ∑ i, w i • Matrix.vecMulVec (a i) (a i)

namespace WeightedGramMatrix

/- Source-facing Lean notation for the textbook operator `B(w)` attached to the family `a`. -/
scoped notation:max "B[" a:arg "](" w:arg ")" => weightedGramMatrix a w

end WeightedGramMatrix

open scoped WeightedGramMatrix

-- Proof sketch: expand the `(p, q)` entry of each rank-one matrix `aᵢ aᵢᵀ` and distribute the
-- finite sum over the matrix entries.
/-- Evaluating the weighted Gram matrix entrywise gives the coefficient-weighted sum
`∑ᵢ wᵢ aᵢ(p) aᵢ(q)`. -/
theorem weightedGramMatrix_apply (a : ι → EuclideanSpace ℝ (Fin n)) (w : ι → ℝ)
    (p q : Fin n) :
    B[a](w) p q = ∑ i, w i * a i p * a i q := by
  change Matrix.weightedGram a w p q = _
  simpa only [mul_assoc] using Matrix.weightedGram_apply a w p q

/- A single rank-one update with coefficient `α ∈ [0, 1]` preserves the simplex-weighted
Gram matrix form attached to the family `a₁, …, aₘ`. -/
#check (_root_.Matrix.exists_simplex_weights_rounding_update :
  ∀ {n m : ℕ} (a : Fin m → EuclideanSpace ℝ (Fin n)) (weights : StdSimplex ℝ (Fin m))
    (j : Fin m) {α : ℝ}, 0 ≤ α → α ≤ 1 →
    ∃ weights' : StdSimplex ℝ (Fin m),
      centralSymmetricRoundingUpdatedMatrix (B[a](weights.weights)) (a j) α =
        B[a](weights'.weights))

/- IntroductoryLecturesOnConvexOptimization_Nesterov_2004:Chap07/Proposition_7_9.lean
Proposition 7.9 [Chapter7_1.json:55]: if a matrix sequence starts from a convex combination of
the rank-one matrices `aᵢ aᵢᵀ` and each step applies the Algorithm 7.6 rank-one update with some
coefficient `αₖ ∈ [0, 1]` and some chosen generator `a_{jₖ}`, then every `Gₖ` is again a convex
combination of the same rank-one matrices. -/
#check (_root_.Matrix.exists_simplex_weights_rounding_iterates :
  ∀ {n m : ℕ} (a : Fin m → EuclideanSpace ℝ (Fin n)) (G : ℕ → Matrix (Fin n) (Fin n) ℝ)
    (choice : ℕ → Fin m) (α : ℕ → ℝ) (weights0 : StdSimplex ℝ (Fin m)),
    G 0 = B[a](weights0.weights) →
    (∀ k : ℕ, 0 ≤ α k ∧ α k ≤ 1) →
    (∀ k : ℕ,
      G (k + 1) = centralSymmetricRoundingUpdatedMatrix (G k) (a (choice k)) (α k)) →
    ∀ k : ℕ, ∃ weightsk : StdSimplex ℝ (Fin m), G k = B[a](weightsk.weights))
