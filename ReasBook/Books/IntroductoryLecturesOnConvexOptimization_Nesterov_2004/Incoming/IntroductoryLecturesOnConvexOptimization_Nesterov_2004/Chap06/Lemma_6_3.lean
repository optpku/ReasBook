/-
Authors: Chenyi Li, Siyuan Shao, Yijie Wang, Feiming Wang, Weiran Shi, Yuhao Jiang, Zebo Liu, Wentao Long
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: optpku/ReasBook@f9674e6420188b5921fdbff7917aaf0e10cfa8a0:ReasBook/Books/IntroductoryLecturesOnConvexOptimization_Nesterov_2004/README.md (Contributors).
-/

import Incoming.IntroductoryLecturesOnConvexOptimization_Nesterov_2004.Chap06.Definition_6_14
import ReasLib.Analysis.Convex.Entropy
import ReasLib.Analysis.InnerProductSpace.StdSimplex

open scoped StandardSimplex

universe u

/- IntroductoryLecturesOnConvexOptimization_Nesterov_2004:Chap06/Lemma_6_3.lean
Lemma 6.3 (1). On the standard simplex, the ambient formula for the normalized entropy
prox function is 1-strongly convex with respect to the coordinate ℓ₁ seminorm.
The formula adds the constant log n to the entropy sum from Proposition 2.5.
The analogous result in Euclidean coordinates uses the preimage under the coordinate equivalence. -/
#check (_root_.normalizedEntropyProx_strongConvexOn : ∀ (n : ℕ+),
    StrongConvexOnWith
      (simplexL1Seminorm (n : ℕ)) 1
      Δ[n]
      (fun x ↦ Real.log (n : ℝ) + entropyFunction (n : ℕ) x))

#check (_root_.EuclideanSpace.normalizedEntropyProx_strongConvexOn : ∀ (n : ℕ+),
    StrongConvexOnWith
      (EuclideanSpace.l1Seminorm (n : ℕ)) 1
      ((EuclideanSpace.equiv (Fin (n : ℕ)) ℝ) ⁻¹' Δ[n])
      (fun x : EuclideanSpace ℝ (Fin (n : ℕ)) ↦
        Real.log (n : ℝ) +
          entropyFunction (n : ℕ) ((EuclideanSpace.equiv (Fin (n : ℕ)) ℝ) x)))

/- Lemma 6.3 (2). The normalized entropy prox function vanishes at the canonical simplex
center `(1 / n) \bar e_n`. The n equal entropy terms sum to −log n, canceling the shift. -/
#check (_root_.normalizedEntropyProx_barycenter_eq_zero : ∀ (n : ℕ+),
    normalizedEntropyProxFunction n (stdSimplex.barycenter : Δ[n]) = 0)

/- Lemma 6.3 (3). Every coordinate contributes a nonpositive entropy term on the simplex,
and every vertex has zero entropy sum. Thus log n is the greatest value and the supremum
of the range of the normalized entropy prox function. -/
#check (_root_.normalizedEntropyProx_isGreatest_range : ∀ (n : ℕ+),
    IsGreatest (Set.range (normalizedEntropyProxFunction n)) (Real.log (n : ℝ)))

#check (_root_.normalizedEntropyProx_sSup_range : ∀ (n : ℕ+),
    sSup (Set.range (normalizedEntropyProxFunction n)) = Real.log (n : ℝ))

#check (_root_.normalizedEntropyProx_le_log : ∀ (n : ℕ+) (x : Δ[n]),
    normalizedEntropyProxFunction n x ≤ Real.log (n : ℝ))

#check (_root_.normalizedEntropyProx_vertex_eq_log : ∀ (n : ℕ+) (i : Fin (n : ℕ)),
    normalizedEntropyProxFunction n (stdSimplex.vertex i) = Real.log (n : ℝ))

#check (_root_.entropyFunction_barycenter_eq_neg_log : ∀ (n : ℕ+),
    entropyFunction (n : ℕ) (stdSimplex.barycenter : Δ[n]) = -Real.log (n : ℝ))

#check (_root_.StrongConvexOnWith.const_add : ∀
    {E : Type u} [AddCommGroup E] [Module ℝ E]
    {p : Seminorm ℝ E} {μ : ℝ} {Q : Set E} {f : E → ℝ}
    (_ : StrongConvexOnWith p μ Q f) (c : ℝ),
    StrongConvexOnWith p μ Q (fun x ↦ c + f x))

#check (_root_.EuclideanSpace.stdSimplexBarycenter :
  (n : ℕ+) → EuclideanSpace ℝ (Fin (n : ℕ)))

example (n : ℕ+) :
    EuclideanSpace.stdSimplexBarycenter n =
      (EuclideanSpace.equiv (Fin (n : ℕ)) ℝ).symm (stdSimplex.barycenter : Δ[n]) := rfl
