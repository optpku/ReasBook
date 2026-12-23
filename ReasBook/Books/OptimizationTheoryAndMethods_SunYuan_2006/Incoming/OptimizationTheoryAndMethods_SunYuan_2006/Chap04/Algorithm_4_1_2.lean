/-
Authors: Chenyi Li, Wanli Ma, Zichen Wang
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: optpku/ReasBook@f9674e6420188b5921fdbff7917aaf0e10cfa8a0:ReasBook/Books/OptimizationTheoryAndMethods_SunYuan_2006/README.md (Contributors).
-/

import Incoming.OptimizationTheoryAndMethods_SunYuan_2006.Compat
import SunYuanOptimizationTheoryMethods.Chapter02.Definition_2_2_extra_1
import SunYuanOptimizationTheoryMethods.Chapter04.Definition_4_1_1
import Mathlib.Analysis.Calculus.Gradient.Basic
import Mathlib.Analysis.InnerProductSpace.PiL2
import ReasLib.Optimization.Algorithms.ConjugateDirection

-- Semantic recall: `lean_leansearch` surfaced the canonical `HasGradientAt` and `IsMinOn`
-- APIs, but no dedicated mathlib owner for the general conjugate direction method itself.
-- Following nearby repository precedent, this file records one concrete run of the algorithm.

open Matrix

/- The ambient Euclidean space `ℝ^n` for conjugate direction methods. -/
section

variable (n : ℕ)

#check (_root_.EuclideanSpace ℝ (Fin n) : Type)

end

/- A source-facing record for Chapter04 Algorithm 4.1.2 on `ℝ^n` consists
of a tolerance `ε > 0`, an initial point `x₀`, iterates `x k`,
explicit gradient data `g k`, search directions `d k`, step sizes `α k`,
and a fixed matrix `G`. The initialization satisfies `x 0 = x₀`, `g 0`
is a gradient of `f` at `x 0`, and the initial direction is descent:
`(d 0)ᵀ g 0 < 0`. At every index `k`, `g k` is a gradient of `f` at `x k`;
at every nonterminal index with `ε < ‖g k‖`, `α k` is a source-facing exact
line-search step on the nonnegative ray from `x k` along `d k`, the next iterate
is `x (k + 1) = x k + α k • d k`, and the next direction satisfies the
`G`-conjugacy relations `(d (k + 1))ᵀ G (d j) = 0` for all `j ≤ k` and is
nonzero. -/
#check (_root_.ConjugateDirection.Run :
  ∀ (n : ℕ), (EuclideanSpace ℝ (Fin n) → ℝ) → Type)

#check (_root_.ConjugateDirection.Run.iterates :
  ∀ {n : ℕ} {f : EuclideanSpace ℝ (Fin n) → ℝ},
    ConjugateDirection.Run n f → ℕ → EuclideanSpace ℝ (Fin n))

#check (_root_.ConjugateDirection.Run.direction_zero_ne :
  ∀ {n : ℕ}
    {f : EuclideanSpace ℝ (Fin n) → ℝ}
    (A : ConjugateDirection.Run n f),
    A.d 0 ≠ 0)

#check (_root_.ConjugateDirection.Run.terminatedAt :
  ∀ {n : ℕ} {f : EuclideanSpace ℝ (Fin n) → ℝ},
    ConjugateDirection.Run n f → ℕ → Prop)

#check (_root_.ConjugateDirection.Run.terminatedAt_iff :
  ∀ {n : ℕ}
    {f : EuclideanSpace ℝ (Fin n) → ℝ}
    (A : ConjugateDirection.Run n f) (k : ℕ),
    A.terminatedAt k ↔ ‖A.g k‖ ≤ A.ε)

#check (_root_.ConjugateDirection.Run.dotProduct_mulVec_comm :
  ∀ {n : ℕ}
    {f : EuclideanSpace ℝ (Fin n) → ℝ}
    (A : ConjugateDirection.Run n f) [Fact A.G.PosDef]
    (u v : EuclideanSpace ℝ (Fin n)),
    dotProduct u.ofLp (A.G.mulVec v.ofLp) = dotProduct v.ofLp (A.G.mulVec u.ofLp))

#check (_root_.ConjugateDirection.Run.isConjugateFamily_prefix :
  ∀ {n : ℕ}
    {f : EuclideanSpace ℝ (Fin n) → ℝ}
    (A : ConjugateDirection.Run n f) [Fact A.G.PosDef] {m : ℕ},
    (∀ j : ℕ, j + 1 < m → A.ε < ‖A.g j‖) →
    A.G.IsConjugateFamily (fun i : Fin m ↦ (A.d i).ofLp))

/- OptimizationTheoryAndMethods_SunYuan_2006:Chap04/Algorithm_4_1_2.lean
Chapter04 Algorithm 4.1.2: a nonterminal step uses exact line search, the iterate update, and a
nonzero `G`-conjugate next direction. -/
#check (_root_.ConjugateDirection.Run.nonterminalStep :
  ∀ {n : ℕ}
    {f : EuclideanSpace ℝ (Fin n) → ℝ}
    (A : ConjugateDirection.Run n f) {k : ℕ},
    A.ε < ‖A.g k‖ →
    IsExactLineSearchStepOnNonnegativeRay f (A.x k) (A.d k) (A.α k) ∧
      A.x (k + 1) = A.x k + A.α k • A.d k ∧
      A.d (k + 1) ≠ 0 ∧
      ∀ j : ℕ, j ≤ k →
        dotProduct (A.d (k + 1)).ofLp (A.G.mulVec (A.d j).ofLp) = 0)
