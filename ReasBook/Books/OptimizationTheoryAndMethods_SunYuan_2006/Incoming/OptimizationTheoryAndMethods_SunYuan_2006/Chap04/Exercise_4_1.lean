/-
Authors: Chenyi Li, Wanli Ma, Zichen Wang
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: optpku/ReasBook@f9674e6420188b5921fdbff7917aaf0e10cfa8a0:ReasBook/Books/OptimizationTheoryAndMethods_SunYuan_2006/README.md (Contributors).
-/

import Incoming.OptimizationTheoryAndMethods_SunYuan_2006.Compat
import SunYuanOptimizationTheoryMethods.Chapter04.Definition_4_1_1
import ReasLib.LinearAlgebra.Matrix.GramSchmidt

open scoped BigOperators

/- OptimizationTheoryAndMethods_SunYuan_2006:Chap04/Exercise_4_1.lean
For a symmetric positive definite real matrix `G` and a linearly independent input family
`p`, the matrix-weighted Gram–Schmidt directions are `G`-conjugate. In one-based indices,
`d₁ = p₁` and `d_{k+1} = p_{k+1} - ∑_{i=1}^k ((p_{k+1}ᵀ G d_i) / (d_iᵀ G d_i)) • d_i`. -/
#check (_root_.Matrix.isConjugateFamily_weightedGramSchmidt :
  ∀ {n : ℕ} (G : Matrix (Fin n) (Fin n) ℝ) (hG : G.PosDef)
    (p : Fin n → Fin n → ℝ) (hp : LinearIndependent ℝ p),
    G.IsConjugateFamily (Matrix.weightedGramSchmidt G p))

#check (_root_.Matrix.weightedGramSchmidt :
  ∀ {n : ℕ}, Matrix (Fin n) (Fin n) ℝ → (Fin n → Fin n → ℝ) → Fin n → Fin n → ℝ)

#check (_root_.Matrix.weightedGramSchmidt_zero :
  ∀ {n : ℕ} (G : Matrix (Fin n) (Fin n) ℝ) (p : Fin n → Fin n → ℝ) (hn : 0 < n),
    Matrix.weightedGramSchmidt G p ⟨0, hn⟩ = p ⟨0, hn⟩)

#check (_root_.Matrix.weightedGramSchmidt_succ :
  ∀ {n : ℕ} (G : Matrix (Fin n) (Fin n) ℝ) (p : Fin n → Fin n → ℝ)
    {k : ℕ} (hk : k + 1 < n),
    Matrix.weightedGramSchmidt G p ⟨k + 1, hk⟩ =
      let d := Matrix.weightedGramSchmidt G p
      let dPrev : Fin (k + 1) → Fin n → ℝ := fun i ↦ d ⟨i, Nat.lt_trans i.2 hk⟩
      let B := G.toBilin'
      let pk : Fin n → ℝ := p ⟨k + 1, hk⟩
      pk - ∑ i : Fin (k + 1), ((B pk (dPrev i)) / (B (dPrev i) (dPrev i))) • dPrev i)
