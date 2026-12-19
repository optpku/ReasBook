/-
Authors: Chenyi Li, Wanli Ma, Zichen Wang
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: optpku/ReasBook@f9674e6420188b5921fdbff7917aaf0e10cfa8a0:ReasBook/Books/OptimizationTheoryAndMethods_SunYuan_2006/README.md (Contributors).
-/

import Mathlib
import ReasLib.Analysis.Matrix.RankOneUpdate

open Matrix

-- Semantic recall: `Matrix.IsHermitian.eigenvalues₀` is mathlib's ordered Hermitian eigenvalue API.

/- OptimizationTheoryAndMethods_SunYuan_2006:Chap01/Theorem_1_2_17.lean
Chapter01 Theorem 1.2.17 (1): if `0 < σ`, then each ordered eigenvalue of `A` is bounded above
by the corresponding ordered eigenvalue of `A + σ • Matrix.vecMulVec u u`. -/
#check (_root_.Matrix.IsHermitian.eigenvalues₀_le_rankOneUpdate_of_pos :
  ∀ {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ}
    (hA : A.IsHermitian) (u : Fin n → ℝ) {σ : ℝ},
    0 < σ → ∀ i : Fin n,
      hA.eigenvalues₀ (Fin.cast (Fintype.card_fin n).symm i) ≤
        (hA.add_smul_vecMulVec_self σ u).eigenvalues₀
          (Fin.cast (Fintype.card_fin n).symm i))

/- Chapter01 Theorem 1.2.17 (2): if `0 < σ`, then every nonterminal ordered eigenvalue of
`A + σ • Matrix.vecMulVec u u` is bounded above by the preceding ordered eigenvalue of `A`. -/
#check (_root_.Matrix.IsHermitian.rankOneUpdate_eigenvalues₀_succ_le_of_pos :
  ∀ {n : ℕ} {A : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ}
    (hA : A.IsHermitian) (u : Fin (n + 1) → ℝ) {σ : ℝ},
    0 < σ → ∀ i : Fin n,
      (hA.add_smul_vecMulVec_self σ u).eigenvalues₀
          (Fin.cast (Fintype.card_fin (n + 1)).symm i.succ) ≤
        hA.eigenvalues₀
          (Fin.cast (Fintype.card_fin (n + 1)).symm (Fin.castSucc i)))

/- Chapter01 Theorem 1.2.17 (3): if `σ < 0`, then each ordered eigenvalue of
`A + σ • Matrix.vecMulVec u u` is bounded above by the corresponding ordered eigenvalue of `A`. -/
#check (_root_.Matrix.IsHermitian.rankOneUpdate_eigenvalues₀_le_of_neg :
  ∀ {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ}
    (hA : A.IsHermitian) (u : Fin n → ℝ) {σ : ℝ},
    σ < 0 → ∀ i : Fin n,
      (hA.add_smul_vecMulVec_self σ u).eigenvalues₀
          (Fin.cast (Fintype.card_fin n).symm i) ≤
        hA.eigenvalues₀ (Fin.cast (Fintype.card_fin n).symm i))

/- Chapter01 Theorem 1.2.17 (4): if `σ < 0`, then every nonterminal ordered eigenvalue of `A` is
bounded above by the preceding ordered eigenvalue of `A + σ • Matrix.vecMulVec u u`. -/
#check (_root_.Matrix.IsHermitian.eigenvalues₀_succ_le_rankOneUpdate_of_neg :
  ∀ {n : ℕ} {A : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ}
    (hA : A.IsHermitian) (u : Fin (n + 1) → ℝ) {σ : ℝ},
    σ < 0 → ∀ i : Fin n,
      hA.eigenvalues₀
          (Fin.cast (Fintype.card_fin (n + 1)).symm i.succ) ≤
        (hA.add_smul_vecMulVec_self σ u).eigenvalues₀
          (Fin.cast (Fintype.card_fin (n + 1)).symm (Fin.castSucc i)))

#check (_root_.Matrix.IsHermitian.add_smul_vecMulVec_self :
  ∀ {n : Type*} [Finite n] {A : Matrix n n ℝ}, A.IsHermitian →
    ∀ (σ : ℝ) (u : n → ℝ), (A + σ • Matrix.vecMulVec u u).IsHermitian)
