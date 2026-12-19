/-
Authors: Chenyi Li, Wanli Ma, Zichen Wang
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: optpku/ReasBook@f9674e6420188b5921fdbff7917aaf0e10cfa8a0:ReasBook/Books/OptimizationTheoryAndMethods_SunYuan_2006/README.md (Contributors).
-/

import Mathlib.LinearAlgebra.Matrix.PosDef
import ReasLib.Analysis.Matrix.PosDef

-- Semantic recall: `lean_leansearch` identified `Matrix.PosDef` and `Matrix.PosSemidef`
-- in `Mathlib.LinearAlgebra.Matrix.PosDef` as the canonical mathlib notions.

universe u v

/- Canonical recall: for a symmetric real square matrix `A`, positive definiteness is expressed by
`A.PosDef`. -/
#check (_root_.Matrix.PosDef :
  ∀ {ι : Type u} {R : Type v} [Ring R] [PartialOrder R] [StarRing R], Matrix ι ι R → Prop)

/- Canonical recall: for a symmetric real square matrix `A`, positive semidefiniteness is
expressed by `A.PosSemidef`. -/
#check (_root_.Matrix.PosSemidef :
  ∀ {ι : Type u} {R : Type v} [Ring R] [PartialOrder R] [StarRing R], Matrix ι ι R → Prop)

/- OptimizationTheoryAndMethods_SunYuan_2006:Chap01/Definition_1_2_8.lean
Chapter01 Definition 1.2.8 (1): for a symmetric real square matrix `A`, negative definiteness
means that `-A` is positive definite. -/
#check (_root_.negativeDefiniteMatrices : (n : ℕ) → Set (Matrix (Fin n) (Fin n) ℝ))

#check (_root_.mem_negativeDefiniteMatrices_iff :
  ∀ {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ), A ∈ negativeDefiniteMatrices n ↔ (-A).PosDef)

#check (_root_.Matrix.isSymm_of_mem_negativeDefiniteMatrices :
  ∀ {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ}, A ∈ negativeDefiniteMatrices n → A.IsSymm)

/- Chapter01 Definition 1.2.8 (2): for a symmetric real square matrix `A`, negative
semidefiniteness means that `-A` is positive semidefinite. -/
#check (_root_.negativeSemidefiniteMatrices : (n : ℕ) → Set (Matrix (Fin n) (Fin n) ℝ))

#check (_root_.mem_negativeSemidefiniteMatrices_iff :
  ∀ {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ), A ∈ negativeSemidefiniteMatrices n ↔ (-A).PosSemidef)

#check (_root_.Matrix.mem_negativeSemidefiniteMatrices_of_mem_negativeDefiniteMatrices :
  ∀ {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ},
    A ∈ negativeDefiniteMatrices n → A ∈ negativeSemidefiniteMatrices n)

#check (_root_.Matrix.isSymm_of_mem_negativeSemidefiniteMatrices :
  ∀ {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ}, A ∈ negativeSemidefiniteMatrices n → A.IsSymm)

/- Chapter01 Definition 1.2.8 (3): a symmetric real square matrix is indefinite if it is neither
positive semidefinite nor negative semidefinite. -/
#check (_root_.Matrix.Indefinite : ∀ {n : ℕ}, Matrix (Fin n) (Fin n) ℝ → Prop)

#check (_root_.Matrix.instDecidableIndefinite :
  ∀ {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ), Decidable A.Indefinite)

#check (_root_.Matrix.indefinite_iff :
  ∀ {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ},
    A.Indefinite ↔ A.IsSymm ∧ ¬ A.PosSemidef ∧ A ∉ negativeSemidefiniteMatrices n)

#check (_root_.Matrix.Indefinite.isSymm :
  ∀ {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ}, A.Indefinite → A.IsSymm)

#check (_root_.Matrix.Indefinite.not_posSemidef :
  ∀ {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ}, A.Indefinite → ¬ A.PosSemidef)

#check (_root_.Matrix.Indefinite.not_negSemidef :
  ∀ {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ}, A.Indefinite → A ∉ negativeSemidefiniteMatrices n)

#check (_root_.Matrix.Indefinite.not_posDef :
  ∀ {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ}, A.Indefinite → ¬ A.PosDef)

#check (_root_.Matrix.Indefinite.not_negDef :
  ∀ {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ}, A.Indefinite → A ∉ negativeDefiniteMatrices n)
