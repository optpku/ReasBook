/-
Authors: Chenyi Li, Wanli Ma, Zichen Wang
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: optpku/ReasBook@f9674e6420188b5921fdbff7917aaf0e10cfa8a0:ReasBook/Books/OptimizationTheoryAndMethods_SunYuan_2006/README.md (Contributors).
-/

import Mathlib.LinearAlgebra.Matrix.PosDef
import ReasLib.Analysis.Matrix.PosDef
import Mathlib.Tactic.Recall

-- Semantic recall: `lean_leansearch` identified `Matrix.PosDef` and `Matrix.PosSemidef`
-- in `Mathlib.LinearAlgebra.Matrix.PosDef` as the canonical mathlib notions.

/- Canonical recall: for a symmetric real square matrix `A`, positive definiteness is expressed by
`A.PosDef`. -/
#check Matrix.PosDef

/- Canonical recall: for a symmetric real square matrix `A`, positive semidefiniteness is
expressed by `A.PosSemidef`. -/
#check Matrix.PosSemidef

namespace Matrix

variable {n : ℕ}

/-- Chapter01 Definition 1.2.8 (1): for a symmetric real square matrix `A`, negative definiteness
means that `-A` is positive definite. -/
abbrev NegDef (A : Matrix (Fin n) (Fin n) ℝ) : Prop :=
  (-A).PosDef

/-- Characterization of `Matrix.NegDef`. -/
@[simp] theorem negDef_iff {A : Matrix (Fin n) (Fin n) ℝ} :
    A.NegDef ↔ (-A).PosDef :=
  Iff.rfl

/-- Chapter01 Definition 1.2.8 (2): for a symmetric real square matrix `A`, negative
semidefiniteness means that `-A` is positive semidefinite. -/
abbrev NegSemidef (A : Matrix (Fin n) (Fin n) ℝ) : Prop :=
  (-A).PosSemidef

/-- Characterization of `Matrix.NegSemidef`. -/
@[simp] theorem negSemidef_iff {A : Matrix (Fin n) (Fin n) ℝ} :
    A.NegSemidef ↔ (-A).PosSemidef :=
  Iff.rfl

namespace NegDef

/-- A negative definite real matrix is symmetric. -/
theorem isSymm {A : Matrix (Fin n) (Fin n) ℝ} (hA : A.NegDef) : A.IsSymm := by
  rw [← Matrix.isSymm_neg_iff]
  simpa using hA.isHermitian

/-- A negative definite real matrix is negative semidefinite. -/
theorem negSemidef {A : Matrix (Fin n) (Fin n) ℝ} (hA : A.NegDef) : A.NegSemidef :=
  hA.posSemidef

end NegDef

namespace NegSemidef

/-- A negative semidefinite real matrix is symmetric. -/
theorem isSymm {A : Matrix (Fin n) (Fin n) ℝ} (hA : A.NegSemidef) : A.IsSymm := by
  rw [← Matrix.isSymm_neg_iff]
  simpa using hA.isHermitian

end NegSemidef

#check @_root_.Matrix.Indefinite

#check @_root_.Matrix.instDecidableIndefinite

recall _root_.Matrix.indefinite_iff {A : Matrix (Fin n) (Fin n) ℝ} :
    A.Indefinite ↔ A.IsSymm ∧ ¬ A.PosSemidef ∧ ¬ A.NegSemidef

namespace Indefinite

#check @_root_.Matrix.Indefinite.not_posDef

recall _root_.Matrix.Indefinite.not_negDef {A : Matrix (Fin n) (Fin n) ℝ} (hA : A.Indefinite) : ¬ A.NegDef

end Indefinite

end Matrix
