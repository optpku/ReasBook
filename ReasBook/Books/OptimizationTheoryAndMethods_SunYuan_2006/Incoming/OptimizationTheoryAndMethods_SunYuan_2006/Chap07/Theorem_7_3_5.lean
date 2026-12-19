/-
Authors: Chenyi Li, Wanli Ma, Zichen Wang
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: optpku/ReasBook@f9674e6420188b5921fdbff7917aaf0e10cfa8a0:ReasBook/Books/OptimizationTheoryAndMethods_SunYuan_2006/README.md (Contributors).
-/

module

public import Incoming.OptimizationTheoryAndMethods_SunYuan_2006.Compat
public import Mathlib
public import ReasLib.Analysis.Matrix.RegularizedGram
public import ReasLib.Analysis.Matrix.ConditionNumber

#check (_root_.Matrix.diagonallyRegularizedNormalExtendedConditionNumber :
  ∀ {m n : ℕ}, Matrix (Fin m) (Fin n) ℝ → 0 < n → Set.Ioi (0 : ℝ) → WithTop ℝ)

/- OptimizationTheoryAndMethods_SunYuan_2006:Chap07/Theorem_7_3_5.lean
Chapter07 Theorem 7.3.5: for `(7.3.27)` with the source damping matrix
`D(x) = diag (diag (J(x)ᵀ * J(x)))`, the spectral condition number of
`J(x)ᵀ * J(x) + μ • D(x)` is a non-increasing function of `μ` for positive damping
parameters `μ`; in the singular case, this source-facing condition-number owner takes value
`⊤`, so no separate positive-definiteness witness is exposed in the theorem statement. -/
#check (_root_.Matrix.diagonallyRegularizedNormalExtendedConditionNumber_antitone :
  ∀ {m n : ℕ} (J : Matrix (Fin m) (Fin n) ℝ) (hn : 0 < n),
    Antitone (Matrix.diagonallyRegularizedNormalExtendedConditionNumber J hn))
