/-
Authors: Chenyi Li, Wanli Ma, Zichen Wang
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: optpku/ReasBook@f9674e6420188b5921fdbff7917aaf0e10cfa8a0:ReasBook/Books/OptimizationTheoryAndMethods_SunYuan_2006/README.md (Contributors).
-/

module

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.LinearAlgebra.Matrix.ToLin

noncomputable section

public section

namespace RestrictedBroydenAmbient

/-- Helper for Chapter05 Theorem 5.4.23: the ambient Euclidean state space `ℝ^n` used by the
restricted-Broyden local convergence package. -/
abbrev Point (n : ℕ) := EuclideanSpace ℝ (Fin n)

/-- Helper for Chapter05 Theorem 5.4.23: definitional expansion of
`RestrictedBroydenAmbient.Point`. -/
@[simp] theorem point_def (n : ℕ) :
    Point n = EuclideanSpace ℝ (Fin n) :=
  rfl

/-- Helper for Chapter05 Theorem 5.4.23: the ambient real `n × n` matrix space used by the
restricted-Broyden Hessian model. -/
abbrev MatrixN (n : ℕ) := Matrix (Fin n) (Fin n) ℝ

/-- Helper for Chapter05 Theorem 5.4.23: definitional expansion of
`RestrictedBroydenAmbient.MatrixN`. -/
@[simp] theorem matrixN_def (n : ℕ) :
    MatrixN n = Matrix (Fin n) (Fin n) ℝ :=
  rfl

end RestrictedBroydenAmbient
