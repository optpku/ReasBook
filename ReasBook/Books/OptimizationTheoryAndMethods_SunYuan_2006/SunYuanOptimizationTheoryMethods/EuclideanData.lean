/-
Authors: Chenyi Li, Wanli Ma, Zichen Wang
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: optpku/ReasBook@f9674e6420188b5921fdbff7917aaf0e10cfa8a0:ReasBook/Books/OptimizationTheoryAndMethods_SunYuan_2006/README.md (Contributors).
-/

module

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Data.Matrix.Basic

@[expose] public section

/-- A finite-dimensional Euclidean point. -/
abbrev Point (n : ℕ) := EuclideanSpace ℝ (Fin n)

/-- A real square matrix on the coordinate indices. -/
abbrev MatrixN (n : ℕ) := Matrix (Fin n) (Fin n) ℝ

/-- A real Jacobian with the number of rows specified before the number of columns. -/
abbrev JacobianMatrix (m n : ℕ) := Matrix (Fin m) (Fin n) ℝ
