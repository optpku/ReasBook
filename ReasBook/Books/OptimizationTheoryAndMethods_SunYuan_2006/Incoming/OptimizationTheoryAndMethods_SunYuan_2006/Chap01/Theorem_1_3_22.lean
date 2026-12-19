/-
Authors: Chenyi Li, Wanli Ma, Zichen Wang
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: optpku/ReasBook@f9674e6420188b5921fdbff7917aaf0e10cfa8a0:ReasBook/Books/OptimizationTheoryAndMethods_SunYuan_2006/README.md (Contributors).
-/

import SunYuanOptimizationTheoryMethods.Chapter01.Theorem_1_3_22

noncomputable section

abbrev sunYuanExtendByZero {m : ℕ} (s : Finset (Fin m)) (g : s → ℝ) : Fin m → ℝ :=
  extendByZero s g

alias rowSubsetMap_eq_matrixTransposeCoordMap_sunYuanExtendByZero :=
  rowSubsetMap_eq_matrixTransposeCoordMap_extendByZero

alias sunYuanPolarCone_closure_eq := nonpositivePolar_closure_eq
