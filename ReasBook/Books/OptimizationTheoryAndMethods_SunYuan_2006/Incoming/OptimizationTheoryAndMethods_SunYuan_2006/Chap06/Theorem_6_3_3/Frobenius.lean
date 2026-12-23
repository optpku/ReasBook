/-
Authors: Chenyi Li, Wanli Ma, Zichen Wang
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: optpku/ReasBook@f9674e6420188b5921fdbff7917aaf0e10cfa8a0:ReasBook/Books/OptimizationTheoryAndMethods_SunYuan_2006/README.md (Contributors).
-/

import Incoming.OptimizationTheoryAndMethods_SunYuan_2006.Compat
import SunYuanOptimizationTheoryMethods.Chapter06.Definition_6_3_1

import ReasLib.LinearAlgebra.ThirdOrderTensor

#check (_root_.ThirdOrderTensor.Flattened : ℕ → Type)
#check (_root_.ThirdOrderTensor.flatten :
  ∀ {n : ℕ}, _root_.ThirdOrderTensor n → _root_.ThirdOrderTensor.Flattened n)
#check (_root_.ThirdOrderTensor.fullFrobeniusNorm :
  ∀ {n : ℕ}, _root_.ThirdOrderTensor n → ℝ)

/- OptimizationTheoryAndMethods_SunYuan_2006:Chap06/Theorem_6_3_3/Frobenius.lean -/
#check (_root_.ThirdOrderTensor.fullFrobeniusNorm_eq_flatten_norm :
  ∀ {n : ℕ} (T : _root_.ThirdOrderTensor n),
    _root_.ThirdOrderTensor.fullFrobeniusNorm T = ‖_root_.ThirdOrderTensor.flatten T‖)
