/-
Authors: Chenyi Li, Wanli Ma, Zichen Wang
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: optpku/ReasBook@f9674e6420188b5921fdbff7917aaf0e10cfa8a0:ReasBook/Books/OptimizationTheoryAndMethods_SunYuan_2006/README.md (Contributors).
-/

import ReasLib.Optimization.LineSearch.Benchmark

open Set

/- The pointwise negative of the maximization objective is the profile used by
the chapter's minimization-oriented one-dimensional line-search methods. -/

#check (_root_.LineSearch.sinPowTanExp : ℝ → ℝ)
#check (_root_.LineSearch.negSinPowTanExp : ℝ → ℝ)
#check (_root_.LineSearch.sinPowTanExp_zero : LineSearch.sinPowTanExp 0 = 0)
#check (_root_.LineSearch.negSinPowTanExp_zero : LineSearch.negSinPowTanExp 0 = 0)
#check (_root_.LineSearch.continuousOn_sinPowTanExp :
    ContinuousOn LineSearch.sinPowTanExp (Icc (0 : ℝ) 1))
#check (_root_.LineSearch.continuousOn_negSinPowTanExp :
    ContinuousOn LineSearch.negSinPowTanExp (Icc (0 : ℝ) 1))

/- OptimizationTheoryAndMethods_SunYuan_2006:Chap02/Exercise_2_1.lean
The objective attains its maximum on the closed unit interval. -/
#check (_root_.LineSearch.exists_isMaxOn_sinPowTanExp :
    ∃ x ∈ Icc (0 : ℝ) 1, IsMaxOn LineSearch.sinPowTanExp (Icc (0 : ℝ) 1) x)

#check (_root_.LineSearch.isMaxOn_sinPowTanExp_iff_isMinOn_negSinPowTanExp :
    ∀ {x : ℝ}, IsMaxOn LineSearch.sinPowTanExp (Icc (0 : ℝ) 1) x ↔
      IsMinOn LineSearch.negSinPowTanExp (Icc (0 : ℝ) 1) x)
#check (_root_.LineSearch.exists_isMinOn_negSinPowTanExp :
    ∃ x ∈ Icc (0 : ℝ) 1, IsMinOn LineSearch.negSinPowTanExp (Icc (0 : ℝ) 1) x)
