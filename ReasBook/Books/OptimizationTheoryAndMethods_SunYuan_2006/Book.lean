/-
Authors: Chenyi Li, Wanli Ma, Zichen Wang
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: optpku/ReasBook@f9674e6420188b5921fdbff7917aaf0e10cfa8a0:ReasBook/Books/OptimizationTheoryAndMethods_SunYuan_2006/README.md (Contributors).
-/

import OptimizationTheoryAndMethods_SunYuan_2006.Chap01
import OptimizationTheoryAndMethods_SunYuan_2006.Chap02
import OptimizationTheoryAndMethods_SunYuan_2006.Chap03
import OptimizationTheoryAndMethods_SunYuan_2006.Chap04
import OptimizationTheoryAndMethods_SunYuan_2006.Chap05
import OptimizationTheoryAndMethods_SunYuan_2006.Chap06
import OptimizationTheoryAndMethods_SunYuan_2006.Chap07
import OptimizationTheoryAndMethods_SunYuan_2006.Chap08
import OptimizationTheoryAndMethods_SunYuan_2006.Chap09
import OptimizationTheoryAndMethods_SunYuan_2006.Chap10
import OptimizationTheoryAndMethods_SunYuan_2006.Chap11
import OptimizationTheoryAndMethods_SunYuan_2006.Chap12
import OptimizationTheoryAndMethods_SunYuan_2006.Chap13
import OptimizationTheoryAndMethods_SunYuan_2006.Chap14

/-!
# Optimization Theory and Methods: Nonlinear Programming

This package covers Chapters 1–14 and includes the independent development and 24 appendix problems. The two developments share 661 indexed items. Some source statements required corrected hypotheses or counterexamples.

[Full Lean imports](https://github.com/optpku/ReasBook/blob/v4.32.0/ReasBook/Books/OptimizationTheoryAndMethods_SunYuan_2006/Proofs.lean) · [Proof audit](https://github.com/optpku/ReasBook/blob/v4.32.0/ReasBook/Books/OptimizationTheoryAndMethods_SunYuan_2006/audit.csv) · [Build instructions](https://github.com/optpku/ReasBook/blob/v4.32.0/ReasBook/Books/OptimizationTheoryAndMethods_SunYuan_2006/README.md)

## Chapter sources

* Chapter 1 · [Indexed modules](https://github.com/optpku/ReasBook/tree/v4.32.0/ReasBook/Books/OptimizationTheoryAndMethods_SunYuan_2006/Incoming/OptimizationTheoryAndMethods_SunYuan_2006/Chap01) · [Independent proofs](https://github.com/optpku/ReasBook/tree/v4.32.0/ReasBook/Books/OptimizationTheoryAndMethods_SunYuan_2006/SunYuanOptimizationTheoryMethods/Chapter01)
* Chapter 2 · [Indexed modules](https://github.com/optpku/ReasBook/tree/v4.32.0/ReasBook/Books/OptimizationTheoryAndMethods_SunYuan_2006/Incoming/OptimizationTheoryAndMethods_SunYuan_2006/Chap02) · [Independent proofs](https://github.com/optpku/ReasBook/tree/v4.32.0/ReasBook/Books/OptimizationTheoryAndMethods_SunYuan_2006/SunYuanOptimizationTheoryMethods/Chapter02)
* Chapter 3 · [Indexed modules](https://github.com/optpku/ReasBook/tree/v4.32.0/ReasBook/Books/OptimizationTheoryAndMethods_SunYuan_2006/Incoming/OptimizationTheoryAndMethods_SunYuan_2006/Chap03) · [Independent proofs](https://github.com/optpku/ReasBook/tree/v4.32.0/ReasBook/Books/OptimizationTheoryAndMethods_SunYuan_2006/SunYuanOptimizationTheoryMethods/Chapter03)
* Chapter 4 · [Indexed modules](https://github.com/optpku/ReasBook/tree/v4.32.0/ReasBook/Books/OptimizationTheoryAndMethods_SunYuan_2006/Incoming/OptimizationTheoryAndMethods_SunYuan_2006/Chap04) · [Independent proofs](https://github.com/optpku/ReasBook/tree/v4.32.0/ReasBook/Books/OptimizationTheoryAndMethods_SunYuan_2006/SunYuanOptimizationTheoryMethods/Chapter04)
* Chapter 5 · [Indexed modules](https://github.com/optpku/ReasBook/tree/v4.32.0/ReasBook/Books/OptimizationTheoryAndMethods_SunYuan_2006/Incoming/OptimizationTheoryAndMethods_SunYuan_2006/Chap05) · [Independent proofs](https://github.com/optpku/ReasBook/tree/v4.32.0/ReasBook/Books/OptimizationTheoryAndMethods_SunYuan_2006/SunYuanOptimizationTheoryMethods/Chapter05)
* Chapter 6 · [Indexed modules](https://github.com/optpku/ReasBook/tree/v4.32.0/ReasBook/Books/OptimizationTheoryAndMethods_SunYuan_2006/Incoming/OptimizationTheoryAndMethods_SunYuan_2006/Chap06) · [Independent proofs](https://github.com/optpku/ReasBook/tree/v4.32.0/ReasBook/Books/OptimizationTheoryAndMethods_SunYuan_2006/SunYuanOptimizationTheoryMethods/Chapter06)
* Chapter 7 · [Indexed modules](https://github.com/optpku/ReasBook/tree/v4.32.0/ReasBook/Books/OptimizationTheoryAndMethods_SunYuan_2006/Incoming/OptimizationTheoryAndMethods_SunYuan_2006/Chap07) · [Independent proofs](https://github.com/optpku/ReasBook/tree/v4.32.0/ReasBook/Books/OptimizationTheoryAndMethods_SunYuan_2006/SunYuanOptimizationTheoryMethods/Chapter07)
* Chapter 8 · [Indexed modules](https://github.com/optpku/ReasBook/tree/v4.32.0/ReasBook/Books/OptimizationTheoryAndMethods_SunYuan_2006/Incoming/OptimizationTheoryAndMethods_SunYuan_2006/Chap08) · [Independent proofs](https://github.com/optpku/ReasBook/tree/v4.32.0/ReasBook/Books/OptimizationTheoryAndMethods_SunYuan_2006/SunYuanOptimizationTheoryMethods/Chapter08)
* Chapter 9 · [Indexed modules](https://github.com/optpku/ReasBook/tree/v4.32.0/ReasBook/Books/OptimizationTheoryAndMethods_SunYuan_2006/Incoming/OptimizationTheoryAndMethods_SunYuan_2006/Chap09) · [Independent proofs](https://github.com/optpku/ReasBook/tree/v4.32.0/ReasBook/Books/OptimizationTheoryAndMethods_SunYuan_2006/SunYuanOptimizationTheoryMethods/Chapter09)
* Chapter 10 · [Indexed modules](https://github.com/optpku/ReasBook/tree/v4.32.0/ReasBook/Books/OptimizationTheoryAndMethods_SunYuan_2006/Incoming/OptimizationTheoryAndMethods_SunYuan_2006/Chap10) · [Independent proofs](https://github.com/optpku/ReasBook/tree/v4.32.0/ReasBook/Books/OptimizationTheoryAndMethods_SunYuan_2006/SunYuanOptimizationTheoryMethods/Chapter10)
* Chapter 11 · [Indexed modules](https://github.com/optpku/ReasBook/tree/v4.32.0/ReasBook/Books/OptimizationTheoryAndMethods_SunYuan_2006/Incoming/OptimizationTheoryAndMethods_SunYuan_2006/Chap11) · [Independent proofs](https://github.com/optpku/ReasBook/tree/v4.32.0/ReasBook/Books/OptimizationTheoryAndMethods_SunYuan_2006/SunYuanOptimizationTheoryMethods/Chapter11)
* Chapter 12 · [Indexed modules](https://github.com/optpku/ReasBook/tree/v4.32.0/ReasBook/Books/OptimizationTheoryAndMethods_SunYuan_2006/Incoming/OptimizationTheoryAndMethods_SunYuan_2006/Chap12) · [Independent proofs](https://github.com/optpku/ReasBook/tree/v4.32.0/ReasBook/Books/OptimizationTheoryAndMethods_SunYuan_2006/SunYuanOptimizationTheoryMethods/Chapter12)
* Chapter 13 · [Indexed modules](https://github.com/optpku/ReasBook/tree/v4.32.0/ReasBook/Books/OptimizationTheoryAndMethods_SunYuan_2006/Incoming/OptimizationTheoryAndMethods_SunYuan_2006/Chap13) · [Independent proofs](https://github.com/optpku/ReasBook/tree/v4.32.0/ReasBook/Books/OptimizationTheoryAndMethods_SunYuan_2006/SunYuanOptimizationTheoryMethods/Chapter13)
* Chapter 14 · [Indexed modules](https://github.com/optpku/ReasBook/tree/v4.32.0/ReasBook/Books/OptimizationTheoryAndMethods_SunYuan_2006/Incoming/OptimizationTheoryAndMethods_SunYuan_2006/Chap14) · [Independent proofs](https://github.com/optpku/ReasBook/tree/v4.32.0/ReasBook/Books/OptimizationTheoryAndMethods_SunYuan_2006/SunYuanOptimizationTheoryMethods/Chapter14)
* [Appendix](https://github.com/optpku/ReasBook/tree/v4.32.0/ReasBook/Books/OptimizationTheoryAndMethods_SunYuan_2006/SunYuanOptimizationTheoryMethods/Appendix)

## Using the proofs

In the standalone package for this book, use `import OptimizationTheoryAndMethods_SunYuan_2006.Proofs`.
-/
