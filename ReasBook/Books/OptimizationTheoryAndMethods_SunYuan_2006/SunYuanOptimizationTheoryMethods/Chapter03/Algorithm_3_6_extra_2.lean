/-
Authors: Chenyi Li, Wanli Ma, Zichen Wang
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: optpku/ReasBook@f9674e6420188b5921fdbff7917aaf0e10cfa8a0:ReasBook/Books/OptimizationTheoryAndMethods_SunYuan_2006/README.md (Contributors).
-/

import Mathlib.Analysis.Asymptotics.Lemmas
import Mathlib.Analysis.Calculus.FDeriv.Basic
import ReasLib.Optimization.InexactNewton

open Filter Asymptotics

section InexactNewtonMethod

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

-- Source/core/bridge triage:
-- * source-facing: `IsInexactNewtonSequence`
-- * core/canonical: `HasFDerivAt`, `fderiv`, and the ambient normed-space Newton equation
-- * bridge/view: accessor lemmas extracting the derivative, residual, and update data
--
-- Domain sampling:
-- * `Mathlib.Analysis.Calculus.FDeriv.Basic`: `HasFDerivAt.fderiv`
-- * `Chapter03/Theorem_3_2_2.lean`: `IsNewtonMethodSequence`
-- * `Chapter03/Algorithm_3_2_3.lean`: `NewtonMethodWithLineSearch`
--
-- The primitive Chapter 3.6 data are the four sequences `x`, `s`, `r`, and `ηSeq`. The
-- derivative, linear-system, residual-bound, and update conditions are logical constraints on
-- that data, so the source-facing owner is the sequence predicate rather than a wrapper
-- structure with duplicated fields.

#check @_root_.IsInexactNewtonSequence

#check @_root_.isInexactNewtonSequence_iff

namespace IsInexactNewtonSequence

#check @_root_.IsInexactNewtonSequence.spec

#check @_root_.IsInexactNewtonSequence.hasFDerivAt

#check @_root_.IsInexactNewtonSequence.linearSystem

#check @_root_.IsInexactNewtonSequence.residualBound

#check @_root_.IsInexactNewtonSequence.residual_isBigO

#check @_root_.IsInexactNewtonSequence.update

#check @_root_.IsInexactNewtonSequence.residual_eq

end IsInexactNewtonSequence

end InexactNewtonMethod
