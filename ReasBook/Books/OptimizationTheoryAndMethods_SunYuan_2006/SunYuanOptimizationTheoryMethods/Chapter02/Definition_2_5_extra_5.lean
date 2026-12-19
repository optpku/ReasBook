/-
Authors: Chenyi Li, Wanli Ma, Zichen Wang
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: optpku/ReasBook@f9674e6420188b5921fdbff7917aaf0e10cfa8a0:ReasBook/Books/OptimizationTheoryAndMethods_SunYuan_2006/README.md (Contributors).
-/

import Mathlib.Data.Finset.Max
import Mathlib.Data.Real.Basic
import Mathlib.Order.Interval.Finset.Nat
import ReasLib.Optimization.LineSearch.NonmonotoneArmijo

section

variable {E : Type*}

-- Source/core/bridge triage:
-- * source-facing: the bounded recent-index window and the corresponding nonmonotone Armijo
--   reference value formed from the recent objective values;
-- * core/canonical: `Finset.Icc` for the window indices and `Finset.sup'` for the finite
--   maximum;
-- * bridge/view: the membership and unfolding lemmas exposing the explicit bounded-window
--   formula from the source text.

#check @_root_.nonmonotoneArmijoWindow

#check @_root_.mem_nonmonotoneArmijoWindow

#check @_root_.nonmonotoneArmijoWindow_nonempty

#check @_root_.nonmonotoneArmijoReferenceValue

#check @_root_.nonmonotoneArmijoReferenceValue_eq

end
