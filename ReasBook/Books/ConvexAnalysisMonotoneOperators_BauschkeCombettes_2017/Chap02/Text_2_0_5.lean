/-
Authors: Yifan Bai, Zichen Wang, Zaiwen Wen
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: optpku/ReasBook@27b1884b425e21534fa998f6ea571f578671cc34:ReasBook/Books/ConvexAnalysisMonotoneOperators_BauschkeCombettes_2017/README.md (Contributors).
-/

import Mathlib
import Mathlib.Tactic.Recall

universe u

/- Text 2.0.5: a family in a real Hilbert space is summable exactly when its finite partial sums
converge to some limit in the canonical mathlib sense; this is the definition of `Summable` via
the existence of a `HasSum` limit along the unconditional summation filter. -/
recall Summable

/- For a family of extended nonnegative reals, the infinite sum is the supremum of the sums over
finite subsets. -/
recall ENNReal.tsum_eq_iSup_sum {α : Type u} {f : α → ENNReal} :
    ∑' (a : α), f a = ⨆ s, ∑ a ∈ s, f a
