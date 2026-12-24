/-
Authors: Yifan Bai, Zichen Wang, Zaiwen Wen
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: optpku/ReasBook@27b1884b425e21534fa998f6ea571f578671cc34:ReasBook/Books/ConvexAnalysisMonotoneOperators_BauschkeCombettes_2017/README.md (Contributors).
-/

import Mathlib
import Mathlib.Tactic.Recall

/- Text 1.0.59: if `C` is a closed subset of a topological space `X`, then `C` is sequentially
closed; equivalently, every sequence in `C` converging to `x` has limit `x ∈ C`. -/
recall IsClosed.isSeqClosed
