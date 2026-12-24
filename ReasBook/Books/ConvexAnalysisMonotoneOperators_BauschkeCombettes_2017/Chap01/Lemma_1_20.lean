/-
Authors: Yifan Bai, Zichen Wang, Zaiwen Wen
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: optpku/ReasBook@27b1884b425e21534fa998f6ea571f578671cc34:ReasBook/Books/ConvexAnalysisMonotoneOperators_BauschkeCombettes_2017/README.md (Contributors).
-/

import Mathlib

universe u v

/-- Lemma 1.20: if `X` and `Y` are Hausdorff spaces, `T : X → Y` is continuous, and `C ⊆ X` is
compact, then `T(C)` is compact. This is the textbook Hausdorff-space specialization of the
canonical theorem `IsCompact.image`. -/
theorem lemma_1_20
    {X : Type u} {Y : Type v} [TopologicalSpace X] [TopologicalSpace Y] [T2Space X] [T2Space Y]
    {C : Set X} {T : X → Y} (hC : IsCompact C) (hT : Continuous T) :
    IsCompact (T '' C) :=
  hC.image hT
