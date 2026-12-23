/-
Authors: Yifan Bai, Zichen Wang, Zaiwen Wen
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: optpku/ReasBook@4885723414c12d37f87f501b8d8b3115b62742f8:README.md (formalization Contributors column).
-/

import Mathlib
import Incoming.ConvexAnalysisMonotoneOperators_BauschkeCombettes_2017.Chap03.Definition_3_8
import ReasLib.Analysis.InnerProductSpace.Chebyshev

universe u

/- ConvexAnalysisMonotoneOperators_BauschkeCombettes_2017:Chap03/Theorem_3_16_1.lean
Theorem 3.16.1. Every nonempty closed convex subset of a real Hilbert space is a Chebyshev
set, equivalently each ambient point has a unique nearest point in the set. -/
#check (_root_.isChebyshev_of_nonempty_isClosed_convex :
  ∀ {𝓗 : Type u} [NormedAddCommGroup 𝓗] [InnerProductSpace ℝ 𝓗] [CompleteSpace 𝓗]
    {C : Set 𝓗}, C.Nonempty → IsClosed C → Convex ℝ C → IsChebyshev C)

/- Pointwise form: every ambient point has a unique best approximation in the set. -/
#check (_root_.isChebyshev_of_nonempty_isClosed_convex :
  ∀ {𝓗 : Type u} [NormedAddCommGroup 𝓗] [InnerProductSpace ℝ 𝓗] [CompleteSpace 𝓗]
    {C : Set 𝓗}, C.Nonempty → IsClosed C → Convex ℝ C →
      ∀ x : 𝓗, ∃! p : 𝓗, IsBestApproximation x C p)
