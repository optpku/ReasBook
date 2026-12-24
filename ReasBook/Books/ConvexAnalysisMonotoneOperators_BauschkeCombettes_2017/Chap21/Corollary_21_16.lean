/-
Authors: Yifan Bai, Zichen Wang, Zaiwen Wen
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: optpku/ReasBook@27b1884b425e21534fa998f6ea571f578671cc34:ReasBook/Books/ConvexAnalysisMonotoneOperators_BauschkeCombettes_2017/README.md (Contributors).
-/

import Mathlib
import Mathlib.Tactic.Recall
import ConvexAnalysisMonotoneOperators_BauschkeCombettes_2017.Chap03.Remark_3_11_1
import ConvexAnalysisMonotoneOperators_BauschkeCombettes_2017.Chap20.Example_20_33
import ConvexAnalysisMonotoneOperators_BauschkeCombettes_2017.Chap21.Corollary_21_14

open scoped InnerProductSpace

universe u

variable {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [FiniteDimensional ℝ H]

/- Corollary 21.16 (1): the closure statement is already the Chapter 3 owner theorem
`isClosed_of_isChebyshev`. -/
recall isClosed_of_isChebyshev

/-- Corollary 21.16 (2): in a finite-dimensional real Hilbert space, every Chebyshev set is
convex. -/
theorem convex_of_isChebyshev_finiteDimensional {C : Set H} (hC : IsChebyshev C) :
    Convex ℝ C := by
  have hmax : Maximal SetValuedOperator.IsMonotone (P[C]) :=
    setValuedProjector_isMaximallyMonotone_of_isChebyshev hC
  have hrange : (P[C]).range = C := by
    ext y
    rw [SetValuedOperator.mem_range_iff]
    constructor
    · rintro ⟨x, hy⟩
      exact (mem_setValuedProjector_iff.mp hy).1
    · intro hy
      refine ⟨y, mem_setValuedProjector_iff.mpr ?_⟩
      refine ⟨hy, ?_⟩
      simpa using (Metric.infDist_zero_of_mem_closure (subset_closure hy)).symm
  have hconv : Convex ℝ (closure (P[C]).range) :=
    SetValuedOperator.convex_closure_range_of_maximal (P[C]) hmax
  simpa [hrange, (isClosed_of_isChebyshev hC).closure_eq] using hconv
