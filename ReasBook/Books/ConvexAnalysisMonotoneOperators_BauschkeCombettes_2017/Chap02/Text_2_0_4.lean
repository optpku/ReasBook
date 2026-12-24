/-
Authors: Yifan Bai, Zichen Wang, Zaiwen Wen
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: optpku/ReasBook@27b1884b425e21534fa998f6ea571f578671cc34:ReasBook/Books/ConvexAnalysisMonotoneOperators_BauschkeCombettes_2017/README.md (Contributors).
-/

import Mathlib

open TopologicalSpace

open scoped Topology

universe u

variable {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

-- Proof sketch: use `HilbertBasis.mk` for the converse direction and, conversely, identify the
-- range of a `HilbertBasis C ℝ E` with the given set `C`.
/-- Text 2.0.4: for a real Hilbert space, a subset is an orthonormal basis exactly when the
inclusion `C ↪ E` underlies a `HilbertBasis C ℝ E`, equivalently when the subset is orthonormal
and its algebraic span is dense. -/
theorem isOrthonormalBasis_iff [CompleteSpace E] (C : Set E) :
    (∃ b : HilbertBasis C ℝ E, ⇑b = ((↑) : C → E)) ↔
      Orthonormal ℝ ((↑) : C → E) ∧
        (Submodule.span ℝ C).topologicalClosure = ⊤ := by
  constructor
  · rintro ⟨b, hb⟩
    have horth := b.orthonormal
    have hdense := b.dense_span
    rw [hb] at horth hdense
    exact ⟨horth, by rwa [Subtype.range_coe] at hdense⟩
  · rintro ⟨horth, hdense⟩
    exact ⟨HilbertBasis.mk horth (by rw [Subtype.range_coe, hdense]), HilbertBasis.coe_mk _ _⟩

/-- Helper for Text 2.0.4: an orthonormal family in a separable space is countable, because the
balls of radius `1 / 2` around its members are disjoint. -/
private theorem countable_of_orthonormal [SeparableSpace E] {C : Set E}
    (hC : Orthonormal ℝ ((↑) : C → E)) : C.Countable := by
  have hdisjoint : Pairwise (Function.onFun Disjoint fun x : C ↦ Metric.ball (x : E) (1 / 2)) := by
    intro x y hxy
    refine Metric.ball_disjoint_ball ?_
    have hsq : ‖(x : E) - y‖ ^ 2 = 2 := by
      rw [norm_sub_sq_real, hC.1 x, hC.1 y, hC.2 hxy]
      norm_num
    rw [dist_eq_norm]
    nlinarith [norm_nonneg ((x : E) - y)]
  exact Set.countable_coe_iff.1 (hdisjoint.countable_of_isOpen_disjoint
    (fun _ ↦ Metric.isOpen_ball) fun x ↦ ⟨x, Metric.mem_ball_self (by norm_num)⟩)

-- Proof sketch: A countable orthonormal basis gives a countable dense subset, and conversely a
-- separable Hilbert space admits a countable orthonormal basis.
/-- `SeparableSpace` is the canonical mathlib formulation of admitting a countable orthonormal
basis, expressed via a countable subtype carrying a `HilbertBasis`. -/
theorem separableSpace_iff_exists_countable_orthonormal_basis [CompleteSpace E] :
    SeparableSpace E ↔
      ∃ C : Set E, C.Countable ∧ ∃ b : HilbertBasis C ℝ E, ⇑b = ((↑) : C → E) := by
  constructor
  · intro _
    obtain ⟨C, b, hb⟩ := exists_hilbertBasis ℝ E
    exact ⟨C, countable_of_orthonormal ((isOrthonormalBasis_iff C).1 ⟨b, hb⟩).1, b, hb⟩
  · rintro ⟨C, hC, hb⟩
    have hdense := ((isOrthonormalBasis_iff C).1 hb).2
    have hsep : IsSeparable ((Submodule.span ℝ C).topologicalClosure : Set E) :=
      (hC.isSeparable.span (R := ℝ)).closure
    rw [hdense] at hsep
    exact isSeparable_univ_iff.1 hsep
