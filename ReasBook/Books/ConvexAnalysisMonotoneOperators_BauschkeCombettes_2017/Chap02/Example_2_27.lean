/-
Authors: Yifan Bai, Zichen Wang, Zaiwen Wen
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: optpku/ReasBook@27b1884b425e21534fa998f6ea571f578671cc34:ReasBook/Books/ConvexAnalysisMonotoneOperators_BauschkeCombettes_2017/README.md (Contributors).
-/

import Mathlib

universe u

variable {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

/-- Example 2.27: an infinite-dimensional real Hilbert space admits a discontinuous real linear
functional. -/
-- Proof sketch: choose a sequence of distinct vectors `b (e n)` in a Hamel basis `b`, and let the
-- linear functional take the value `n * ‖b (e n)‖` at `b (e n)`. It is not bounded.
theorem exists_discontinuous_linear_form
    (hH : ¬ FiniteDimensional ℝ H) :
    ∃ f : H →ₗ[ℝ] ℝ, ¬ Continuous f := by
  let b := Module.Basis.ofVectorSpace ℝ H
  haveI : Infinite (Module.Basis.ofVectorSpaceIndex ℝ H) := by
    refine not_finite_iff_infinite.1 fun _ ↦ hH ?_
    exact Module.Finite.of_basis b
  let e := Infinite.natEmbedding (Module.Basis.ofVectorSpaceIndex ℝ H)
  refine ⟨b.constr ℝ (Function.extend e (fun n : ℕ ↦ (n : ℝ) * ‖b (e n)‖) 0), fun hcont ↦ ?_⟩
  -- A continuous linear functional is bounded; test the bound on the chosen basis vectors.
  let f : H →L[ℝ] ℝ :=
    ⟨b.constr ℝ (Function.extend e (fun n : ℕ ↦ (n : ℝ) * ‖b (e n)‖) 0), hcont⟩
  obtain ⟨n, hn⟩ := exists_nat_gt ‖f‖
  have hvalue : f (b (e n)) = n * ‖b (e n)‖ := by
    change b.constr ℝ (Function.extend e (fun n : ℕ ↦ (n : ℝ) * ‖b (e n)‖) 0) (b (e n)) = _
    rw [Module.Basis.constr_basis, e.injective.extend_apply]
  have hbound := f.le_opNorm (b (e n))
  have hpos : 0 < ‖b (e n)‖ := norm_pos_iff.2 (b.ne_zero _)
  rw [hvalue, Real.norm_of_nonneg (by positivity)] at hbound
  exact absurd (le_of_mul_le_mul_right hbound hpos) (not_le.2 hn)

/-- The closed-kernel criterion for linear forms recasts Example 2.27 in the equivalent form that
the kernel of a real linear functional need not be closed. -/
theorem exists_linear_form_with_nonclosed_kernel
    (hH : ¬ FiniteDimensional ℝ H) :
    ∃ f : H →ₗ[ℝ] ℝ, ¬ IsClosed (f.ker : Set H) := by
  rcases exists_discontinuous_linear_form hH with ⟨f, hf⟩
  refine ⟨f, ?_⟩
  exact fun hker ↦ hf ((LinearMap.continuous_iff_isClosed_ker f).mpr hker)
