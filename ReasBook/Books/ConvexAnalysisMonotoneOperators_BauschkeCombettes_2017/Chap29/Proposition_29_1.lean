/-
Authors: Yifan Bai, Zichen Wang, Zaiwen Wen
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: optpku/ReasBook@27b1884b425e21534fa998f6ea571f578671cc34:ReasBook/Books/ConvexAnalysisMonotoneOperators_BauschkeCombettes_2017/README.md (Contributors).
-/

import ConvexAnalysisMonotoneOperators_BauschkeCombettes_2017.Chap03.Proposition_3_19

open scoped Pointwise InnerProductSpace

universe u

section

variable {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
variable {C : Set H}

/- Proposition 29.1 (1): the translation formula is exactly the Chapter 3 owner
`projectionPoint_vadd_set_eq_add_projectionPoint`. -/
#check projectionPoint_vadd_set_eq_add_projectionPoint

/-- Companion theorem for Proposition 29.1: a nonzero scalar multiple of a nonempty closed convex
set in a real Hilbert space is Chebyshev. -/
theorem isChebyshev_smul_of_nonempty_isClosed_convex
    (hC_nonempty : C.Nonempty) (hC_closed : IsClosed C) (hC_convex : Convex ℝ C)
    (ρ : ℝ) (hρ : ρ ≠ 0) :
    IsChebyshev (ρ • C) :=
  isChebyshev_of_nonempty_isClosed_convex hC_nonempty.smul_set
    (hC_closed.smul_of_ne_zero hρ) (hC_convex.smul ρ)

/-- Companion theorem for Proposition 29.1: the negation of a nonempty closed convex set in a real
Hilbert space is Chebyshev. -/
theorem isChebyshev_neg_of_nonempty_isClosed_convex
    (hC_nonempty : C.Nonempty) (hC_closed : IsClosed C) (hC_convex : Convex ℝ C) :
    IsChebyshev (-C) := by
  have hneg : (-1 : ℝ) ≠ 0 := by
    norm_num
  simpa using
    (isChebyshev_smul_of_nonempty_isClosed_convex hC_nonempty hC_closed hC_convex (-1) hneg)

/-- Proposition 29.1 (2): if `D = ρ C` with `ρ ∈ ℝ \\ {0}`, then the metric projection onto `D`
is
`P_D x = ρ P_C (ρ⁻¹ x)`. -/
theorem projectionPoint_smul_set_eq_smul_projectionPoint
    (x : H) (hC_nonempty : C.Nonempty) (hC_closed : IsClosed C) (hC_convex : Convex ℝ C)
    (ρ : ℝ) (hρ : ρ ≠ 0) :
    P[ρ • C, isChebyshev_smul_of_nonempty_isClosed_convex hC_nonempty hC_closed hC_convex ρ hρ] x =
      ρ •
        P[C, isChebyshev_of_nonempty_isClosed_convex hC_nonempty hC_closed hC_convex]
          (ρ⁻¹ • x) := by
  set p := P[C, isChebyshev_of_nonempty_isClosed_convex hC_nonempty hC_closed hC_convex]
    (ρ⁻¹ • x) with hp
  -- The variational inequality for `p`, scaled by `ρ ^ 2`, is the one for `ρ • p`.
  obtain ⟨hpC, hp_le⟩ :=
    (eq_projectionPoint_iff_mem_and_inner_sub_right_nonpos_of_nonempty_isClosed_convex
      hC_nonempty hC_closed hC_convex).mp hp
  refine ((eq_projectionPoint_iff_mem_and_inner_sub_right_nonpos_of_nonempty_isClosed_convex
    hC_nonempty.smul_set (hC_closed.smul_of_ne_zero hρ) (hC_convex.smul ρ)).mpr
      ⟨Set.smul_mem_smul_set hpC, ?_⟩).symm
  rintro _ ⟨z, hz, rfl⟩
  have hx : x - ρ • p = ρ • (ρ⁻¹ • x - p) := by
    rw [smul_sub, smul_inv_smul₀ hρ]
  have hz' : ρ • z - ρ • p = ρ • (z - p) := (smul_sub ρ z p).symm
  change ⟪ρ • z - ρ • p, x - ρ • p⟫_ℝ ≤ 0
  rw [hx, hz', real_inner_smul_left, real_inner_smul_right, ← mul_assoc]
  exact mul_nonpos_of_nonneg_of_nonpos (mul_self_nonneg ρ) (hp_le z hz)

/-- Proposition 29.1 (3): if `D = -C`, then the metric projection onto `D` satisfies
`P_D x = -P_C (-x)`. -/
theorem projectionPoint_neg_set_eq_neg_projectionPoint
    (x : H) (hC_nonempty : C.Nonempty) (hC_closed : IsClosed C) (hC_convex : Convex ℝ C) :
    P[-C, isChebyshev_neg_of_nonempty_isClosed_convex hC_nonempty hC_closed hC_convex] x =
      -P[C, isChebyshev_of_nonempty_isClosed_convex hC_nonempty hC_closed hC_convex] (-x) := by
  have hneg : (-1 : ℝ) ≠ 0 := by
    norm_num
  simpa using
    (projectionPoint_smul_set_eq_smul_projectionPoint x hC_nonempty hC_closed hC_convex
      (-1) hneg)

end
