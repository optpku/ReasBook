/-
Copyright (c) 2026 Yankun Wang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yankun Wang
-/
module

public import Mathlib.LinearAlgebra.Matrix.Charpoly.Coeff
public import NumberFields_Keune_2023.Ch1.Definition_1_40
public import NumberFields_Keune_2023.Ch1.Exercise_1_129_QuadraticField
public import NumberFields_Keune_2023.Ch1.Example_1_44_CharpolyCoords
public import Mathlib.RingTheory.AdjoinRoot
public import Mathlib.RingTheory.Norm.Basic
public import Mathlib.RingTheory.Trace.Basic

@[expose] public section

noncomputable section

open Polynomial

namespace QuadraticField

/-- The ordered rational basis (1,√m). -/
noncomputable def oneSqrtBasis (m : ℤ) [Fact (Squarefree m)] [Fact (m ≠ 1)] :
    Module.Basis (Fin 2) ℚ (QuadraticField m) :=
  let f : ℚ[X] := X^2-C (m : ℚ)
  let pb := AdjoinRoot.powerBasis (f := f) (monic_X_pow_sub_C _ (by decide : 2 ≠ 0)).ne_zero
  let hd : pb.dim = 2 := by change f.natDegree = 2; dsimp [f]; compute_degree!
  pb.basis.reindex (finCongr hd)

theorem oneSqrtBasis_apply (m : ℤ) [Fact (Squarefree m)] [Fact (m ≠ 1)] (i : Fin 2) :
    oneSqrtBasis m i = sqrt m ^ (i : ℕ) := by
  unfold oneSqrtBasis
  rw [Module.Basis.reindex_apply, PowerBasis.basis_eq_pow, AdjoinRoot.powerBasis_gen]
  rfl

/-- Every element has rational coordinates in the basis (1,√m). -/
theorem exists_rat_add_mul_sqrt (m : ℤ) [Fact (Squarefree m)] [Fact (m ≠ 1)]
    (x : QuadraticField m) : ∃ r s : ℚ, x = algebraMap ℚ _ r + algebraMap ℚ _ s * sqrt m := by
  let b := oneSqrtBasis m
  refine ⟨b.repr x 0, b.repr x 1, ?_⟩
  have h := (b.sum_repr x).symm
  simpa [Fin.sum_univ_two, b, oneSqrtBasis_apply, Algebra.smul_def] using h

private theorem leftMulMatrix_quadratic (m : ℤ) [Fact (Squarefree m)] [Fact (m ≠ 1)]
    (r s : ℚ) : Algebra.leftMulMatrix (oneSqrtBasis m)
      (algebraMap ℚ _ r + algebraMap ℚ _ s * sqrt m) =
      (!![r, s*m; s, r] : Matrix (Fin 2) (Fin 2) ℚ) := by
  let b := oneSqrtBasis m
  rw [← Algebra.toMatrix_lmul_eq]
  apply (Matrix.toLin b b).injective
  rw [Matrix.toLin_toMatrix]
  apply b.ext
  intro i
  rw [Matrix.toLin_self, Fin.sum_univ_two, LinearMap.mulLeft_apply]
  fin_cases i <;> simp [b, oneSqrtBasis_apply, Algebra.smul_def, map_mul, map_intCast]
  linear_combination (s : QuadraticField m) * sqrt_sq m

/-- For squarefree `m ≠ 1`, `ℚ(√m)` is a quadratic extension:
`[QuadraticField m : ℚ] = 2`. -/
theorem finrank_eq_two (m : ℤ) [Fact (Squarefree m)] [Fact (m ≠ 1)] :
    Module.finrank ℚ (QuadraticField m) = 2 :=
  Algebra.IsQuadraticExtension.finrank_eq_two ℚ _

/-- The trace of `√m` is zero: `Tr_ℚ^{ℚ(√m)}(√m) = 0`. -/
theorem trace_sqrt (m : ℤ) [Fact (Squarefree m)] [Fact (m ≠ 1)] :
    Algebra.trace ℚ (QuadraticField m) (sqrt m) = 0 :=
  by
    have h := leftMulMatrix_quadratic m 0 1
    simp only [map_zero,map_one,one_mul,zero_add] at h
    rw [Algebra.trace_eq_matrix_trace (oneSqrtBasis m), h]
    simp [Matrix.trace, Matrix.diag, Fin.sum_univ_two]

/-- The norm of `√m` is `-m`: `N_ℚ^{ℚ(√m)}(√m) = -m`. -/
theorem norm_sqrt (m : ℤ) [Fact (Squarefree m)] [Fact (m ≠ 1)] :
    Algebra.norm ℚ (sqrt m) = -(m : ℚ) :=
  by
    have h := leftMulMatrix_quadratic m 0 1
    simp only [map_zero,map_one,one_mul,zero_add] at h
    rw [Algebra.norm_eq_matrix_det (oneSqrtBasis m), h, Matrix.det_fin_two]
    simp

/-- The trace of `α = r + s√m` is `2 r`. -/
theorem trace_eq_two_mul_algebraMap_add_mul_sqrt (m : ℤ) [Fact (Squarefree m)]
    [Fact (m ≠ 1)] (r s : ℚ) :
    Algebra.trace ℚ (QuadraticField m)
        (algebraMap ℚ (QuadraticField m) r + algebraMap ℚ (QuadraticField m) s * sqrt m) =
      2 * r :=
  by
    rw [Algebra.trace_eq_matrix_trace (oneSqrtBasis m), leftMulMatrix_quadratic]
    simp [Matrix.trace, Matrix.diag, Fin.sum_univ_two]
    ring

/-- The norm of `α = r + s√m` is `r ^ 2 - s ^ 2 * m`. -/
theorem norm_algebraMap_add_mul_sqrt (m : ℤ) [Fact (Squarefree m)] [Fact (m ≠ 1)]
    (r s : ℚ) :
    Algebra.norm ℚ (algebraMap ℚ (QuadraticField m) r +
        algebraMap ℚ (QuadraticField m) s * sqrt m) =
      r ^ 2 - s ^ 2 * (m : ℚ) :=
  by
    rw [Algebra.norm_eq_matrix_det (oneSqrtBasis m), leftMulMatrix_quadratic, Matrix.det_fin_two]
    simp
    ring

theorem charpoly_eq (m : ℤ) [Fact (Squarefree m)] [Fact (m ≠ 1)] (r s : ℚ) :
    Algebra.charpoly ℚ
        (algebraMap ℚ (QuadraticField m) r + algebraMap ℚ (QuadraticField m) s * sqrt m) =
      X ^ 2 - C (2 * r) * X + C (r ^ 2 - s ^ 2 * (m : ℚ)) :=
  by
    rw [Algebra.charpoly_eq_of_finrank_eq_two (finrank_eq_two m),
      trace_eq_two_mul_algebraMap_add_mul_sqrt, norm_algebraMap_add_mul_sqrt]

/-- The trace-norm display of the concrete characteristic polynomial,
`Δ_α^{ℚ(√m):ℚ}(X) = X ^ 2 - C (Tr(α)) * X + C (N(α))`, obtained from the computations of the
trace and norm of `r + s√m`. -/
theorem charpoly_eq_trace_norm (m : ℤ) [Fact (Squarefree m)] [Fact (m ≠ 1)] (r s : ℚ) :
    Algebra.charpoly ℚ
        (algebraMap ℚ (QuadraticField m) r + algebraMap ℚ (QuadraticField m) s * sqrt m) =
      X ^ 2 - C (Algebra.trace ℚ (QuadraticField m)
          (algebraMap ℚ (QuadraticField m) r +
            algebraMap ℚ (QuadraticField m) s * sqrt m)) * X +
        C (Algebra.norm ℚ (algebraMap ℚ (QuadraticField m) r +
          algebraMap ℚ (QuadraticField m) s * sqrt m)) :=
  Algebra.charpoly_eq_of_finrank_eq_two (finrank_eq_two m) _

end QuadraticField

variable (m : ℤ) [Fact (Squarefree m)] [Fact (m ≠ 1)] (r s : ℚ)

namespace QuadraticField

example : Module.finrank ℚ (QuadraticField m) = 2 := finrank_eq_two m
example : Algebra.trace ℚ (QuadraticField m) (sqrt m) = 0 := trace_sqrt m
example : Algebra.norm ℚ (sqrt m) = -(m : ℚ) := norm_sqrt m
example : Algebra.trace ℚ (QuadraticField m)
    (algebraMap ℚ (QuadraticField m) r + algebraMap ℚ (QuadraticField m) s * sqrt m) = 2 * r :=
  trace_eq_two_mul_algebraMap_add_mul_sqrt m r s
example : Algebra.norm ℚ
    (algebraMap ℚ (QuadraticField m) r + algebraMap ℚ (QuadraticField m) s * sqrt m) =
    r ^ 2 - s ^ 2 * (m : ℚ) :=
  norm_algebraMap_add_mul_sqrt m r s

end QuadraticField
