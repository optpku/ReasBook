/-
Authors: Yifan Bai, Zichen Wang, Zaiwen Wen
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: optpku/ReasBook@27b1884b425e21534fa998f6ea571f578671cc34:ReasBook/Books/ConvexAnalysisMonotoneOperators_BauschkeCombettes_2017/README.md (Contributors).
-/

import ConvexAnalysisMonotoneOperators_BauschkeCombettes_2017.Chap09.Definition_9_12
import ConvexAnalysisMonotoneOperators_BauschkeCombettes_2017.Chap24.Proposition_24_12
import ConvexAnalysisMonotoneOperators_BauschkeCombettes_2017.Chap24.Proposition_24_14

open scoped lp

open scoped InnerProductSpace

noncomputable section

universe u

namespace ERealFunction

section

variable {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

local notation "ell2" => ℓ²(ℕ, ℝ)

/-- The separable Hilbert-basis penalty attached to `b` and `φ`, i.e. the
textbook function `x ↦ ∑' k, φₖ (⟪x, bₖ⟫)`, expressed by transporting the
Chapter 24 Hilbert-sum owner along `b.repr`. -/
def hilbertBasisSeparablePenalty
    (b : HilbertBasis ℕ ℝ H) (φ : ℕ → ℝ → Set.Ioi (⊥ : EReal)) :
    H → Set.Ioi (⊥ : EReal) :=
  fun x ↦ hilbertSum φ (b.repr x)

/-- Evaluating `hilbertBasisSeparablePenalty b φ` is the same as evaluating `hilbertSum φ` on the
Hilbert-basis coordinates of `x`. -/
@[simp] theorem hilbertBasisSeparablePenalty_apply
    (b : HilbertBasis ℕ ℝ H) (φ : ℕ → ℝ → Set.Ioi (⊥ : EReal)) (x : H) :
    hilbertBasisSeparablePenalty b φ x = hilbertSum φ (b.repr x) :=
  rfl

/-- The source-facing coordinatewise proximal map on `H`, obtained by transporting the Chapter 24
`ell2` coordinatewise proximal map back along `b.repr.symm`. -/
def hilbertBasisSeparablePenaltyCoordinatewiseProx
    (b : HilbertBasis ℕ ℝ H) (φ : ℕ → ℝ → Set.Ioi (⊥ : EReal))
    (hφ : ∀ k, φ k ∈ Γ₀(ℝ)) :
    H → H :=
  fun x ↦ b.repr.symm (hilbertSumCoordinatewiseProx φ hφ (b.repr x))

/-- In Hilbert-basis coordinates, the transported coordinatewise proximal map is exactly the
Chapter 24 `ell2` coordinatewise proximal vector. -/
@[simp] theorem repr_hilbertBasisSeparablePenaltyCoordinatewiseProx
    (b : HilbertBasis ℕ ℝ H) (φ : ℕ → ℝ → Set.Ioi (⊥ : EReal))
    (hφ : ∀ k, φ k ∈ Γ₀(ℝ)) (x : H) :
    b.repr (hilbertBasisSeparablePenaltyCoordinatewiseProx b φ hφ x) =
      hilbertSumCoordinatewiseProx φ hφ (b.repr x) := by
  simp [hilbertBasisSeparablePenaltyCoordinatewiseProx]

/-- The transported coordinatewise proximal map has the textbook Hilbert-basis expansion
`∑' k, (Prox_{φₖ} (⟪x, bₖ⟫_ℝ)) • bₖ`. -/
theorem hilbertBasisSeparablePenaltyCoordinatewiseProx_eq_tsum
    (b : HilbertBasis ℕ ℝ H) (φ : ℕ → ℝ → Set.Ioi (⊥ : EReal))
    (hφ : ∀ k, φ k ∈ Γ₀(ℝ)) (x : H) :
    hilbertBasisSeparablePenaltyCoordinatewiseProx b φ hφ x =
      ∑' k : ℕ, (Prox[φ k, hφ k] (⟪x, b k⟫_ℝ)) • b k := by
  have hcoord : ∀ k, b.repr x k = ⟪x, b k⟫_ℝ := fun k ↦ by
    rw [HilbertBasis.repr_apply_apply, real_inner_comm]
  by_cases hmem : Memℓp (fun k ↦ Prox[φ k, hφ k] (b.repr x k)) 2
  · -- Expand the transported `ell2` vector back into the Hilbert basis via `repr.symm`.
    have hvalue : ∀ k, hilbertSumCoordinatewiseProx φ hφ (b.repr x) k =
        Prox[φ k, hφ k] (⟪x, b k⟫_ℝ) := fun k ↦ by
      rw [← hcoord k, hilbertSumCoordinatewiseProx, dif_pos hmem]
    have hsum := b.hasSum_repr_symm (hilbertSumCoordinatewiseProx φ hφ (b.repr x))
    simp only [hvalue] at hsum
    exact hsum.tsum_eq.symm
  · -- If the proximal values are not square summable, then both sides are `0` by convention.
    rw [hilbertBasisSeparablePenaltyCoordinatewiseProx, hilbertSumCoordinatewiseProx,
      dif_neg hmem, map_zero]
    refine (tsum_eq_zero_of_not_summable fun hs ↦ hmem ?_).symm
    -- Otherwise they would be the coordinates of the sum of the series.
    have hrepr : ∀ k, b.repr (∑' j : ℕ, (Prox[φ j, hφ j] (⟪x, b j⟫_ℝ)) • b j) k =
        Prox[φ k, hφ k] (b.repr x k) := by
      intro k
      have hseries := hs.hasSum.mapL (innerSL ℝ (b k))
      have hsingle := hasSum_single
        (f := fun j : ℕ ↦ innerSL ℝ (b k) ((Prox[φ j, hφ j] (⟪x, b j⟫_ℝ)) • b j)) k fun j hj ↦ by
          rw [innerSL_apply_apply, real_inner_smul_right, b.orthonormal.inner_eq_zero hj.symm,
            mul_zero]
      rw [HilbertBasis.repr_apply_apply, ← innerSL_apply_apply ℝ, hseries.unique hsingle,
        innerSL_apply_apply, real_inner_smul_right, real_inner_self_eq_norm_sq,
        b.orthonormal.norm_eq_one, hcoord k]
      simp
    rw [← funext hrepr]
    exact lp.memℓp _

/-- Helper for Proposition 24.16: the Hilbert-basis coordinate map composed with its adjoint is
the identity on `ell2`, written in the scalar form needed by Proposition 24.14. -/
theorem reprContinuousLinearMap_comp_adjoint_eq_oneSmulId
    [CompleteSpace H]
    (b : HilbertBasis ℕ ℝ H) :
    let e : H ≃L[ℝ] ell2 := b.repr.toContinuousLinearEquiv
    let L : H →L[ℝ] ell2 := e.toContinuousLinearMap
    L.comp L.adjoint = (1 : ℝ) • (1 : ell2 →L[ℝ] ell2) := by
  -- Identify the adjoint with the inverse coordinate isometry and then use the inverse law.
  dsimp
  rw [LinearIsometryEquiv.adjoint_eq_symm]
  ext y n
  simp

/-- Membership half of Proposition 24.16: if each `φₖ ∈ Γ₀(ℝ)` satisfies `φₖ ≥ φₖ(0) = 0`,
then the Hilbert-basis penalty `x ↦ ∑' k, φₖ (⟪x, bₖ⟫)` belongs to `Γ₀(H)`. -/
theorem hilbertBasisSeparablePenalty_mem_gammaZero
    (b : HilbertBasis ℕ ℝ H) (φ : ℕ → ℝ → Set.Ioi (⊥ : EReal))
    (hφ : ∀ k, φ k ∈ Γ₀(ℝ))
    (hmin : ∀ k x, (φ k 0 : EReal) ≤ (φ k x : EReal))
    (hzero : ∀ k, (φ k 0 : EReal) = 0) :
    hilbertBasisSeparablePenalty b φ ∈ Γ₀(H) := by
  letI : CompleteSpace H := b.repr.toIsometryEquiv.completeSpace
  let e : H ≃L[ℝ] ell2 := b.repr.toContinuousLinearEquiv
  let L : H →L[ℝ] ell2 := e.toContinuousLinearMap
  have hHilbertSum : hilbertSum φ ∈ Γ₀(ell2) :=
    hilbertSum_mem_gammaZero_of_forall_mem_gammaZero_of_min_zero φ hφ hmin hzero
  -- Transport the `Γ₀` owner from `ell2` back to `H` through Hilbert-basis coordinates.
  exact comp_continuousLinearMap_mem_gammaZero_of_comp_adjoint_eq_smul_id
    (f := hilbertSum φ) (L := L) (μ := (1 : PosReal)) hHilbertSum
    (reprContinuousLinearMap_comp_adjoint_eq_oneSmulId (b := b))

/-- Bridge form for Proposition 24.16 (2): under the same hypotheses, the proximal map of the
Hilbert-basis penalty is the transported coordinatewise proximal map. -/
theorem prox_hilbertBasisSeparablePenalty_eq_coordinatewiseProx
    [CompleteSpace H]
    (b : HilbertBasis ℕ ℝ H) (φ : ℕ → ℝ → Set.Ioi (⊥ : EReal))
    (hφ : ∀ k, φ k ∈ Γ₀(ℝ))
    (hmin : ∀ k x, (φ k 0 : EReal) ≤ (φ k x : EReal))
    (hzero : ∀ k, (φ k 0 : EReal) = 0)
    (x : H) :
    Prox[hilbertBasisSeparablePenalty b φ,
      hilbertBasisSeparablePenalty_mem_gammaZero b φ hφ hmin hzero] x =
      hilbertBasisSeparablePenaltyCoordinatewiseProx b φ hφ x := by
  let e : H ≃L[ℝ] ell2 := b.repr.toContinuousLinearEquiv
  let L : H →L[ℝ] ell2 := e.toContinuousLinearMap
  have hHilbertSum : hilbertSum φ ∈ Γ₀(ell2) :=
    hilbertSum_mem_gammaZero_of_forall_mem_gammaZero_of_min_zero φ hφ hmin hzero
  have hscalar :
      L.comp L.adjoint = (1 : ℝ) • (1 : ell2 →L[ℝ] ell2) :=
    reprContinuousLinearMap_comp_adjoint_eq_oneSmulId (b := b)
  have hproxTransport :
      Prox[hilbertBasisSeparablePenalty b φ,
        hilbertBasisSeparablePenalty_mem_gammaZero b φ hφ hmin hzero] x =
        x + (1 : ℝ)⁻¹ • L.adjoint (Prox[hilbertSum φ, hHilbertSum] (L x) - L x) := by
    have h :=
      prox_comp_continuousLinearMap_eq_add_inv_smul_adjoint_sub_of_comp_adjoint_eq_smul_id
        (f := hilbertSum φ) (L := L) (μ := (1 : PosReal)) hHilbertSum hscalar x
    simp only [scaledProximityOperator, one_smul] at h
    exact h
  rw [hproxTransport]
  rw [prox_hilbertSum_eq_coordinatewise φ hφ hmin hzero]
  -- Collapse the transported affine formula to `repr.symm` of the coordinatewise prox vector.
  have hcollapse :
      x + (1 : ℝ)⁻¹ •
          L.adjoint (hilbertSumCoordinatewiseProx φ hφ (L x) - L x) =
        hilbertBasisSeparablePenaltyCoordinatewiseProx b φ hφ x := by
    have hadd :
        L x + (hilbertSumCoordinatewiseProx φ hφ (L x) - L x) =
          hilbertSumCoordinatewiseProx φ hφ (L x) := by
      ext n
      abel_nf
    rw [show L.adjoint = e.symm.toContinuousLinearMap by
      simp [L, e, LinearIsometryEquiv.adjoint_eq_symm]]
    calc
      x + (1 : ℝ)⁻¹ •
          e.symm.toContinuousLinearMap
            (hilbertSumCoordinatewiseProx φ hφ (L x) - L x)
          =
          e.symm (L x) +
            e.symm.toContinuousLinearMap
              (hilbertSumCoordinatewiseProx φ hφ (L x) - L x) := by
            simp [e, L]
      _ =
          e.symm.toContinuousLinearMap
            (L x + (hilbertSumCoordinatewiseProx φ hφ (L x) - L x)) := by
            simp
      _ = e.symm.toContinuousLinearMap (hilbertSumCoordinatewiseProx φ hφ (L x)) := by
            rw [hadd]
      _ = e.symm (hilbertSumCoordinatewiseProx φ hφ (L x)) := by
            rfl
      _ = hilbertBasisSeparablePenaltyCoordinatewiseProx b φ hφ x := by
            simp [hilbertBasisSeparablePenaltyCoordinatewiseProx, e, L]
  exact hcollapse

/-- Proposition 24.16. Under the same hypotheses, the proximal map of the Hilbert-basis
penalty acts coordinatewise:
`Prox_f x = ∑' k, (Prox_{φₖ} (⟪x, bₖ⟫_ℝ)) • bₖ`. -/
theorem prox_hilbertBasisSeparablePenalty_eq_tsum
    [CompleteSpace H]
    (b : HilbertBasis ℕ ℝ H) (φ : ℕ → ℝ → Set.Ioi (⊥ : EReal))
    (hφ : ∀ k, φ k ∈ Γ₀(ℝ))
    (hmin : ∀ k x, (φ k 0 : EReal) ≤ (φ k x : EReal))
    (hzero : ∀ k, (φ k 0 : EReal) = 0)
    (x : H) :
    Prox[hilbertBasisSeparablePenalty b φ,
      hilbertBasisSeparablePenalty_mem_gammaZero b φ hφ hmin hzero] x =
      ∑' k : ℕ, (Prox[φ k, hφ k] (⟪x, b k⟫_ℝ)) • b k := by
  rw [prox_hilbertBasisSeparablePenalty_eq_coordinatewiseProx b φ hφ hmin hzero x]
  exact hilbertBasisSeparablePenaltyCoordinatewiseProx_eq_tsum b φ hφ x

end

end ERealFunction
