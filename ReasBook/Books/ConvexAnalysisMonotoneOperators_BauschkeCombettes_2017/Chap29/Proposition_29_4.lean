/-
Authors: Yifan Bai, Zichen Wang, Zaiwen Wen
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: optpku/ReasBook@27b1884b425e21534fa998f6ea571f578671cc34:ReasBook/Books/ConvexAnalysisMonotoneOperators_BauschkeCombettes_2017/README.md (Contributors).
-/

import Mathlib.Analysis.InnerProductSpace.l2Space
import Mathlib.Topology.Algebra.Module.WeakDual
import ConvexAnalysisMonotoneOperators_BauschkeCombettes_2017.Chap03.Theorem_3_16_1
import ConvexAnalysisMonotoneOperators_BauschkeCombettes_2017.Chap03.Theorem_3_16_2
import ConvexAnalysisMonotoneOperators_BauschkeCombettes_2017.Chap12.Corollary_12_31
import ConvexAnalysisMonotoneOperators_BauschkeCombettes_2017.Chap12.Example_12_25
import ConvexAnalysisMonotoneOperators_BauschkeCombettes_2017.Chap24.Proposition_24_12

open scoped lp

open Filter
open ERealFunction
open scoped InnerProductSpace Topology

noncomputable section

universe u

section

variable {I : Type u}

/-- Helper for Proposition 29.4: projecting onto a closed convex set of reals that contains `0` does
not increase the absolute value. -/
private lemma abs_projectionPoint_le {D : Set ℝ} (h0 : (0 : ℝ) ∈ D) (hcl : IsClosed D)
    (hconv : Convex ℝ D) (ξ : ℝ) :
    |P[D, isChebyshev_of_nonempty_isClosed_convex ⟨0, h0⟩ hcl hconv] ξ| ≤ |ξ| := by
  have hvar := ((eq_projectionPoint_iff_mem_and_inner_sub_right_nonpos_of_nonempty_isClosed_convex
    ⟨0, h0⟩ hcl hconv (x := ξ)).1 rfl).2 0 h0
  set p := P[D, isChebyshev_of_nonempty_isClosed_convex ⟨0, h0⟩ hcl hconv] ξ
  have h : (0 - p) * (ξ - p) ≤ 0 := by simpa [mul_comm] using hvar
  by_contra! hlt
  nlinarith [abs_mul_abs_self p, le_abs_self (p * ξ), abs_mul p ξ, abs_nonneg ξ, abs_nonneg p]

/-- The box `∏ᵢ Cᵢ` inside `ℓ²(I, ℝ)`: the vectors whose `i`-th coordinate lies in `Cᵢ` for
every `i`. -/
def l2IntervalBox (C : I → Set ℝ) : Set (ℓ²(I, ℝ)) :=
  {x | ∀ i, x i ∈ C i}

/-- Membership in the box `∏ᵢ Cᵢ` is exactly coordinatewise membership. -/
@[simp] theorem mem_l2IntervalBox_iff (C : I → Set ℝ) (x : ℓ²(I, ℝ)) :
    x ∈ l2IntervalBox C ↔ ∀ i, x i ∈ C i :=
  Iff.rfl

variable {C : I → Set ℝ}

/-- The coordinatewise projections onto closed intervals `Cᵢ` containing `0` again form an
`ℓ²(I, ℝ)` vector. -/
theorem memℓp_projectionPoint_interval
    (h0 : ∀ i, (0 : ℝ) ∈ C i) (hcl : ∀ i, IsClosed (C i)) (hconv : ∀ i, Convex ℝ (C i))
    (x : ℓ²(I, ℝ)) :
    Memℓp (fun i ↦
      P[C i, isChebyshev_of_nonempty_isClosed_convex ⟨0, h0 i⟩ (hcl i) (hconv i)] (x i)) 2 :=
  (lp.memℓp x).norm.mono fun i ↦ abs_projectionPoint_le (h0 i) (hcl i) (hconv i) (x i)

/-- The coordinatewise projector `(ξᵢ)ᵢ ↦ (P_{Cᵢ} ξᵢ)ᵢ` onto the box `∏ᵢ Cᵢ`. -/
def l2IntervalProjection
    (h0 : ∀ i, (0 : ℝ) ∈ C i) (hcl : ∀ i, IsClosed (C i)) (hconv : ∀ i, Convex ℝ (C i)) :
    ℓ²(I, ℝ) → ℓ²(I, ℝ) :=
  fun x ↦
    ⟨
      fun i ↦ P[C i, isChebyshev_of_nonempty_isClosed_convex ⟨0, h0 i⟩ (hcl i) (hconv i)] (x i),
      memℓp_projectionPoint_interval h0 hcl hconv x
    ⟩

/-- Evaluating the box projector at coordinate `i` returns the projection onto `Cᵢ`. -/
@[simp] theorem l2IntervalProjection_apply
    (h0 : ∀ i, (0 : ℝ) ∈ C i) (hcl : ∀ i, IsClosed (C i)) (hconv : ∀ i, Convex ℝ (C i))
    (x : ℓ²(I, ℝ)) (i : I) :
    l2IntervalProjection h0 hcl hconv x i =
      P[C i, isChebyshev_of_nonempty_isClosed_convex ⟨0, h0 i⟩ (hcl i) (hconv i)] (x i) :=
  rfl

/-- The coordinatewise projector lands in the box. -/
@[simp] theorem l2IntervalProjection_mem
    (h0 : ∀ i, (0 : ℝ) ∈ C i) (hcl : ∀ i, IsClosed (C i)) (hconv : ∀ i, Convex ℝ (C i))
    (x : ℓ²(I, ℝ)) :
    l2IntervalProjection h0 hcl hconv x ∈ l2IntervalBox C :=
  fun _ ↦ projectionPoint_mem _ _ _

/-- The box is nonempty when each coordinate set contains `0`. -/
theorem l2IntervalBox_nonempty (h0 : ∀ i, (0 : ℝ) ∈ C i) : (l2IntervalBox C).Nonempty :=
  ⟨0, h0⟩

/-- A box with closed coordinate sets is a closed subset of `ℓ²(I, ℝ)`. -/
theorem l2IntervalBox_isClosed (hcl : ∀ i, IsClosed (C i)) : IsClosed (l2IntervalBox C) := by
  -- The box is an intersection of preimages of closed sets under the coordinate maps.
  have hbox : l2IntervalBox C = ⋂ i, (fun x : ℓ²(I, ℝ) ↦ x i) ⁻¹' C i := by
    ext x
    simp only [mem_l2IntervalBox_iff, Set.mem_iInter, Set.mem_preimage]
  rw [hbox]
  exact isClosed_iInter fun i ↦ (hcl i).preimage
    ((continuous_apply i).comp lp.uniformContinuous_coe.continuous)

/-- A box with convex coordinate sets is a convex subset of `ℓ²(I, ℝ)`. -/
theorem l2IntervalBox_convex (hconv : ∀ i, Convex ℝ (C i)) : Convex ℝ (l2IntervalBox C) :=
  fun _ hx _ hy _ _ hs ht hst i ↦ hconv i (hx i) (hy i) hs ht hst

/-- The box `∏ᵢ Cᵢ` of closed intervals containing `0` is a Chebyshev set in `ℓ²(I, ℝ)`. -/
theorem l2IntervalBox_isChebyshev
    (h0 : ∀ i, (0 : ℝ) ∈ C i) (hcl : ∀ i, IsClosed (C i)) (hconv : ∀ i, Convex ℝ (C i)) :
    IsChebyshev (l2IntervalBox C) :=
  isChebyshev_of_nonempty_isClosed_convex
    (l2IntervalBox_nonempty h0) (l2IntervalBox_isClosed hcl) (l2IntervalBox_convex hconv)

section

variable (h0 : ∀ i, (0 : ℝ) ∈ C i) (hcl : ∀ i, IsClosed (C i)) (hconv : ∀ i, Convex ℝ (C i))

local notation "P_C" => P[l2IntervalBox C, l2IntervalBox_isChebyshev h0 hcl hconv]

/-- Proposition 29.4 (1): let `(Cᵢ)ᵢ` be closed intervals of `ℝ` containing `0`, bounded or not, and
let `C = ∏ᵢ Cᵢ` in `ℓ²(I, ℝ)`. Then the metric projection acts coordinatewise:
`P_C (ξᵢ)ᵢ = (P_{Cᵢ} ξᵢ)ᵢ`. -/
theorem projectionPoint_l2IntervalBox_eq_coordinatewise_projectionPoint
    (x : ℓ²(I, ℝ)) :
    P_C x = l2IntervalProjection h0 hcl hconv x := by
  refine ((eq_projectionPoint_iff_mem_and_inner_sub_right_nonpos
    (l2IntervalBox_isChebyshev h0 hcl hconv) (l2IntervalBox_convex hconv)).2
      ⟨l2IntervalProjection_mem h0 hcl hconv x, fun y hy ↦ ?_⟩).symm
  -- The variational inequality holds in every coordinate.
  rw [lp.inner_eq_tsum]
  refine tsum_nonpos fun i ↦ ?_
  have hvar := ((eq_projectionPoint_iff_mem_and_inner_sub_right_nonpos_of_nonempty_isClosed_convex
    ⟨0, h0 i⟩ (hcl i) (hconv i) (x := x i)).1 rfl).2 (y i) (hy i)
  rwa [lp.coeFn_sub, lp.coeFn_sub, Pi.sub_apply, Pi.sub_apply, l2IntervalProjection_apply]

/-- Proposition 29.4 (2): let `(Cᵢ)ᵢ` be closed intervals of `ℝ` containing `0`, bounded or not, and
let `C = ∏ᵢ Cᵢ` in `ℓ²(I, ℝ)`. Then `P_C` is weakly sequentially continuous: weak convergence of a
sequence implies weak convergence of its projected sequence. -/
theorem projectionPoint_l2IntervalBox_tendsto_toWeakSpace
    ⦃xSeq : ℕ → ℓ²(I, ℝ)⦄
    ⦃x : ℓ²(I, ℝ)⦄
    (hxSeq : Tendsto (fun n ↦ toWeakSpace ℝ (ℓ²(I, ℝ)) (xSeq n)) atTop
      (𝓝 (toWeakSpace ℝ (ℓ²(I, ℝ)) x))) :
    Tendsto (fun n ↦ toWeakSpace ℝ (ℓ²(I, ℝ)) (P_C (xSeq n))) atTop
      (𝓝 (toWeakSpace ℝ (ℓ²(I, ℝ)) (P_C x))) := by
  -- The projection is the coordinatewise proximal map of the indicators of `Cᵢ`.
  let φ : I → ℝ → Set.Ioi (⊥ : EReal) := fun i ↦ ι[C i]
  have hφ : ∀ i, φ i ∈ Γ₀(ℝ) := fun i ↦
    indicator_mem_gammaZero_of_nonempty_isClosed_convex ⟨0, h0 i⟩ (hcl i) (hconv i)
  have hzero : ∀ i, (φ i 0 : EReal) = 0 := fun i ↦ by
    simp [φ, ERealFunction.indicator, h0 i]
  have hnonneg : ∀ i t, (0 : EReal) ≤ φ i t := fun i t ↦ by
    change (0 : EReal) ≤ (ι[C i] t : EReal)
    rw [ERealFunction.indicator_apply]
    exact Set.indicator_nonneg (fun _ _ ↦ le_top) t
  have hprox : ∀ i t, Prox[φ i, hφ i] t =
      P[C i, isChebyshev_of_nonempty_isClosed_convex ⟨0, h0 i⟩ (hcl i) (hconv i)] t := fun i ↦
    congrFun (proximityOperator_indicator_eq_projectionPoint_of_nonempty_isClosed_convex
      ⟨0, h0 i⟩ (hcl i) (hconv i))
  have hmem0 : Memℓp (fun i ↦ Prox[φ i, hφ i] 0) 2 := by
    have h := memℓp_projectionPoint_interval h0 hcl hconv 0
    simpa only [hprox, lp.coeFn_zero, Pi.zero_apply] using h
  have hEq : ∀ y, hilbertSumCoordinatewiseProx φ hφ y = P_C y := fun y ↦ by
    rw [projectionPoint_l2IntervalBox_eq_coordinatewise_projectionPoint h0 hcl hconv]
    refine lp.ext (funext fun i ↦ ?_)
    rw [hilbertSumCoordinatewiseProx_apply φ hφ hmem0, l2IntervalProjection_apply, hprox]
  simpa only [hEq] using hilbertSumCoordinatewiseProx_tendsto_toWeakSpace φ hφ
    (fun i t ↦ (hzero i).le.trans (hnonneg i t)) hzero hxSeq

end

end

end
