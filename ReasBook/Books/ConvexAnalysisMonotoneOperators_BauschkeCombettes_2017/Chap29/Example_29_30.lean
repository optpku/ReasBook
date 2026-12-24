/-
Authors: Yifan Bai, Zichen Wang, Zaiwen Wen
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: optpku/ReasBook@27b1884b425e21534fa998f6ea571f578671cc34:ReasBook/Books/ConvexAnalysisMonotoneOperators_BauschkeCombettes_2017/README.md (Contributors).
-/

import Mathlib.Topology.Algebra.Module.WeakDual
import ConvexAnalysisMonotoneOperators_BauschkeCombettes_2017.Chap06.Example_6_29
import ConvexAnalysisMonotoneOperators_BauschkeCombettes_2017.Chap29.Proposition_29_4

open scoped lp

open Filter
open scoped InnerProductSpace Topology

noncomputable section

universe u

section

variable {I : Type u}

local notation "P_K" =>
  P[l2PositiveOrthant I,
    isChebyshev_of_nonempty_isClosed_convex
      l2PositiveOrthant_nonempty
      l2PositiveOrthant_isClosed
      l2PositiveOrthant_convex]

/- Example 29.30 (1): in `ℓ²(I, ℝ)` with `K = ℓ²₊(I)`, the metric projection onto `K` is the
coordinatewise positive part, i.e. `P_K(ξᵢ)ᵢ = (max {ξᵢ, 0})ᵢ`. -/
#check projectionPoint_l2PositiveOrthant_eq_positivePart

/-- Example 29.30 (2), canonical form: the positive-part map on `ℓ²(I, ℝ)` is weakly
sequentially continuous. -/
theorem l2PositivePart_tendsto_toWeakSpace
    {xSeq : ℕ → ℓ²(I, ℝ)} {x : ℓ²(I, ℝ)}
    (hx : Tendsto (fun n ↦ toWeakSpace ℝ (ℓ²(I, ℝ)) (xSeq n)) atTop
      (𝓝 (toWeakSpace ℝ (ℓ²(I, ℝ)) x))) :
    Tendsto (fun n ↦ toWeakSpace ℝ (ℓ²(I, ℝ)) (l2PositivePart (xSeq n))) atTop
      (𝓝 (toWeakSpace ℝ (ℓ²(I, ℝ)) (l2PositivePart x))) := by
  -- `ℓ²₊(I)` is the box `∏ᵢ [0, +∞[`, so Proposition 29.4 applies.
  have hbox : l2IntervalBox (fun _ : I ↦ Set.Ici (0 : ℝ)) = l2PositiveOrthant I := rfl
  have h := projectionPoint_l2IntervalBox_tendsto_toWeakSpace (C := fun _ : I ↦ Set.Ici (0 : ℝ))
    (fun _ ↦ Set.self_mem_Ici) (fun _ ↦ isClosed_Ici) (fun _ ↦ convex_Ici 0) hx
  simpa only [hbox, projectionPoint_l2PositiveOrthant_eq_positivePart] using h

/-- Example 29.30 (2): in `ℓ²(I, ℝ)` with `K = ℓ²₊(I)`, weak convergence of a sequence implies weak
convergence of its projected sequence under the metric projection onto `K`. -/
  theorem l2PositiveOrthant_projection_tendsto_toWeakSpace
      {xSeq : ℕ → ℓ²(I, ℝ)} {x : ℓ²(I, ℝ)}
      (hx : Tendsto (fun n ↦ toWeakSpace ℝ (ℓ²(I, ℝ)) (xSeq n)) atTop
        (𝓝 (toWeakSpace ℝ (ℓ²(I, ℝ)) x))) :
      Tendsto (fun n ↦ toWeakSpace ℝ (ℓ²(I, ℝ)) (P_K (xSeq n))) atTop
        (𝓝 (toWeakSpace ℝ (ℓ²(I, ℝ)) (P_K x))) := by
    simpa [projectionPoint_l2PositiveOrthant_eq_positivePart] using
    l2PositivePart_tendsto_toWeakSpace hx

end
