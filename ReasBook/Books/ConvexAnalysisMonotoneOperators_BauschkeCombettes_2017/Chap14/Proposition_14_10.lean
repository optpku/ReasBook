/-
Authors: Yifan Bai, Zichen Wang, Zaiwen Wen
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: optpku/ReasBook@27b1884b425e21534fa998f6ea571f578671cc34:ReasBook/Books/ConvexAnalysisMonotoneOperators_BauschkeCombettes_2017/README.md (Contributors).
-/

import Mathlib
import ConvexAnalysisMonotoneOperators_BauschkeCombettes_2017.Chap13.Definition_13_34
import ConvexAnalysisMonotoneOperators_BauschkeCombettes_2017.Chap14.Definition_14_6

noncomputable section

universe u

namespace ERealFunction

open WithLp

variable {H : Type u}

section ProximalAverage

variable [NormedAddCommGroup H] [Module ℝ H]

attribute [-instance] Prod.toNorm Prod.seminormedAddCommGroup Prod.normedAddCommGroup
attribute [-instance] Prod.pseudoMetricSpaceMax

local instance prod_normedAddCommGroup_l2_14_10 : NormedAddCommGroup (H × H) :=
  WithLp.normedAddCommGroupToProd 2 H H

-- Proof sketch: unfold `ᵀ` and `pav`, then rewrite the defining infimum by swapping both
-- coordinates in the base point and in the integration variable.
/-- Proposition 14.10: on `H × H`, transpose `ᵀ` commutes with the proximal average computed in
the textbook `ℓ²` product geometry. -/
theorem proximalAverage_transpose
    (F G : (H × H) → Set.Ioi (⊥ : EReal)) :
    (pav(F, G))ᵀ = pav(Fᵀ, Gᵀ) := by
  ext ⟨u, x⟩
  rw [transpose_apply, proximalAverage_apply_eq_iInf_parameterized,
    proximalAverage_apply_eq_iInf_parameterized]
  refine (Equiv.prodComm H H).iInf_congr fun ⟨a, b⟩ ↦ ?_
  simp only [proximalAverageKernel_apply, Equiv.prodComm_apply, Prod.swap_prod_mk]
  have hnorm : ‖(b, a) - ((2 : ℝ) • (u, x) - (b, a))‖ ^ 2 =
      ‖(a, b) - ((2 : ℝ) • (x, u) - (a, b))‖ ^ 2 := by
    change ‖(b - ((2 : ℝ) • u - b), a - ((2 : ℝ) • x - a))‖ ^ 2 =
      ‖(a - ((2 : ℝ) • x - a), b - ((2 : ℝ) • u - b))‖ ^ 2
    rw [show ‖(b - ((2 : ℝ) • u - b), a - ((2 : ℝ) • x - a))‖ =
        ‖toLp 2 (b - ((2 : ℝ) • u - b), a - ((2 : ℝ) • x - a))‖ by rfl,
      show ‖(a - ((2 : ℝ) • x - a), b - ((2 : ℝ) • u - b))‖ =
        ‖toLp 2 (a - ((2 : ℝ) • x - a), b - ((2 : ℝ) • u - b))‖ by rfl,
      prod_norm_sq_eq_of_L2, prod_norm_sq_eq_of_L2]
    exact add_comm _ _
  change
    ((1 / 2 : ℝ) : EReal) * (F (a, b) : EReal) +
        ((1 / 2 : ℝ) : EReal) * (G ((2 : ℝ) • x - a, (2 : ℝ) • u - b) : EReal) +
        ((((1 / 8 : ℝ) * ‖(b, a) - ((2 : ℝ) • (u, x) - (b, a))‖ ^ 2 : ℝ) : EReal)) =
      ((1 / 2 : ℝ) : EReal) * (F (a, b) : EReal) +
        ((1 / 2 : ℝ) : EReal) * (G ((2 : ℝ) • x - a, (2 : ℝ) • u - b) : EReal) +
        ((((1 / 8 : ℝ) * ‖(a, b) - ((2 : ℝ) • (x, u) - (a, b))‖ ^ 2 : ℝ) : EReal))
  rw [hnorm]

end ProximalAverage

end ERealFunction
