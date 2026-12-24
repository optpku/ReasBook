/-
Authors: Yifan Bai, Zichen Wang, Zaiwen Wen
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: optpku/ReasBook@27b1884b425e21534fa998f6ea571f578671cc34:ReasBook/Books/ConvexAnalysisMonotoneOperators_BauschkeCombettes_2017/README.md (Contributors).
-/

import ConvexAnalysisMonotoneOperators_BauschkeCombettes_2017.Chap22.Definition_22_1
import ConvexAnalysisMonotoneOperators_BauschkeCombettes_2017.Chap23.Definition_23_1
import ConvexAnalysisMonotoneOperators_BauschkeCombettes_2017.Chap23.Proposition_23_2

open scoped InnerProductSpace Pointwise SetValuedOperator
open ERealFunction

universe u

namespace SetValuedOperator

variable {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

namespace IsUniformlyMonotone

/-- Helper for Proposition 23.12: fixing `γ = 1` in Proposition 23.2 identifies resolvent
witnesses with residual memberships `x - p ∈ A p`. -/
private theorem mem_resolvent_iff_residual_mem
    {A : SetValuedOperator H H} {x p : H} :
    p ∈ J[A] x ↔ x - p ∈ A p := by
  -- Specialize Proposition 23.2 to the unscaled resolvent.
  simpa using (mem_resolvent_smul_iff_sub_mem_smul A (1 : PosReal) x p)

/-- Helper for Proposition 23.12: the residual pairing from the uniform monotonicity inequality
rewrites to the textbook resolvent pairing after adding `‖p - q‖²`. -/
private theorem residual_pairing_add_eq
    {x y p q : H} :
    ‖p - q‖ ^ 2 + ⟪p - q, (x - p) - (y - q)⟫_ℝ = ⟪x - y, p - q⟫_ℝ := by
  let d : H := p - q
  have hsub : (x - p) - (y - q) = (x - y) - d := by
    dsimp [d]
    abel_nf
  -- Normalize the residual difference and collapse the quadratic correction term.
  calc
    ‖p - q‖ ^ 2 + ⟪p - q, (x - p) - (y - q)⟫_ℝ
        = ‖d‖ ^ 2 + ⟪d, (x - y) - d⟫_ℝ := by
          simp [d, hsub]
    _ = ‖d‖ ^ 2 + (⟪d, x - y⟫_ℝ - ‖d‖ ^ 2) := by
          rw [inner_sub_right, real_inner_self_eq_norm_sq]
    _ = ⟪d, x - y⟫_ℝ := by
          ring
    _ = ⟪x - y, d⟫_ℝ := by
          rw [real_inner_comm]
    _ = ⟪x - y, p - q⟫_ℝ := by
          simp [d]

/-- Proposition 23.12: if `A` is uniformly monotone with modulus `φ`, then any resolvent witnesses
`p ∈ J[A] x` and `q ∈ J[A] y` satisfy the source inequality `(23.13)`,
`‖p - q‖^2 + φ ‖p - q‖₊ ≤ ⟪x - y, p - q⟫_ℝ`. This is the textbook statement with explicit
witnesses replacing the single-valued notation `J_A x` and `J_A y`. -/
theorem resolvent_ineq
    {A : SetValuedOperator H H} {φ : NNReal → EReal} (hA : A.IsUniformlyMonotone φ)
    {x y p q : H} (hp : p ∈ J[A] x) (hq : q ∈ J[A] y) :
    ((‖p - q‖ ^ 2 : ℝ) : EReal) + φ ‖p - q‖₊ ≤ (⟪x - y, p - q⟫_ℝ : EReal) := by
  -- Convert the resolvent witnesses directly into the residual memberships used by monotonicity.
  have hpA : x - p ∈ A p :=
    (mem_resolvent_iff_residual_mem).1 hp
  have hqA : y - q ∈ A q :=
    (mem_resolvent_iff_residual_mem).1 hq
  have hmono :
      φ ‖p - q‖₊ ≤ (⟪p - q, (x - p) - (y - q)⟫_ℝ : EReal) :=
    hA.ineq hpA hqA
  have hsum :
      ((‖p - q‖ ^ 2 : ℝ) : EReal) + φ ‖p - q‖₊ ≤
        ((‖p - q‖ ^ 2 : ℝ) : EReal) + (⟪p - q, (x - p) - (y - q)⟫_ℝ : EReal) := by
    exact add_le_add_right hmono (((‖p - q‖ ^ 2 : ℝ) : EReal))
  have hrewrite :
      ((‖p - q‖ ^ 2 : ℝ) : EReal) + (⟪p - q, (x - p) - (y - q)⟫_ℝ : EReal) =
        (⟪x - y, p - q⟫_ℝ : EReal) := by
    rw [← EReal.coe_add]
    exact congrArg (fun t : ℝ ↦ (t : EReal))
      (residual_pairing_add_eq (x := x) (y := y) (p := p) (q := q))
  -- The residual formulation is exactly the source proof after these witness rewrites.
  calc
    ((‖p - q‖ ^ 2 : ℝ) : EReal) + φ ‖p - q‖₊
        ≤ ((‖p - q‖ ^ 2 : ℝ) : EReal) + (⟪p - q, (x - p) - (y - q)⟫_ℝ : EReal) := hsum
    _ = (⟪x - y, p - q⟫_ℝ : EReal) := hrewrite

end IsUniformlyMonotone

end SetValuedOperator
