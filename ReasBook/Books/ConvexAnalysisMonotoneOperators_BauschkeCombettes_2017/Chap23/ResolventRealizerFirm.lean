/-
Authors: Yifan Bai, Zichen Wang, Zaiwen Wen
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: optpku/ReasBook@27b1884b425e21534fa998f6ea571f578671cc34:ReasBook/Books/ConvexAnalysisMonotoneOperators_BauschkeCombettes_2017/README.md (Contributors).
-/

import ConvexAnalysisMonotoneOperators_BauschkeCombettes_2017.Chap04.Definition_4_1
import ConvexAnalysisMonotoneOperators_BauschkeCombettes_2017.Chap23.ResolventRealizer

open scoped InnerProductSpace Pointwise SetValuedOperator
open ERealFunction

universe u

namespace SetValuedOperator

section SingleValuedBridges

variable {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

/-- Every canonical resolvent realizer of a maximally monotone operator is firmly nonexpansive on
`Set.univ` in the Chapter 4 ambient self-map sense. -/
theorem resolventMap_firmlyNonexpansiveOn_univ
    (A : SetValuedOperator H H) (hA : Maximal IsMonotone A) (γ : PosReal) :
    AmbientFirmlyNonexpansiveOn (Set.univ : Set H) (resolventMap A hA γ) := by
  rw [ambientFirmlyNonexpansiveOn_iff]
  intro x _ y _
  let tx := resolventMap A hA γ x
  let ty := resolventMap A hA γ y
  have htx : tx ∈ J[((γ : ℝ) • A)] x := by
    rw [resolvent_smul_eq_singleton_resolventMap_of_maximal A hA γ x]
    simp [tx]
  have hty : ty ∈ J[((γ : ℝ) • A)] y := by
    rw [resolvent_smul_eq_singleton_resolventMap_of_maximal A hA γ y]
    simp [ty]
  have htx_graph : (tx, (γ : ℝ)⁻¹ • (x - tx)) ∈ gra A := by
    simpa [mem_graph, smul_sub] using (mem_resolvent_smul_iff_mem_graph A γ x tx).1 htx
  have hty_graph : (ty, (γ : ℝ)⁻¹ • (y - ty)) ∈ gra A := by
    simpa [mem_graph, smul_sub] using (mem_resolvent_smul_iff_mem_graph A γ y ty).1 hty
  rw [mem_graph] at htx_graph hty_graph
  have hcross :
      0 ≤
        ⟪tx - ty, ((γ : ℝ)⁻¹ • (x - tx)) - ((γ : ℝ)⁻¹ • (y - ty))⟫_ℝ :=
    (isMonotone_iff A).1 hA.1 htx_graph hty_graph
  have hscaled_cross : 0 ≤ ⟪tx - ty, (x - tx) - (y - ty)⟫_ℝ := by
    have hγinv_pos : 0 < (γ : ℝ)⁻¹ := inv_pos.mpr γ.2
    rw [← smul_sub, real_inner_smul_right] at hcross
    exact nonneg_of_mul_nonneg_right hcross hγinv_pos
  have hdecomp : x - y = (tx - ty) + ((x - tx) - (y - ty)) := by
    abel
  have hnorm :
      ‖x - y‖ ^ 2 =
        ‖tx - ty‖ ^ 2 +
          2 * ⟪tx - ty, (x - tx) - (y - ty)⟫_ℝ +
            ‖(x - tx) - (y - ty)‖ ^ 2 := by
    simpa [hdecomp] using norm_add_sq_real (tx - ty) ((x - tx) - (y - ty))
  nlinarith

end SingleValuedBridges

end SetValuedOperator
