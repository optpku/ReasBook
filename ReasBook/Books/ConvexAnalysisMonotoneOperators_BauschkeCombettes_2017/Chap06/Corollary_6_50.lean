/-
Authors: Yifan Bai, Zichen Wang, Zaiwen Wen
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: optpku/ReasBook@27b1884b425e21534fa998f6ea571f578671cc34:ReasBook/Books/ConvexAnalysisMonotoneOperators_BauschkeCombettes_2017/README.md (Contributors).
-/

import Mathlib
import ConvexAnalysisMonotoneOperators_BauschkeCombettes_2017.Chap06.Corollary_6_34
import ConvexAnalysisMonotoneOperators_BauschkeCombettes_2017.Chap06.Proposition_6_49

universe u

namespace Set

section

variable {𝓗 : Type u} [NormedAddCommGroup 𝓗] [InnerProductSpace ℝ 𝓗] [CompleteSpace 𝓗]

open scoped Pointwise

omit [CompleteSpace 𝓗] in
/-- Corollary 6.50: the recession cone of a nonempty closed convex cone in a real Hilbert space
equals the cone itself. -/
theorem recessionCone_eq_self_of_nonempty_isClosed_convex_isCone {K : Set 𝓗}
    (hK_nonempty : K.Nonempty) (hK_closed : IsClosed K) (hK_convex : Convex ℝ K)
    (hK_cone : IsCone K) :
    rec K = K := by
  -- In this workspace Proposition 6.49 exposes the source polar cone only
  -- through a private local definition, so we realize the same corollary through the equivalent
  -- additive characterization of a convex cone.
  have hK_pos : ∀ x ∈ K, ∀ a : ℝ, 0 < a → a • x ∈ K := by
    intro x hx a ha
    have hmem : a • x ∈ (Set.Ioi (0 : ℝ) : Set ℝ) • K :=
      Set.mem_smul.mpr ⟨a, ha, x, hx, rfl⟩
    exact (Set.isCone_iff_nonneg_smul_mem.mp hK_cone).symm ▸ hmem
  obtain ⟨x, hx⟩ := hK_nonempty
  have h0 : (0 : 𝓗) ∈ K := by
    -- A nonempty closed positive-scalar cone contains the origin via `(1 / (n + 1)) • x → 0`.
    have hseq : ∀ n : ℕ, (((n : ℝ) + 1)⁻¹ • x) ∈ K := fun n ↦
      hK_pos x hx ((n : ℝ) + 1)⁻¹ (by positivity)
    have hlim :
        Filter.Tendsto (fun n : ℕ ↦ ((n : ℝ) + 1)⁻¹ • x) Filter.atTop (nhds ((0 : ℝ) • x)) :=
      (tendsto_inv_atTop_zero.comp
        (Filter.tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop)).smul_const x
    rw [zero_smul] at hlim
    exact hK_closed.mem_of_tendsto hlim (Filter.Eventually.of_forall hseq)
  have hAdd : K + K ⊆ K := (Convex.isCone_iff_add_subset hK_convex h0).mp hK_cone
  -- Prove both inclusions: recession vectors preserve `K` under translation, and elements of a
  -- cone translate `K` into itself because the cone is additively closed.
  refine Set.Subset.antisymm ?_ ?_
  · intro y hy
    rw [Set.mem_recessionCone_iff] at hy
    have hy0 : y + 0 ∈ ({y} : Set 𝓗) + K := by
      exact Set.mem_add.2 ⟨y, by simp, 0, h0, by simp⟩
    simpa using hy hy0
  · intro y hy
    rw [Set.mem_recessionCone_iff]
    intro z hz
    rcases Set.mem_add.1 hz with ⟨u, hu, v, hv, huv⟩
    have hu' : u = y := by
      simpa using hu
    subst u
    -- Additive closure of the cone sends `y + v` back to `K`.
    simpa [huv] using hAdd (Set.mem_add.2 ⟨y, hy, v, hv, rfl⟩)

end

end Set
