/-
Authors: Yifan Bai, Zichen Wang, Zaiwen Wen
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: optpku/ReasBook@27b1884b425e21534fa998f6ea571f578671cc34:ReasBook/Books/ConvexAnalysisMonotoneOperators_BauschkeCombettes_2017/README.md (Contributors).
-/

import Mathlib
import ConvexAnalysisMonotoneOperators_BauschkeCombettes_2017.Chap15.Theorem_15_27
import ConvexAnalysisMonotoneOperators_BauschkeCombettes_2017.Chap16.Proposition_16_42

open Set
open scoped InnerProductSpace Pointwise

universe u v

namespace ERealFunction

open ContinuousLinearMap

section SubdifferentialCalculus

variable {H : Type u} {K : Type v}
variable [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
variable [NormedAddCommGroup K] [InnerProductSpace ℝ K] [CompleteSpace K]

-- Proof sketch: each of the three qualification conditions lets Theorem 15.27 split the conjugate
-- of `f + g ∘ L` with attainment; a subgradient of `f + g ∘ L` then splits as in Proposition 16.42.
/-- Theorem 16.47: let `f ∈ Γ₀(H)`, `g ∈ Γ₀(K)` and `L : H →L[ℝ] K`, and suppose that one of the
following holds:
(i) `0 ∈ sri (dom g - L (dom f))`;
(ii) `K` is finite-dimensional, `g` is polyhedral, and `dom g ∩ ri L (dom f) ≠ ∅`;
(iii) `H` and `K` are finite-dimensional, `f` and `g` are polyhedral, and `dom g ∩ L (dom f) ≠ ∅`.
Then `∂ (f + g ∘ L) = ∂ f + L^* ∘ ∂ g ∘ L`, where the last summand is
`ERealFunction.ContinuousLinearMap.adjointImageSubdifferential L g`. -/
theorem subdifferential_add_comp_eq_add_adjoint_image
    {f : H → Set.Ioi (⊥ : EReal)} (hf : f ∈ Γ₀(H))
    {g : K → Set.Ioi (⊥ : EReal)} (hg : g ∈ Γ₀(K))
    (L : H →L[ℝ] K)
    (hregular :
      (0 : K) ∈ sri (effectiveDomain g - L '' effectiveDomain f) ∨
        (FiniteDimensional ℝ K ∧ Polyhedral g.asEReal ∧
          (effectiveDomain g ∩ ri (L '' effectiveDomain f)).Nonempty) ∨
        (FiniteDimensional ℝ K ∧ Polyhedral g.asEReal ∧
          FiniteDimensional ℝ H ∧ Polyhedral f.asEReal ∧
          (effectiveDomain g ∩ L '' effectiveDomain f).Nonempty)) :
    ∂ (f + g ∘ L) = (∂ f) + adjointImageSubdifferential L g := by
  have hdom : (L '' effectiveDomain f ∩ effectiveDomain g).Nonempty := by
    rcases hregular with hsri | ⟨_, _, y, hyg, hyri⟩ | ⟨_, _, _, _, y, hyg, hyf⟩
    · rcases Set.mem_strongRelativeInterior_iff.mp hsri with ⟨hzero, _⟩
      rcases Set.mem_sub.mp hzero with ⟨y, hy, z, hz, hyz⟩
      rcases hz with ⟨x, hx, rfl⟩
      refine ⟨L x, ?_, ?_⟩
      · exact ⟨x, hx, rfl⟩
      · simpa [sub_eq_zero.mp hyz] using hy
    · exact ⟨y, (Set.mem_relativeInterior_iff.mp hyri).1, hyg⟩
    · exact ⟨y, hyf, hyg⟩
  have hdom_add_comp : (effectiveDomain (f + g ∘ L)).Nonempty := by
    rcases hdom with ⟨_, ⟨x0, hx0, rfl⟩, hy0⟩
    refine ⟨x0, ?_⟩
    rw [mem_effectiveDomain_iff]
    exact EReal.add_lt_top (ne_of_lt (mem_effectiveDomain_iff.mp hx0))
      (ne_of_lt (mem_effectiveDomain_iff.mp hy0))
  ext x u
  constructor
  · intro hu
    have hfy_comp :
        ((f x : EReal) + (g (L x) : EReal)) + (compositePrimalObjective f g L)∗ u =
          ((⟪x, u⟫_ℝ : ℝ) : EReal) := by
      have h := (mem_subdifferential_iff_fenchel_young_eq (f := f + g ∘ L) hdom_add_comp x u).1 hu
      have hobj : (f + g ∘ L).asEReal = compositePrimalObjective f g L := funext fun _ ↦ rfl
      rw [← hobj]
      exact h
    obtain ⟨v, _, hvEq⟩ :=
      exists_mem_argmin_shiftedCompositeDualObjective_eq_conjugate_addComp_of_regular
        f hf g hg L hregular u
    have hsplit :
        ((f x : EReal) + (g (L x) : EReal)) +
            (f.asEReal∗ (u - L.adjoint v) + g.asEReal∗ v) =
          ((⟪x, u⟫_ℝ : ℝ) : EReal) := by
      rw [← shiftedCompositeDualObjective_apply, ← hvEq]
      exact hfy_comp
    have hfy_f : ((⟪x, u - L.adjoint v⟫_ℝ : ℝ) : EReal) ≤
        (f x : EReal) + f.asEReal∗ (u - L.adjoint v) := by
      have hle : ((⟪x, u - L.adjoint v⟫_ℝ : ℝ) : EReal) - (f x : EReal) ≤
          f.asEReal∗ (u - L.adjoint v) := by
        rw [conjugate_apply]
        exact le_iSup (fun y : H ↦ ((⟪y, u - L.adjoint v⟫_ℝ : ℝ) : EReal) - (f y : EReal)) x
      by_cases hfx : (f x : EReal) = ⊤
      · rw [hfx, EReal.top_add_of_ne_bot (conjugate_ne_bot_of_effectiveDomain_nonempty hf.2.nonempty _)]
        exact le_top
      · rw [add_comm]
        exact (EReal.sub_le_iff_le_add (Or.inl (ne_of_gt (f x).2)) (Or.inl hfx)).1 hle
    have hfy_g : ((⟪L x, v⟫_ℝ : ℝ) : EReal) ≤
        (g (L x) : EReal) + g.asEReal∗ v := by
      have hle : ((⟪L x, v⟫_ℝ : ℝ) : EReal) - (g (L x) : EReal) ≤
          g.asEReal∗ v := by
        rw [conjugate_apply]
        exact le_iSup (fun y : K ↦ ((⟪y, v⟫_ℝ : ℝ) : EReal) - (g y : EReal)) (L x)
      by_cases hgx : (g (L x) : EReal) = ⊤
      · rw [hgx, EReal.top_add_of_ne_bot (conjugate_ne_bot_of_effectiveDomain_nonempty hg.2.nonempty _)]
        exact le_top
      · rw [add_comm]
        exact (EReal.sub_le_iff_le_add (Or.inl (ne_of_gt (g (L x)).2)) (Or.inl hgx)).1 hle
    have hpair : ⟪x, u - L.adjoint v⟫_ℝ + ⟪L x, v⟫_ℝ = ⟪x, u⟫_ℝ := by
      rw [inner_sub_right, ← ContinuousLinearMap.adjoint_inner_right]
      ring
    have hsum :
        ((f x : EReal) + f.asEReal∗ (u - L.adjoint v)) +
            ((g (L x) : EReal) + g.asEReal∗ v) =
          ((⟪x, u - L.adjoint v⟫_ℝ : ℝ) : EReal) + ((⟪L x, v⟫_ℝ : ℝ) : EReal) := by
      rw [← EReal.coe_add, hpair, ← hsplit]
      ac_rfl
    have ha_ne_bot : (f x : EReal) + f.asEReal∗ (u - L.adjoint v) ≠ ⊥ :=
      ne_of_gt (lt_of_lt_of_le (EReal.bot_lt_coe _) hfy_f)
    have hb_ne_bot : (g (L x) : EReal) + g.asEReal∗ v ≠ ⊥ :=
      ne_of_gt (lt_of_lt_of_le (EReal.bot_lt_coe _) hfy_g)
    have ha_ne_top : (f x : EReal) + f.asEReal∗ (u - L.adjoint v) ≠ ⊤ := by
      intro htop
      rw [htop, EReal.top_add_of_ne_bot hb_ne_bot] at hsum
      exact EReal.coe_ne_top _ (by rw [← EReal.coe_add] at hsum; exact hsum.symm)
    have hb_ne_top : (g (L x) : EReal) + g.asEReal∗ v ≠ ⊤ := by
      intro htop
      rw [htop, EReal.add_top_of_ne_bot ha_ne_bot] at hsum
      exact EReal.coe_ne_top _ (by rw [← EReal.coe_add] at hsum; exact hsum.symm)
    have hfy_f_eq : (f x : EReal) + f.asEReal∗ (u - L.adjoint v) =
        ((⟪x, u - L.adjoint v⟫_ℝ : ℝ) : EReal) := by
      apply le_antisymm _ hfy_f
      have h1 : ((f x : EReal) + f.asEReal∗ (u - L.adjoint v)).toReal +
          ((g (L x) : EReal) + g.asEReal∗ v).toReal =
          ⟪x, u - L.adjoint v⟫_ℝ + ⟪L x, v⟫_ℝ := by
        have h := congrArg EReal.toReal hsum
        rw [EReal.toReal_add ha_ne_top ha_ne_bot hb_ne_top hb_ne_bot,
          ← EReal.coe_add, EReal.toReal_coe] at h
        exact h
      have h2 : ⟪L x, v⟫_ℝ ≤ ((g (L x) : EReal) + g.asEReal∗ v).toReal := by
        have := EReal.toReal_le_toReal hfy_g (EReal.coe_ne_bot _) hb_ne_top
        rwa [EReal.toReal_coe] at this
      have hle : ((f x : EReal) + f.asEReal∗ (u - L.adjoint v)).toReal ≤
          ⟪x, u - L.adjoint v⟫_ℝ := by linarith
      rw [← EReal.coe_toReal ha_ne_top ha_ne_bot]
      exact EReal.coe_le_coe hle
    have hfy_g_eq : (g (L x) : EReal) + g.asEReal∗ v =
        ((⟪L x, v⟫_ℝ : ℝ) : EReal) := by
      apply le_antisymm _ hfy_g
      have h1 : ((f x : EReal) + f.asEReal∗ (u - L.adjoint v)).toReal +
          ((g (L x) : EReal) + g.asEReal∗ v).toReal =
          ⟪x, u - L.adjoint v⟫_ℝ + ⟪L x, v⟫_ℝ := by
        have h := congrArg EReal.toReal hsum
        rw [EReal.toReal_add ha_ne_top ha_ne_bot hb_ne_top hb_ne_bot,
          ← EReal.coe_add, EReal.toReal_coe] at h
        exact h
      have h2 : ⟪x, u - L.adjoint v⟫_ℝ ≤
          ((f x : EReal) + f.asEReal∗ (u - L.adjoint v)).toReal := by
        have := EReal.toReal_le_toReal hfy_f (EReal.coe_ne_bot _) ha_ne_top
        rwa [EReal.toReal_coe] at this
      have hle : ((g (L x) : EReal) + g.asEReal∗ v).toReal ≤ ⟪L x, v⟫_ℝ := by linarith
      rw [← EReal.coe_toReal hb_ne_top hb_ne_bot]
      exact EReal.coe_le_coe hle
    have hyf : u - L.adjoint v ∈ (∂ f) x :=
      (mem_subdifferential_iff_fenchel_young_eq (f := f) hf.2.nonempty x (u - L.adjoint v)).2
        hfy_f_eq
    have hvg : v ∈ (∂ g) (L x) :=
      (mem_subdifferential_iff_fenchel_young_eq (f := g) hg.2.nonempty (L x) v).2 hfy_g_eq
    refine Set.mem_add.mpr ⟨u - L.adjoint v, hyf, L.adjoint v, ?_, sub_add_cancel u (L.adjoint v)⟩
    rw [ContinuousLinearMap.adjointImageSubdifferential_apply, Set.mem_image]
    exact ⟨v, hvg, rfl⟩
  · intro hu
    exact subdifferential_add_adjoint_image_subset_subdifferential_add_comp f g L x hu

/-- Theorem 16.47, case (i): the subdifferential sum rule under
`0 ∈ sri (effectiveDomain g - L '' effectiveDomain f)`. -/
theorem subdifferential_add_comp_eq_add_adjoint_image_of_regular
    {f : H → Set.Ioi (⊥ : EReal)} (hf : f ∈ Γ₀(H))
    {g : K → Set.Ioi (⊥ : EReal)} (hg : g ∈ Γ₀(K))
    (L : H →L[ℝ] K)
    (hsri : (0 : K) ∈ sri (effectiveDomain g - L '' effectiveDomain f)) :
    ∂ (f + g ∘ L) = (∂ f) + adjointImageSubdifferential L g :=
  subdifferential_add_comp_eq_add_adjoint_image hf hg L (Or.inl hsri)

end SubdifferentialCalculus

end ERealFunction
