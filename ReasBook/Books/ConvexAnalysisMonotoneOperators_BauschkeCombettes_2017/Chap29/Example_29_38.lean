/-
Authors: Yifan Bai, Zichen Wang, Zaiwen Wen
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: optpku/ReasBook@27b1884b425e21534fa998f6ea571f578671cc34:ReasBook/Books/ConvexAnalysisMonotoneOperators_BauschkeCombettes_2017/README.md (Contributors).
-/

import ConvexAnalysisMonotoneOperators_BauschkeCombettes_2017.Chap03.Definition_3_8
import ConvexAnalysisMonotoneOperators_BauschkeCombettes_2017.Chap03.Theorem_3_16_1
import ConvexAnalysisMonotoneOperators_BauschkeCombettes_2017.Chap07.Definition_7_14
import ConvexAnalysisMonotoneOperators_BauschkeCombettes_2017.Chap07.Proposition_7_16
import ConvexAnalysisMonotoneOperators_BauschkeCombettes_2017.Chap08.Proposition_8_17
import ConvexAnalysisMonotoneOperators_BauschkeCombettes_2017.Chap12.Proposition_12_15
import ConvexAnalysisMonotoneOperators_BauschkeCombettes_2017.Chap29.Proposition_29_37

open scoped InnerProductSpace Set
open ERealFunction

universe u

section

variable {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
variable {C : Set H}
variable (hC_nonempty : C.Nonempty) (hC_closed : IsClosed C) (hC_convex : Convex ℝ C)

local notation "hC" =>
  isChebyshev_of_nonempty_isClosed_convex hC_nonempty hC_closed hC_convex

local notation "hCpolar" =>
  isChebyshev_of_nonempty_isClosed_convex
    (Exists.intro 0 (Set.zero_mem_polarSet C))
    (Set.polarSet_isClosed C)
    (Set.polarSet_convex C)

/-- The scalar equation in Example 29.38 for a positive parameter `ν ∈ ℝ_{++}`. -/
def SatisfiesPolarProjectionEquation
    (hC_nonempty : C.Nonempty) (hC_closed : IsClosed C) (hC_convex : Convex ℝ C)
    (z : H) (ν : PosReal) : Prop :=
  let pC := P[C, isChebyshev_of_nonempty_isClosed_convex hC_nonempty hC_closed hC_convex]
  (ν : ℝ) =
    ⟪z - (ν : ℝ) • pC (((ν : ℝ)⁻¹) • z),
      (ν : ℝ) • pC (((ν : ℝ)⁻¹) • z)⟫_ℝ

/-- A positive parameter solves the scalar equation of Example 29.38 exactly when it satisfies the
defining inner-product identity. -/
@[simp] theorem satisfiesPolarProjectionEquation_iff (z : H) (ν : PosReal) :
    SatisfiesPolarProjectionEquation hC_nonempty hC_closed hC_convex z ν ↔
      (ν : ℝ) = ⟪z - (ν : ℝ) • P[C, hC] (((ν : ℝ)⁻¹) • z),
        (ν : ℝ) • P[C, hC] (((ν : ℝ)⁻¹) • z)⟫_ℝ :=
  Iff.rfl

/-- Helper for Example 29.38: at `q = z - ν • P_C (ν⁻¹ • z)` the functional `⟪·, q⟫` is maximized
over `C` by the projection `P_C (ν⁻¹ • z)`. -/
private lemma inner_le_inner_projectionPoint (z : H) (ν : PosReal) {y : H} (hy : y ∈ C) :
    ⟪y, z - (ν : ℝ) • P[C, hC] (((ν : ℝ)⁻¹) • z)⟫_ℝ ≤
      ⟪P[C, hC] (((ν : ℝ)⁻¹) • z), z - (ν : ℝ) • P[C, hC] (((ν : ℝ)⁻¹) • z)⟫_ℝ := by
  obtain ⟨p, hp⟩ : ∃ p, p = P[C, hC] (((ν : ℝ)⁻¹) • z) := ⟨_, rfl⟩
  rw [← hp]
  have h := ((eq_projectionPoint_iff_mem_and_inner_sub_right_nonpos hC hC_convex).1 hp).2 y hy
  have hscale : z - (ν : ℝ) • p = (ν : ℝ) • ((ν : ℝ)⁻¹ • z - p) := by
    rw [smul_sub, smul_inv_smul₀ (ne_of_gt ν.2)]
  rw [← sub_nonpos, ← inner_sub_left, hscale, real_inner_smul_right]
  exact mul_nonpos_of_nonneg_of_nonpos ν.2.le h

/-- Helper for Example 29.38: every positive solution of the scalar equation gives the projection
onto the polar set. -/
private lemma projectionPoint_polarSet_eq_of_projectionEquation {z : H} {ν : PosReal}
    (hν : SatisfiesPolarProjectionEquation hC_nonempty hC_closed hC_convex z ν) :
    P[Cᵒ⊙, hCpolar] z = z - (ν : ℝ) • P[C, hC] (((ν : ℝ)⁻¹) • z) := by
  have hmax := fun y hy ↦
    inner_le_inner_projectionPoint hC_nonempty hC_closed hC_convex z ν (y := y) hy
  have hpC := projectionPoint_mem C hC (((ν : ℝ)⁻¹) • z)
  rw [satisfiesPolarProjectionEquation_iff] at hν
  obtain ⟨p, hp⟩ : ∃ p, p = P[C, hC] (((ν : ℝ)⁻¹) • z) := ⟨_, rfl⟩
  rw [← hp] at hmax hpC hν ⊢
  -- The scalar equation says that the maximum of `⟪·, q⟫` over `C` is `1`.
  have hone : ⟪p, z - (ν : ℝ) • p⟫_ℝ = 1 := by
    rw [real_inner_smul_right, real_inner_comm] at hν
    exact mul_left_cancel₀ (ne_of_gt ν.2) (hν.symm.trans (mul_one _).symm)
  refine ((eq_projectionPoint_iff_mem_and_inner_sub_right_nonpos hCpolar
    (Set.polarSet_convex C)).2 ⟨?_, fun w hw ↦ ?_⟩).symm
  · exact Set.mem_polarSet_iff_forall_inner_le_one.2 fun y hy ↦ (hmax y hy).trans hone.le
  · have hwp := Set.mem_polarSet_iff_forall_inner_le_one.1 hw p hpC
    rw [sub_sub_cancel, real_inner_smul_right, inner_sub_left, real_inner_comm p w,
      real_inner_comm p (z - (ν : ℝ) • p), hone]
    exact mul_nonpos_of_nonneg_of_nonpos ν.2.le (sub_nonpos.2 hwp)

/-- Helper for Example 29.38: every positive solution of the scalar equation is determined by the
projection onto the polar set. -/
private lemma eq_inner_projectionPoint_polarSet_of_projectionEquation {z : H} {ν : PosReal}
    (hν : SatisfiesPolarProjectionEquation hC_nonempty hC_closed hC_convex z ν) :
    (ν : ℝ) = ⟪P[Cᵒ⊙, hCpolar] z, z - P[Cᵒ⊙, hCpolar] z⟫_ℝ := by
  rw [projectionPoint_polarSet_eq_of_projectionEquation hC_nonempty hC_closed hC_convex hν,
    sub_sub_cancel]
  exact hν

omit [CompleteSpace H] in
/-- Helper for Example 29.38: a nonempty bounded set has a finite support function, which is
continuous and convex. -/
private lemma exists_real_supportFunction (hC_nonempty : C.Nonempty)
    (hC_bounded : Bornology.IsBounded C) :
    ∃ s : H → ℝ, Continuous s ∧ _root_.ConvexOn ℝ Set.univ s ∧
      (∀ y ∈ C, ∀ u, ⟪y, u⟫_ℝ ≤ s u) ∧ ∀ u M, (∀ y ∈ C, ⟪y, u⟫_ℝ ≤ M) → s u ≤ M := by
  obtain ⟨R, hR⟩ := hC_bounded.exists_norm_le
  have hbound : ∀ y ∈ C, ∀ u, ⟪y, u⟫_ℝ ≤ R * ‖u‖ := fun y hy u ↦
    (real_inner_le_norm y u).trans (mul_le_mul_of_nonneg_right (hR y hy) (norm_nonneg u))
  have hle : ∀ y ∈ C, ∀ u, ⟪y, u⟫_ℝ ≤ sSup ((fun y ↦ ⟪y, u⟫_ℝ) '' C) := fun y hy u ↦
    le_csSup ⟨R * ‖u‖, by rintro _ ⟨y, hy, rfl⟩; exact hbound y hy u⟩ ⟨y, hy, rfl⟩
  have hsup : ∀ u M, (∀ y ∈ C, ⟪y, u⟫_ℝ ≤ M) → sSup ((fun y ↦ ⟪y, u⟫_ℝ) '' C) ≤ M :=
    fun u M hM ↦ csSup_le (hC_nonempty.image _) (by rintro _ ⟨y, hy, rfl⟩; exact hM y hy)
  refine ⟨fun u ↦ sSup ((fun y ↦ ⟪y, u⟫_ℝ) '' C), ?_, ?_, hle, hsup⟩
  · refine (LipschitzWith.of_le_add_mul' R fun u v ↦ hsup u _ fun y hy ↦ ?_).continuous
    have hsplit : ⟪y, u⟫_ℝ = ⟪y, v⟫_ℝ + ⟪y, u - v⟫_ℝ := by rw [inner_sub_right]; ring
    rw [hsplit, dist_eq_norm]
    exact add_le_add (hle y hy v) (hbound y hy (u - v))
  · refine ⟨convex_univ, fun u _ v _ a b ha hb _ ↦ hsup _ _ fun y hy ↦ ?_⟩
    rw [inner_add_right, real_inner_smul_right, real_inner_smul_right]
    exact add_le_add (mul_le_mul_of_nonneg_left (hle y hy u) ha)
      (mul_le_mul_of_nonneg_left (hle y hy v) hb)

/-- Example 29.38 (1): if `C` is a nonempty bounded closed convex subset of a real Hilbert space
and `z ∉ Cᵒ⊙`, then the scalar equation
`ν = ⟪z - ν • P[C, hC] ((ν : ℝ)⁻¹ • z),
ν • P[C, hC] ((ν : ℝ)⁻¹ • z)⟫_ℝ` has a unique solution
`ν ∈ ℝ_{++}`. -/
theorem existsUnique_posReal_projectionEquation_of_not_mem_polarSet
    (hC_bounded : Bornology.IsBounded C) {z : H} (hz : z ∉ Cᵒ⊙) :
    ∃! ν : PosReal,
      SatisfiesPolarProjectionEquation hC_nonempty hC_closed hC_convex z ν := by
  -- The polar set is the level set `s ≤ 1` of the support function `s`; use Proposition 29.37.
  obtain ⟨s, hs_cont, hs_conv, hs_le, hs_sup⟩ :=
    exists_real_supportFunction hC_nonempty hC_bounded
  have hΓ : s.toEReal ∈ Γ₀(H) :=
    real_toEReal_mem_gammaZero_of_continuous_convexOn_univ s hs_cont hs_conv
  have hsub : lowerLevelSet s.toEReal.asEReal 1 ⊆ interior (effectiveDomain s.toEReal) := by
    rw [Function.effectiveDomain_toEReal, interior_univ]
    exact Set.subset_univ _
  have hlevel : ((1 : ℝ) : EReal) ∈
      Set.Ioo (sInf (Set.range s.toEReal.asEReal)) (s.toEReal.asEReal z) := by
    refine ⟨(sInf_le (Set.mem_range_self 0)).trans_lt (EReal.coe_lt_coe_iff.2 ?_),
      EReal.coe_lt_coe_iff.2 ?_⟩
    · exact (hs_sup 0 0 fun y _ ↦ (inner_zero_right y).le).trans_lt one_pos
    · by_contra! h
      exact hz (Set.mem_polarSet_iff_forall_inner_le_one.2 fun y hy ↦ (hs_le y hy z).trans h)
  obtain ⟨ν, hν⟩ :=
    exists_posReal_prox_eq_level_of_lowerLevelSet_subset_interior_effectiveDomain hΓ hlevel hsub
  have hmax := fun y hy ↦
    inner_le_inner_projectionPoint hC_nonempty hC_closed hC_convex z ν (y := y) hy
  have hpC := projectionPoint_mem C hC (((ν : ℝ)⁻¹) • z)
  have heq : SatisfiesPolarProjectionEquation hC_nonempty hC_closed hC_convex z ν := by
    rw [satisfiesPolarProjectionEquation_iff]
    obtain ⟨p, hp⟩ : ∃ p, p = P[C, hC] (((ν : ℝ)⁻¹) • z) := ⟨_, rfl⟩
    rw [← hp] at hmax hpC ⊢
    obtain ⟨q, hq⟩ : ∃ q, q = z - (ν : ℝ) • p := ⟨_, rfl⟩
    rw [← hq] at hmax ⊢
    have hsq : s q = ⟪p, q⟫_ℝ := le_antisymm (hs_sup q _ hmax) (hs_le p hpC q)
    -- `q` is the proximal point `Prox_{ν s} z`.
    have hprox : q = Prox[ν, s.toEReal, hΓ] z := by
      refine (eq_proximityOperator_iff_sub_mem_subdifferential
        (smul_mem_gammaZero _ hΓ ν) z q).2 ?_
      rw [mem_subdifferential_iff]
      intro y
      have hreal : ⟪y - q, z - q⟫_ℝ + (ν : ℝ) * s q ≤ (ν : ℝ) * s y := by
        have hzq : z - q = (ν : ℝ) • p := by rw [hq, sub_sub_cancel]
        rw [hzq, real_inner_smul_right, inner_sub_left, hsq, real_inner_comm p q, ← mul_add,
          sub_add_cancel, real_inner_comm p y]
        exact mul_le_mul_of_nonneg_left (hs_le p hpC y) ν.2.le
      change (⟪y - q, z - q⟫_ℝ : EReal) + ((ν : ℝ) : EReal) * ((s q : ℝ) : EReal) ≤
        ((ν : ℝ) : EReal) * ((s y : ℝ) : EReal)
      exact_mod_cast hreal
    rw [← hprox] at hν
    have hone : s q = 1 := EReal.coe_injective hν
    rw [real_inner_smul_right, real_inner_comm, ← hsq, hone, mul_one]
  refine ⟨ν, heq, fun μ hμ ↦ Subtype.ext ?_⟩
  exact (eq_inner_projectionPoint_polarSet_of_projectionEquation hC_nonempty hC_closed hC_convex
    hμ).trans (eq_inner_projectionPoint_polarSet_of_projectionEquation hC_nonempty hC_closed
      hC_convex heq).symm

/-- Example 29.38 (2): if `ν̄` is the unique positive solution of the scalar equation, then
`P[Cᵒ⊙, hCpolar] z = z - ν̄ • P[C, hC] (ν̄⁻¹ • z)`. -/
theorem projectionPoint_polarSet_eq_sub_smul_projectionPoint_of_projectionEquation
    {z : H} {νbar : PosReal}
    (hνbar : SatisfiesPolarProjectionEquation hC_nonempty hC_closed hC_convex z νbar)
    (hνbar_unique :
      ∀ ν : PosReal,
        SatisfiesPolarProjectionEquation hC_nonempty hC_closed hC_convex z ν → ν = νbar) :
    P[Cᵒ⊙, hCpolar] z = z - (νbar : ℝ) • P[C, hC] (((νbar : ℝ)⁻¹) • z) :=
  projectionPoint_polarSet_eq_of_projectionEquation hC_nonempty hC_closed hC_convex hνbar

/-- Example 29.38 (3): if `ν̄` is the unique positive solution of the scalar equation, then
`ν̄ = ⟪P[Cᵒ⊙, hCpolar] z, z - P[Cᵒ⊙, hCpolar] z⟫_ℝ`. -/
theorem eq_real_inner_projectionPoint_polarSet_residual_of_projectionEquation
    {z : H} {νbar : PosReal}
    (hνbar : SatisfiesPolarProjectionEquation hC_nonempty hC_closed hC_convex z νbar)
    (hνbar_unique :
      ∀ ν : PosReal,
        SatisfiesPolarProjectionEquation hC_nonempty hC_closed hC_convex z ν → ν = νbar) :
    (νbar : ℝ) = ⟪P[Cᵒ⊙, hCpolar] z, z - P[Cᵒ⊙, hCpolar] z⟫_ℝ :=
  eq_inner_projectionPoint_polarSet_of_projectionEquation hC_nonempty hC_closed hC_convex hνbar

end
