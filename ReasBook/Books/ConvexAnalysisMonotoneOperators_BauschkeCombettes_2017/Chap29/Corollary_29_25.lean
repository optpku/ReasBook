/-
Authors: Yifan Bai, Zichen Wang, Zaiwen Wen
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: optpku/ReasBook@27b1884b425e21534fa998f6ea571f578671cc34:ReasBook/Books/ConvexAnalysisMonotoneOperators_BauschkeCombettes_2017/README.md (Contributors).
-/

import ConvexAnalysisMonotoneOperators_BauschkeCombettes_2017.Chap03.Definition_3_8
import ConvexAnalysisMonotoneOperators_BauschkeCombettes_2017.Chap03.Theorem_3_16_1
import ConvexAnalysisMonotoneOperators_BauschkeCombettes_2017.Chap29.Definition_29_24

open scoped InnerProductSpace

universe u

section

variable {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
variable {x y z : H}

local notation "C" => specialPolyhedronHalfspace x y ∩ specialPolyhedronHalfspace y z
local notation "χ" => specialPolyhedronChi x y z
local notation "ρ" => specialPolyhedronRho x y z
local notation "emptyCase" => ρ = 0 ∧ χ < 0
local notation "feasibleCase" => (ρ = 0 ∧ 0 ≤ χ) ∨ 0 < ρ
local notation "canonicalFeasibleCase" => SpecialPolyhedronQFirstCase x y z ∨ 0 < ρ

/-- Helper for Corollary 29.25: `ρ` is nonnegative, by the Cauchy--Schwarz inequality. -/
private theorem specialPolyhedronRho_nonneg : 0 ≤ ρ := by
  have h := real_inner_mul_inner_self_le (x - y) (y - z)
  rw [real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq] at h
  rw [specialPolyhedronRho_def, specialPolyhedronMu_def, specialPolyhedronNu_def,
    specialPolyhedronChi_def]
  linarith [sq ⟪x - y, y - z⟫_ℝ]

/-- Helper for Corollary 29.25: equality in the Cauchy--Schwarz inequality forces `p` and `r` to be
parallel. -/
private theorem normSq_smul_eq_inner_smul {p r : H}
    (h : ‖p‖ ^ 2 * ‖r‖ ^ 2 - ⟪p, r⟫_ℝ ^ 2 = 0) : ‖r‖ ^ 2 • p = ⟪p, r⟫_ℝ • r := by
  rw [← sub_eq_zero, ← inner_self_eq_zero (𝕜 := ℝ), inner_sub_left, inner_sub_right,
    inner_sub_right]
  simp only [real_inner_smul_left, real_inner_smul_right]
  rw [real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq, real_inner_comm p r]
  linear_combination ‖r‖ ^ 2 * h

/-- Helper for Corollary 29.25: in the feasible case, `Q(x, y, z)` lies in both halfspaces and
satisfies the variational inequality that characterizes the projection of `x` onto their
intersection. The three branches of `Q` are checked separately, using the scalars
`μ = ‖x - y‖ ^ 2`, `ν = ‖y - z‖ ^ 2`, `χ`, and `ρ = μν - χ ^ 2`. -/
private theorem specialPolyhedronQ_spec (hcase : feasibleCase) :
    (⟪specialPolyhedronQ x y z - y, x - y⟫_ℝ ≤ 0 ∧
        ⟪specialPolyhedronQ x y z - z, y - z⟫_ℝ ≤ 0) ∧
      ∀ w : H, ⟪w - y, x - y⟫_ℝ ≤ 0 → ⟪w - z, y - z⟫_ℝ ≤ 0 →
        ⟪w - specialPolyhedronQ x y z, x - specialPolyhedronQ x y z⟫_ℝ ≤ 0 := by
  have hμ : ⟪x - y, x - y⟫_ℝ = specialPolyhedronMu x y := real_inner_self_eq_norm_sq _
  have hν : ⟪y - z, y - z⟫_ℝ = specialPolyhedronNu y z := real_inner_self_eq_norm_sq _
  have hχ : ⟪x - y, y - z⟫_ℝ = χ := rfl
  have hχ' : ⟪y - z, x - y⟫_ℝ = χ := real_inner_comm _ _
  have hρ : ρ = specialPolyhedronMu x y * specialPolyhedronNu y z - χ ^ 2 := rfl
  have hμ0 : 0 ≤ specialPolyhedronMu x y := sq_nonneg _
  have hν0 : 0 ≤ specialPolyhedronNu y z := sq_nonneg _
  rcases hcase with ⟨hrho, hchi⟩ | hrho
  · -- `ρ = 0` and `χ ≥ 0`: here `Q = z`, and `x - y` is parallel to `y - z`.
    rw [specialPolyhedronQ_of_rho_eq_zero_of_chi_nonneg x y z hrho hchi]
    refine ⟨⟨?_, by rw [sub_self, inner_zero_left]⟩, fun w hwy hwz ↦ ?_⟩
    · rw [← neg_sub y z, inner_neg_left, hχ']
      linarith
    · rw [← sub_add_sub_cancel x y z, inner_add_right]
      have hle : ⟪w - z, x - y⟫_ℝ ≤ 0 := by
        rcases hν0.eq_or_lt with hzero | hpos
        · have hyz : y = z := by
            rw [specialPolyhedronNu_def] at hzero
            exact sub_eq_zero.1 (norm_eq_zero.1 (pow_eq_zero_iff two_ne_zero |>.1 hzero.symm))
          rwa [← hyz]
        · have hparallel := congrArg (fun v ↦ ⟪w - z, v⟫_ℝ) (normSq_smul_eq_inner_smul hrho)
          simp only [real_inner_smul_right] at hparallel
          change specialPolyhedronNu y z * ⟪w - z, x - y⟫_ℝ = χ * ⟪w - z, y - z⟫_ℝ at hparallel
          by_contra hneg
          nlinarith [mul_pos hpos (not_le.1 hneg), mul_nonneg hchi (neg_nonneg.2 hwz)]
      linarith
  · have hνpos : 0 < specialPolyhedronNu y z := by
      refine hν0.lt_of_ne fun hzero ↦ ?_
      rw [hρ, ← hzero, mul_zero] at hrho
      linarith [sq_nonneg χ]
    by_cases hbranch : χ * specialPolyhedronNu y z ≥ ρ
    · -- `ρ > 0` and `χν ≥ ρ`: only the constraint from `y` and `z` is active.
      rw [specialPolyhedronQ_of_rho_pos_of_chi_mul_nu_ge x y z hrho hbranch]
      have hchi : 0 < χ := by
        by_contra hneg
        nlinarith [mul_nonneg (neg_nonneg.2 (not_lt.1 hneg)) hν0]
      have hc : 0 ≤ 1 + χ / specialPolyhedronNu y z := by positivity
      set q : H := x + (1 + χ / specialPolyhedronNu y z) • (z - y) with hq
      have hqy : q - y = (x - y) - (1 + χ / specialPolyhedronNu y z) • (y - z) := by
        rw [hq]; module
      have hqz : q - z = (x - y) - (χ / specialPolyhedronNu y z) • (y - z) := by
        rw [hq]; module
      have hxq : x - q = (1 + χ / specialPolyhedronNu y z) • (y - z) := by
        rw [hq]; module
      have hzero : ⟪q - z, y - z⟫_ℝ = 0 := by
        rw [hqz, inner_sub_left, real_inner_smul_left, hχ, hν, div_mul_cancel₀ _ hνpos.ne',
          sub_self]
      refine ⟨⟨?_, hzero.le⟩, fun w _ hwz ↦ ?_⟩
      · rw [hqy, inner_sub_left, real_inner_smul_left, hμ, hχ', sub_nonpos,
          ← mul_le_mul_iff_left₀ hνpos]
        have hexpand : (1 + χ / specialPolyhedronNu y z) * χ * specialPolyhedronNu y z =
            χ * specialPolyhedronNu y z + χ ^ 2 := by
          field_simp
        rw [hexpand]
        linarith
      · rw [hxq, real_inner_smul_right, ← sub_sub_sub_cancel_right w q z, inner_sub_left, hzero,
          sub_zero]
        exact mul_nonpos_of_nonneg_of_nonpos hc hwz
    · -- `ρ > 0` and `χν < ρ`: both constraints are active.
      rw [specialPolyhedronQ_of_rho_pos_of_chi_mul_nu_lt x y z hrho (not_le.1 hbranch)]
      set s : ℝ := specialPolyhedronNu y z / ρ with hs
      set q : H := y + s • (χ • (x - y) + specialPolyhedronMu x y • (z - y)) with hq
      have hsρ : s * ρ = specialPolyhedronNu y z := div_mul_cancel₀ _ hrho.ne'
      have hs0 : 0 ≤ s := by positivity
      have hqy : q - y = (s * χ) • (x - y) - (s * specialPolyhedronMu x y) • (y - z) := by
        rw [hq]; module
      have hqz : q - z =
          (s * χ) • (x - y) + (1 - s * specialPolyhedronMu x y) • (y - z) := by
        rw [hq]; module
      have hxq : x - q =
          (1 - s * χ) • (x - y) + (s * specialPolyhedronMu x y) • (y - z) := by
        rw [hq]; module
      have hzeroy : ⟪q - y, x - y⟫_ℝ = 0 := by
        rw [hqy, inner_sub_left, real_inner_smul_left, real_inner_smul_left, hμ, hχ']
        ring
      have hzeroz : ⟪q - z, y - z⟫_ℝ = 0 := by
        rw [hqz, inner_add_left, real_inner_smul_left, real_inner_smul_left, hχ, hν]
        rw [hρ] at hsρ
        linear_combination -hsρ
      refine ⟨⟨hzeroy.le, hzeroz.le⟩, fun w hwy hwz ↦ ?_⟩
      have hwqy : ⟪w - q, x - y⟫_ℝ = ⟪w - y, x - y⟫_ℝ := by
        rw [← sub_sub_sub_cancel_right w q y, inner_sub_left, hzeroy, sub_zero]
      have hwqz : ⟪w - q, y - z⟫_ℝ = ⟪w - z, y - z⟫_ℝ := by
        rw [← sub_sub_sub_cancel_right w q z, inner_sub_left, hzeroz, sub_zero]
      have hc : 0 ≤ 1 - s * χ := by
        rw [sub_nonneg, hs, div_mul_eq_mul_div, div_le_one hrho, mul_comm]
        exact (not_le.1 hbranch).le
      rw [hxq, inner_add_right, real_inner_smul_right, real_inner_smul_right, hwqy, hwqz]
      exact add_nonpos (mul_nonpos_of_nonneg_of_nonpos hc hwy)
        (mul_nonpos_of_nonneg_of_nonpos (mul_nonneg hs0 hμ0) hwz)

/-- The feasible branch in Corollary 29.25 is exactly `[(ρ = 0 and χ ≥ 0)] or ρ > 0`; this is
the source-facing formulation of the canonical branch
`SpecialPolyhedronQFirstCase x y z ∨ 0 < ρ`. -/
theorem specialPolyhedronHalfspaceInter_feasibleCase_iff :
    feasibleCase ↔ canonicalFeasibleCase :=
  Iff.rfl

/-- Corollary 29.25 (1): for
`C = specialPolyhedronHalfspace x y ∩ specialPolyhedronHalfspace y z`, exactly one of the two
source cases holds: either `ρ = 0` and `χ < 0`, or `[(ρ = 0 and χ ≥ 0)] or ρ > 0`, where
`χ = ⟪x - y, y - z⟫` and `ρ = ‖x - y‖^2 * ‖y - z‖^2 - χ^2`. -/
theorem specialPolyhedronHalfspaceInter_case_partition :
    Xor' emptyCase feasibleCase := by
  rcases (specialPolyhedronRho_nonneg (x := x) (y := y) (z := z)).eq_or_lt with hzero | hpos
  · rcases lt_or_ge χ 0 with hchi | hchi
    · refine Or.inl ⟨⟨hzero.symm, hchi⟩, ?_⟩
      rintro (h | h)
      · exact absurd h.2 (not_le.2 hchi)
      · exact absurd h hzero.not_lt
    · exact Or.inr ⟨Or.inl ⟨hzero.symm, hchi⟩, fun h ↦ absurd h.2 (not_lt.2 hchi)⟩
  · exact Or.inr ⟨Or.inr hpos, fun h ↦ absurd h.1 hpos.ne'⟩

/-- Corollary 29.25 (2): if `ρ = 0` and `χ < 0`, then
`C = specialPolyhedronHalfspace x y ∩ specialPolyhedronHalfspace y z` is empty. -/
theorem specialPolyhedronHalfspaceInter_eq_empty_of_rho_eq_zero_of_chi_neg
    (hrho : ρ = 0) (hchi : χ < 0) :
    C = ∅ := by
  refine Set.eq_empty_iff_forall_notMem.2 fun w hw ↦ ?_
  have hwy : ⟪w - y, x - y⟫_ℝ ≤ 0 := hw.1
  have hwz : ⟪w - z, y - z⟫_ℝ ≤ 0 := hw.2
  -- Since `x - y` and `y - z` are parallel, `ν * ⟪w - y, x - y⟫ = χ * ⟪w - y, y - z⟫`.
  have hparallel := congrArg (fun v ↦ ⟪w - y, v⟫_ℝ) (normSq_smul_eq_inner_smul hrho)
  simp only [real_inner_smul_right] at hparallel
  change ‖y - z‖ ^ 2 * ⟪w - y, x - y⟫_ℝ = χ * ⟪w - y, y - z⟫_ℝ at hparallel
  have hsplit : ⟪w - z, y - z⟫_ℝ = ⟪w - y, y - z⟫_ℝ + ‖y - z‖ ^ 2 := by
    rw [← sub_add_sub_cancel w y z, inner_add_left, real_inner_self_eq_norm_sq]
  have hyz : 0 < ‖y - z‖ ^ 2 := by
    refine (sq_nonneg _).lt_of_ne fun hzero ↦ hchi.ne ?_
    rw [specialPolyhedronChi_def, norm_eq_zero.1 (pow_eq_zero_iff two_ne_zero |>.1 hzero.symm),
      inner_zero_right]
  -- So `⟪w - y, y - z⟫` would have to be both nonnegative and at most `-‖y - z‖ ^ 2`.
  nlinarith [mul_nonneg hyz.le (neg_nonneg.2 hwy), mul_pos hyz (neg_pos.2 hchi)]

/-- Corollary 29.25 (3): if `[(ρ = 0 and χ ≥ 0)] or ρ > 0`, then
`C = specialPolyhedronHalfspace x y ∩ specialPolyhedronHalfspace y z` is nonempty. -/
theorem specialPolyhedronHalfspaceInter_nonempty_of_feasible_case
    (hcase : feasibleCase) :
    Set.Nonempty C :=
  ⟨specialPolyhedronQ x y z, (specialPolyhedronQ_spec hcase).1⟩

/-- In the feasible case, `Q(x, y, z)` lies in the intersection of the two halfspaces. -/
theorem specialPolyhedronQ_mem_halfspaceInter_of_feasible_case (hcase : feasibleCase) :
    specialPolyhedronQ x y z ∈ C :=
  (specialPolyhedronQ_spec hcase).1

/-- In the feasible case, `Q(x, y, z)` satisfies the variational inequality of the projection of
`x` onto the intersection `C`: every `w ∈ C` lies in the halfspace `H(x, Q(x, y, z))`. -/
theorem specialPolyhedronHalfspaceInter_subset_halfspace_specialPolyhedronQ
    (hcase : feasibleCase) :
    C ⊆ specialPolyhedronHalfspace x (specialPolyhedronQ x y z) :=
  fun w hw ↦ (specialPolyhedronQ_spec hcase).2 w hw.1 hw.2

/-- Helper for Corollary 29.25: a halfspace `H(x, y)` is convex. -/
private theorem convex_specialPolyhedronHalfspace (x y : H) :
    Convex ℝ (specialPolyhedronHalfspace x y) := by
  intro a ha b hb s t hs ht hst
  rw [mem_specialPolyhedronHalfspace_iff] at ha hb ⊢
  have hcombine : s • a + t • b - y = s • (a - y) + t • (b - y) := by
    calc s • a + t • b - y = s • a + t • b - (s + t) • y := by rw [hst, one_smul]
      _ = s • (a - y) + t • (b - y) := by module
  rw [hcombine, inner_add_left, real_inner_smul_left, real_inner_smul_left]
  exact add_nonpos (mul_nonpos_of_nonneg_of_nonpos hs ha) (mul_nonpos_of_nonneg_of_nonpos ht hb)

/-- Helper for Corollary 29.25: a halfspace `H(x, y)` is closed. -/
private theorem isClosed_specialPolyhedronHalfspace (x y : H) :
    IsClosed (specialPolyhedronHalfspace x y) :=
  isClosed_le ((continuous_id.sub continuous_const).inner continuous_const) continuous_const

variable [CompleteSpace H]

/-- Under the feasible branch of Corollary 29.25, the intersection
`specialPolyhedronHalfspace x y ∩ specialPolyhedronHalfspace y z` is Chebyshev. -/
theorem specialPolyhedronHalfspaceInter_isChebyshev_of_feasible_case
    (hcase : feasibleCase) :
    IsChebyshev C :=
  isChebyshev_of_nonempty_isClosed_convex
    (specialPolyhedronHalfspaceInter_nonempty_of_feasible_case hcase)
    ((isClosed_specialPolyhedronHalfspace x y).inter (isClosed_specialPolyhedronHalfspace y z))
    ((convex_specialPolyhedronHalfspace x y).inter (convex_specialPolyhedronHalfspace y z))

/-- Corollary 29.25 (4): if `[(ρ = 0 and χ ≥ 0)] or ρ > 0`, then formula `(29.41)` holds:
the metric projection of `x` onto
`C = specialPolyhedronHalfspace x y ∩ specialPolyhedronHalfspace y z` is `Q(x, y, z)`. -/
theorem projectionPoint_specialPolyhedronHalfspaceInter_eq_specialPolyhedronQ_of_feasible_case
    (hcase : feasibleCase) :
    P[C, specialPolyhedronHalfspaceInter_isChebyshev_of_feasible_case hcase] x =
      specialPolyhedronQ x y z := by
  refine (eq_projectionPoint_of_isBestApproximation _ _ ⟨?_, ?_⟩).symm
  · exact specialPolyhedronQ_mem_halfspaceInter_of_feasible_case hcase
  -- The variational inequality says that `Q(x, y, z)` minimizes the distance to `x` over `C`.
  · have hconvex : Convex ℝ C :=
      (convex_specialPolyhedronHalfspace x y).inter (convex_specialPolyhedronHalfspace y z)
    have hmin := (norm_eq_iInf_iff_real_inner_le_zero hconvex
      (specialPolyhedronQ_mem_halfspaceInter_of_feasible_case hcase) (u := x)).2 fun w hw ↦ by
        rw [real_inner_comm]
        exact specialPolyhedronHalfspaceInter_subset_halfspace_specialPolyhedronQ hcase hw
    rw [Metric.infDist_eq_iInf]
    simpa [dist_eq_norm] using hmin

end
