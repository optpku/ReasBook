/-
Authors: Yifan Bai, Zichen Wang, Zaiwen Wen
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: optpku/ReasBook@27b1884b425e21534fa998f6ea571f578671cc34:ReasBook/Books/ConvexAnalysisMonotoneOperators_BauschkeCombettes_2017/README.md (Contributors).
-/

import ConvexAnalysisMonotoneOperators_BauschkeCombettes_2017.Chap07.Definition_7_8
import ConvexAnalysisMonotoneOperators_BauschkeCombettes_2017.Chap07.Exercise_7_1
import ConvexAnalysisMonotoneOperators_BauschkeCombettes_2017.Chap16.Proposition_16_44
import ConvexAnalysisMonotoneOperators_BauschkeCombettes_2017.Chap17.Corollary_17_12
import ConvexAnalysisMonotoneOperators_BauschkeCombettes_2017.Chap24.Example_24_41
import ConvexAnalysisMonotoneOperators_BauschkeCombettes_2017.Chap24.Example_24_43
import ConvexAnalysisMonotoneOperators_BauschkeCombettes_2017.Chap24.Proposition_24_54
import ConvexAnalysisMonotoneOperators_BauschkeCombettes_2017.Chap24.Theorem_24_52

open scoped InnerProductSpace Pointwise

namespace ERealFunction

noncomputable section

private theorem real_inner_eq_mul (x y : ℝ) : ⟪x, y⟫_ℝ = x * y := by
  calc
    ⟪x, y⟫_ℝ = (starRingEnd ℝ) x * y := RCLike.inner_apply' x y
    _ = x * y := by simp

/-- The `]-∞,+∞]`-valued logarithmic barrier `φ` from `(24.97)`, realized as the symmetric
specialization of `splitLogBarrier`. -/
abbrev logAbsBarrier (ω : PosReal) : ℝ → Set.Ioi (⊥ : EReal) :=
  splitLogBarrier
    ⟨-(ω : ℝ), by
      simpa using neg_neg_iff_pos.mpr ω.2
    ⟩
    ω

/-- On `|ξ| < ω`, `logAbsBarrier ω` agrees with the finite branch from `(24.97)`. -/
@[simp] theorem logAbsBarrier_apply_of_abs_lt (ω : PosReal) {ξ : ℝ}
    (hξ : |ξ| < (ω : ℝ)) :
    (logAbsBarrier ω ξ : EReal) =
      (Real.log (ω : ℝ) - Real.log ((ω : ℝ) - |ξ|) : ℝ) := by
  have hmem : ξ ∈ Set.Ioo (-(ω : ℝ)) (ω : ℝ) := by
    rcases abs_lt.mp hξ with ⟨hleft, hright⟩
    exact ⟨by linarith, hright⟩
  by_cases hξ_nonpos : ξ ≤ 0
  · rw [splitLogBarrier_apply_of_mem_Ioo_nonpos hmem hξ_nonpos]
    simp [sub_eq_add_neg, abs_of_nonpos hξ_nonpos, add_comm]
  · have hξ_pos : 0 < ξ := lt_of_not_ge hξ_nonpos
    rw [splitLogBarrier_apply_of_mem_Ioo_pos hmem hξ_pos]
    simp [sub_eq_add_neg, abs_of_pos hξ_pos, add_comm]

/-- On `ω ≤ |ξ|`, `logAbsBarrier ω` takes the value `+∞`. -/
@[simp] theorem logAbsBarrier_apply_of_le_abs (ω : PosReal) {ξ : ℝ}
    (hξ : (ω : ℝ) ≤ |ξ|) :
    (logAbsBarrier ω ξ : EReal) = ⊤ := by
  apply splitLogBarrier_apply_of_not_mem_Ioo
  intro hmem
  have habs : |ξ| < (ω : ℝ) := by
    rw [abs_lt]
    constructor <;> linarith [hmem.1, hmem.2]
  exact not_lt_of_ge hξ habs

/-- The `]-∞,+∞]`-valued function `ψ` from `(24.98)`. -/
def logAbsBarrierResidual (ω : PosReal) : ℝ → Set.Ioi (⊥ : EReal) :=
  fun ξ : ℝ ↦
    if hξ : |ξ| < (ω : ℝ) then
      ⟨((Real.log (ω : ℝ) - Real.log ((ω : ℝ) - |ξ|) - |ξ| / (ω : ℝ) : ℝ) : EReal),
        EReal.bot_lt_coe _⟩
    else
      ⟨(⊤ : EReal), by simp⟩

/-- On `|ξ| < ω`, `logAbsBarrierResidual ω` agrees with the finite branch from `(24.98)`. -/
@[simp] theorem logAbsBarrierResidual_apply_of_abs_lt (ω : PosReal) {ξ : ℝ}
    (hξ : |ξ| < (ω : ℝ)) :
    (logAbsBarrierResidual ω ξ : EReal) =
      (Real.log (ω : ℝ) - Real.log ((ω : ℝ) - |ξ|) - |ξ| / (ω : ℝ) : ℝ) := by
  simp [logAbsBarrierResidual, hξ]

/-- On `ω ≤ |ξ|`, `logAbsBarrierResidual ω` takes the value `+∞`. -/
@[simp] theorem logAbsBarrierResidual_apply_of_le_abs (ω : PosReal) {ξ : ℝ}
    (hξ : (ω : ℝ) ≤ |ξ|) :
    (logAbsBarrierResidual ω ξ : EReal) = ⊤ := by
  simp [logAbsBarrierResidual, not_lt_of_ge hξ]

private theorem neg_inv_le_inv (ω : PosReal) :
    (-(ω : ℝ)⁻¹ : ℝ) ≤ (ω : ℝ)⁻¹ := by
  have hωinv : 0 < ((ω : ℝ)⁻¹) := inv_pos.mpr ω.2
  linarith

private theorem supportFunction_Icc_neg_one_one_eq_abs_local :
    σ[Set.Icc (-1 : ℝ) 1] = (fun ξ : ℝ ↦ |ξ|).toEReal.asEReal := by
  funext ξ
  have hIcc : (-1 : ℝ) ≤ 1 := by norm_num
  have hnonempty : (Set.Icc (-1 : ℝ) 1).Nonempty := ⟨0, by simp⟩
  have hinner :
      (fun x : ℝ ↦ (⟪x, ξ⟫_ℝ : EReal)) =
        fun x : ℝ ↦ ((x * ξ : ℝ) : EReal) := by
    funext x
    congr 1
    rw [real_inner_eq_mul]
  by_cases hξ_neg : ξ < 0
  · have hanti :
        AntitoneOn (fun x : ℝ ↦ ((x * ξ : ℝ) : EReal)) (Set.Icc (-1 : ℝ) 1) := by
      intro x hx y hy hxy
      have hmul : y * ξ ≤ x * ξ := mul_le_mul_of_nonpos_right hxy hξ_neg.le
      simpa using (EReal.coe_le_coe hmul)
    have hsSup :
        sSup ((fun x : ℝ ↦ ((x * ξ : ℝ) : EReal)) '' Set.Icc (-1 : ℝ) 1) =
          (((-1 : ℝ) * ξ : ℝ) : EReal) :=
      AntitoneOn.sSup_image_Icc hIcc hanti
    rw [supportFunction_eq_sSup_image, hinner, hsSup]
    simp [abs_of_neg hξ_neg]
  · by_cases hξ_zero : ξ = 0
    · rw [hξ_zero]
      simpa using supportFunction_zero_eq_zero_of_nonempty (Set.Icc (-1 : ℝ) 1) hnonempty
    · have hξ_pos : 0 < ξ := lt_of_le_of_ne (le_of_not_gt hξ_neg) (Ne.symm hξ_zero)
      have hmono :
          MonotoneOn (fun x : ℝ ↦ ((x * ξ : ℝ) : EReal)) (Set.Icc (-1 : ℝ) 1) := by
        intro x hx y hy hxy
        have hmul : x * ξ ≤ y * ξ := mul_le_mul_of_nonneg_right hxy hξ_pos.le
        simpa using (EReal.coe_le_coe hmul)
      have hsSup :
          sSup ((fun x : ℝ ↦ ((x * ξ : ℝ) : EReal)) '' Set.Icc (-1 : ℝ) 1) =
            (((1 : ℝ) * ξ : ℝ) : EReal) :=
        MonotoneOn.sSup_image_Icc hIcc hmono
      rw [supportFunction_eq_sSup_image, hinner, hsSup]
      simp [abs_of_pos hξ_pos]

private theorem supportFunction_Icc_neg_inv_inv_eq_abs_div (ω : PosReal) :
    σ[Set.Icc (-(ω : ℝ)⁻¹) (ω : ℝ)⁻¹] =
      (fun ξ : ℝ ↦ |ξ| / (ω : ℝ)).toEReal.asEReal := by
  have hωinv : 0 < ((ω : ℝ)⁻¹) := inv_pos.mpr ω.2
  have hIcc :
      ((ω : ℝ)⁻¹ • Set.Icc (-1 : ℝ) 1) = Set.Icc (-(ω : ℝ)⁻¹) (ω : ℝ)⁻¹ := by
    simpa [smul_eq_mul, mul_comm, mul_left_comm, mul_assoc] using
      (LinearOrderedField.smul_Icc hωinv :
        ((ω : ℝ)⁻¹ • Set.Icc (-1 : ℝ) 1) =
          Set.Icc (((ω : ℝ)⁻¹) * (-1 : ℝ)) (((ω : ℝ)⁻¹) * (1 : ℝ)))
  funext ξ
  calc
    σ[Set.Icc (-(ω : ℝ)⁻¹) (ω : ℝ)⁻¹] ξ
        = σ[((ω : ℝ)⁻¹ • Set.Icc (-1 : ℝ) 1)] ξ := by rw [hIcc]
    _ = (σ[Set.Icc (-1 : ℝ) 1] ∘ fun u : ℝ ↦ ((ω : ℝ)⁻¹) • u) ξ :=
          (congrFun
            (supportFunction_comp_smul_eq_supportFunction_smul_set
              (Set.Icc (-1 : ℝ) 1) ((ω : ℝ)⁻¹))
            ξ).symm
    _ = (((ω : ℝ)⁻¹ : EReal) * σ[Set.Icc (-1 : ℝ) 1] ξ) :=
          congrFun
            (supportFunction_comp_pos_smul_eq_mul_supportFunction
              (Set.Icc (-1 : ℝ) 1) hωinv)
            ξ
    _ = (((ω : ℝ)⁻¹ * |ξ| : ℝ) : EReal) := by
          have habs : σ[Set.Icc (-1 : ℝ) 1] ξ = ((|ξ| : ℝ) : EReal) := by
            simpa [Function.asEReal_apply] using
              congrFun supportFunction_Icc_neg_one_one_eq_abs_local ξ
          rw [habs]
          exact (EReal.coe_mul ((ω : ℝ)⁻¹) |ξ|).symm
    _ = (((|ξ| / (ω : ℝ) : ℝ)) : EReal) := by
          simp [div_eq_mul_inv, mul_comm]

private theorem zero_mem_interior_effectiveDomain_logAbsBarrierResidual (ω : PosReal) :
    0 ∈ interior (effectiveDomain (logAbsBarrierResidual ω)) := by
  rw [mem_interior_iff_mem_nhds]
  have hmem : (0 : ℝ) ∈ Set.Ioo (-(ω : ℝ)) (ω : ℝ) := by
    constructor <;> linarith [ω.2]
  refine Filter.mem_of_superset (isOpen_Ioo.mem_nhds hmem) ?_
  intro x hx
  rw [mem_effectiveDomain_iff]
  have habs : |x| < (ω : ℝ) := by
    rw [abs_lt]
    constructor <;> linarith [hx.1, hx.2]
  rw [logAbsBarrierResidual_apply_of_abs_lt ω habs]
  exact EReal.coe_lt_top _

/-- Helper for Example 24.53: the increment of `t ↦ -log (w - t)` dominates its linearization. -/
private theorem div_sub_le_log_sub_log {w a b : ℝ} (ha : a < w) (hb : b < w) :
    (b - a) / (w - a) ≤ Real.log (w - a) - Real.log (w - b) := by
  have ha' : 0 < w - a := sub_pos.2 ha
  have hb' : 0 < w - b := sub_pos.2 hb
  have hlog := Real.log_le_sub_one_of_pos (div_pos hb' ha')
  rw [Real.log_div hb'.ne' ha'.ne'] at hlog
  have hrew : (w - b) / (w - a) - 1 = -((b - a) / (w - a)) := by
    field_simp
    ring
  linarith

/-- Helper for Example 24.53: the residual `ψ` lies above its tangent line at every `p` with
`|p| < ω`, whose slope is `p / (ω (ω - |p|))`. -/
private theorem residual_supporting_line {w p y : ℝ} (hp : |p| < w) (hy : |y| < w) :
    (Real.log w - Real.log (w - |p|) - |p| / w) + p / (w * (w - |p|)) * (y - p) ≤
      Real.log w - Real.log (w - |y|) - |y| / w := by
  have hw : 0 < w := (abs_nonneg p).trans_lt hp
  have hden : 0 < w - |p| := sub_pos.2 hp
  have hlog := div_sub_le_log_sub_log hp hy
  have hrew : (|y| - |p|) / (w - |p|) - (|y| / w - |p| / w) =
      (|p| * |y| - |p| ^ 2) / (w * (w - |p|)) := by
    field_simp
    ring
  have hslope : p / (w * (w - |p|)) * (y - p) ≤ (|p| * |y| - |p| ^ 2) / (w * (w - |p|)) := by
    rw [div_mul_eq_mul_div, sq_abs]
    refine div_le_div_of_nonneg_right ?_ (by positivity)
    have hpy : p * y ≤ |p| * |y| := (le_abs_self _).trans (abs_mul p y).le
    linarith
  linarith

/-- Helper for Example 24.53: the residual `ψ` is lower semicontinuous, since its real sublevel sets
stay away from the endpoints `±ω`. -/
private theorem lowerSemicontinuous_logAbsBarrierResidual (ω : PosReal) :
    LowerSemicontinuous fun ξ ↦ (logAbsBarrierResidual ω ξ : EReal) := by
  have hω : 0 < (ω : ℝ) := ω.2
  rw [lowerSemicontinuous_iff_isClosed_preimage]
  intro r
  induction r with
  | bot =>
    convert isClosed_empty
    ext ξ
    simpa using (logAbsBarrierResidual ω ξ).2.ne'
  | top => simp
  | coe r =>
    -- On `{ψ ≤ r}` one has `ω - |ξ| ≥ ω exp (-(r + 1))`.
    have hε : 0 < (ω : ℝ) * Real.exp (-(r + 1)) := by positivity
    have hcont : ContinuousOn
        (fun ξ : ℝ ↦ Real.log (ω : ℝ) - Real.log ((ω : ℝ) - |ξ|) - |ξ| / (ω : ℝ))
        {ξ : ℝ | |ξ| ≤ (ω : ℝ) - (ω : ℝ) * Real.exp (-(r + 1))} := by
      refine (continuousOn_const.sub (ContinuousOn.log (by fun_prop) fun ξ hξ ↦ ?_)).sub
        (by fun_prop)
      have hξ' : |ξ| ≤ (ω : ℝ) - (ω : ℝ) * Real.exp (-(r + 1)) := hξ
      exact (by linarith : 0 < (ω : ℝ) - |ξ|).ne'
    convert hcont.preimage_isClosed_of_isClosed (isClosed_le continuous_abs continuous_const)
      (isClosed_Iic (a := r)) using 1
    ext ξ
    simp only [Set.mem_preimage, Set.mem_Iic, Set.mem_inter_iff, Set.mem_setOf_eq]
    constructor
    · intro hle
      have hξ : |ξ| < (ω : ℝ) := by
        by_contra hξ
        rw [logAbsBarrierResidual_apply_of_le_abs ω (not_lt.1 hξ)] at hle
        exact EReal.coe_ne_top r (top_le_iff.1 hle)
      rw [logAbsBarrierResidual_apply_of_abs_lt ω hξ, EReal.coe_le_coe_iff] at hle
      refine ⟨?_, hle⟩
      have hdiv : |ξ| / (ω : ℝ) ≤ 1 := (div_le_one hω).2 hξ.le
      have hlog : Real.log ((ω : ℝ) * Real.exp (-(r + 1))) ≤ Real.log ((ω : ℝ) - |ξ|) := by
        rw [Real.log_mul hω.ne' (Real.exp_pos _).ne', Real.log_exp]
        linarith
      have := (Real.log_le_log_iff hε (sub_pos.2 hξ)).1 hlog
      linarith
    · rintro ⟨hξ, hle⟩
      rw [logAbsBarrierResidual_apply_of_abs_lt ω (by linarith), EReal.coe_le_coe_iff]
      exact hle

/-- Example 24.53 (1): `ψ = logAbsBarrierResidual ω` belongs to `Γ₀(ℝ)`. -/
theorem logAbsBarrierResidual_mem_gammaZero (ω : PosReal) :
    logAbsBarrierResidual ω ∈ Γ₀(ℝ) := by
  have hω : 0 < (ω : ℝ) := ω.2
  refine mem_gammaZero_of_lowerSemicontinuous_of_convexOn_of_eq_top
    (C := Set.Ioo (-(ω : ℝ)) (ω : ℝ)) ⟨0, neg_lt_zero.2 hω, hω⟩ ?_
    (lowerSemicontinuous_logAbsBarrierResidual ω)
    (fun ξ hξ ↦ logAbsBarrierResidual_apply_of_abs_lt ω (abs_lt.2 hξ))
    (fun ξ hξ ↦ logAbsBarrierResidual_apply_of_le_abs ω (not_lt.1 fun h ↦ hξ (abs_lt.1 h)))
  refine convexOn_of_forall_mem_interior_exists_supporting_line (convex_Ioo _ _) fun z hz ↦ ?_
  rw [interior_Ioo] at hz
  exact ⟨_, fun y hy ↦ residual_supporting_line (abs_lt.2 hz) (abs_lt.2 hy)⟩

/-- Example 24.53 (2): the finite representative of `ψ = logAbsBarrierResidual ω` has derivative
`0` at the origin. -/
theorem hasDerivAt_logAbsBarrierResidual_zero (ω : PosReal) :
    HasDerivAt (fun ξ ↦ (logAbsBarrierResidual ω ξ : EReal).toReal) 0 0 := by
  have hω : 0 < (ω : ℝ) := ω.2
  -- The profile `t ↦ log ω - log (ω - t) - t / ω` has derivative `1 / ω - 1 / ω = 0` at `0`.
  have hprofile : HasDerivAt
      (fun t : ℝ ↦ Real.log (ω : ℝ) - Real.log ((ω : ℝ) - t) - t / (ω : ℝ)) 0 0 := by
    have hsub : HasDerivAt (fun t : ℝ ↦ (ω : ℝ) - t) (-1) 0 := by
      simpa using (hasDerivAt_id (0 : ℝ)).const_sub (ω : ℝ)
    have hlog := hsub.log (by simpa using hω.ne')
    refine ((hlog.const_sub (Real.log (ω : ℝ))).sub
      ((hasDerivAt_id (0 : ℝ)).div_const (ω : ℝ))).congr_deriv ?_
    rw [sub_zero]
    ring
  -- Composing with the absolute value keeps the increment of order `o(|ξ|)`.
  have habs : HasDerivAt
      (fun ξ : ℝ ↦ Real.log (ω : ℝ) - Real.log ((ω : ℝ) - |ξ|) - |ξ| / (ω : ℝ)) 0 0 := by
    rw [hasDerivAt_iff_isLittleO_nhds_zero] at hprofile ⊢
    have htendsto : Filter.Tendsto (fun ξ : ℝ ↦ |ξ|) (nhds 0) (nhds 0) := by
      simpa using (continuous_abs : Continuous fun ξ : ℝ ↦ |ξ|).tendsto 0
    have hcomp : Asymptotics.IsLittleO (nhds 0)
        (fun ξ : ℝ ↦ (Real.log (ω : ℝ) - Real.log ((ω : ℝ) - (0 + |ξ|)) - (0 + |ξ|) / (ω : ℝ)) -
          (Real.log (ω : ℝ) - Real.log ((ω : ℝ) - 0) - 0 / (ω : ℝ)) - |ξ| • (0 : ℝ))
        (fun ξ : ℝ ↦ |ξ|) := hprofile.comp_tendsto htendsto
    refine (Asymptotics.isLittleO_abs_right.1 hcomp).congr_left fun ξ ↦ ?_
    simp
  refine habs.congr_of_eventuallyEq ?_
  filter_upwards [Ioo_mem_nhds (neg_lt_zero.2 hω) hω] with ξ hξ
  rw [logAbsBarrierResidual_apply_of_abs_lt ω (abs_lt.2 hξ), EReal.toReal_coe]

/-- Example 24.53 (3): the barrier `φ = logAbsBarrier ω` splits as
`ψ + σ_[−1 / ω, 1 / ω]`. -/
theorem logAbsBarrier_eq_add_supportFunction_Icc (ω : PosReal) :
    logAbsBarrier ω =
      logAbsBarrierResidual ω +
        properIoi (σ[Set.Icc (-(ω : ℝ)⁻¹) (ω : ℝ)⁻¹])
          (isProper_supportFunction_of_nonempty
            (Set.Icc (-(ω : ℝ)⁻¹) (ω : ℝ)⁻¹)
            (Set.nonempty_Icc.2 (by
              have hωinv : 0 < ((ω : ℝ)⁻¹) := inv_pos.mpr ω.2
              linarith))) := by
  let σω : ℝ → Set.Ioi (⊥ : EReal) :=
    properIoi (σ[Set.Icc (-(ω : ℝ)⁻¹) (ω : ℝ)⁻¹])
      (isProper_supportFunction_of_nonempty
        (Set.Icc (-(ω : ℝ)⁻¹) (ω : ℝ)⁻¹)
        (Set.nonempty_Icc.2 (by
          have hωinv : 0 < ((ω : ℝ)⁻¹) := inv_pos.mpr ω.2
          linarith)))
  change logAbsBarrier ω = logAbsBarrierResidual ω + σω
  funext ξ
  apply Subtype.ext
  by_cases hξ : |ξ| < (ω : ℝ)
  · rw [logAbsBarrier_apply_of_abs_lt ω hξ]
    change ((Real.log (ω : ℝ) - Real.log ((ω : ℝ) - |ξ|) : ℝ) : EReal) =
        ((logAbsBarrierResidual ω ξ : EReal) + (σω ξ : EReal))
    rw [logAbsBarrierResidual_apply_of_abs_lt ω hξ]
    have hsupport : (σω ξ : EReal) = ((|ξ| / (ω : ℝ) : ℝ) : EReal) := by
      simpa [σω] using congrFun (supportFunction_Icc_neg_inv_inv_eq_abs_div ω) ξ
    rw [hsupport]
    exact_mod_cast (show
      Real.log (ω : ℝ) - Real.log ((ω : ℝ) - |ξ|) =
        (Real.log (ω : ℝ) - Real.log ((ω : ℝ) - |ξ|) - |ξ| / (ω : ℝ)) +
          |ξ| / (ω : ℝ) by ring)
  · have hξ' : (ω : ℝ) ≤ |ξ| := by
      exact le_of_not_gt hξ
    rw [logAbsBarrier_apply_of_le_abs ω hξ']
    change (⊤ : EReal) = ((logAbsBarrierResidual ω ξ : EReal) + (σω ξ : EReal))
    rw [logAbsBarrierResidual_apply_of_le_abs ω hξ']
    have hsupport : (σω ξ : EReal) = ((|ξ| / (ω : ℝ) : ℝ) : EReal) := by
      simpa [σω] using congrFun (supportFunction_Icc_neg_inv_inv_eq_abs_div ω) ξ
    simp [hsupport]

/-- Helper for Example 24.53: the barrier `logAbsBarrier ω` belongs to `Γ₀(ℝ)`. -/
theorem logAbsBarrier_mem_gammaZero (ω : PosReal) :
    logAbsBarrier ω ∈ Γ₀(ℝ) := by
  have hmem :
      logAbsBarrierResidual ω +
          properIoi (σ[Set.Icc (-(ω : ℝ)⁻¹) (ω : ℝ)⁻¹])
            (isProper_supportFunction_of_nonempty
              (Set.Icc (-(ω : ℝ)⁻¹) (ω : ℝ)⁻¹)
              (Set.nonempty_Icc.2 (neg_inv_le_inv ω))) ∈
        Γ₀(ℝ) :=
    add_supportFunction_Icc_mem_gammaZero_of_zero_mem_effectiveDomain
      (logAbsBarrierResidual_mem_gammaZero ω)
      (neg_inv_le_inv ω)
      (interior_subset (zero_mem_interior_effectiveDomain_logAbsBarrierResidual ω))
  simpa [logAbsBarrier_eq_add_supportFunction_Icc ω] using hmem

/-- Example 24.53 (4): `Prox_φ` is a proximal thresholder on `[-1 / ω, 1 / ω]`. -/
theorem prox_logAbsBarrier_isProximalThresholderOn_Icc
    (ω : PosReal) :
    (Prox[logAbsBarrier ω, logAbsBarrier_mem_gammaZero ω]).IsProximalThresholderOn
      (Set.Icc (-(ω : ℝ)⁻¹) (ω : ℝ)⁻¹) := by
  have hIcc_nonempty :
      (Set.Icc (-(ω : ℝ)⁻¹) (ω : ℝ)⁻¹).Nonempty := by
    exact Set.nonempty_Icc.2 (neg_inv_le_inv ω)
  have hiff :=
    prox_isProximalThresholderOn_iff_exists_eq_add_supportFunction_and_deriv_zero
      hIcc_nonempty
      isClosed_Icc
      (convex_Icc (-(ω : ℝ)⁻¹) (ω : ℝ)⁻¹)
      (logAbsBarrier_mem_gammaZero ω)
  refine hiff.2 ?_
  refine ⟨logAbsBarrierResidual ω, logAbsBarrierResidual_mem_gammaZero ω, ?_, ?_, ?_⟩
  · exact zero_mem_interior_effectiveDomain_logAbsBarrierResidual ω
  · simpa using hasDerivAt_logAbsBarrierResidual_zero ω
  · simpa using logAbsBarrier_eq_add_supportFunction_Icc ω

/-- Helper for Example 24.53: `c / (ω - |p|)` is the slope of a supporting line of the barrier at
`p` whenever `|c| ≤ 1` and `c p = |p|`. -/
private theorem barrier_supporting_line {w c p y : ℝ} (hp : |p| < w) (hy : |y| < w)
    (hc : |c| ≤ 1) (hcp : c * p = |p|) :
    (Real.log w - Real.log (w - |p|)) + c / (w - |p|) * (y - p) ≤
      Real.log w - Real.log (w - |y|) := by
  have hden : 0 < w - |p| := sub_pos.2 hp
  have hcy : c * y ≤ |y| := by
    calc
      c * y ≤ |c| * |y| := (le_abs_self _).trans (abs_mul c y).le
      _ ≤ 1 * |y| := mul_le_mul_of_nonneg_right hc (abs_nonneg y)
      _ = |y| := one_mul _
  have hslope : c / (w - |p|) * (y - p) ≤ (|y| - |p|) / (w - |p|) := by
    rw [div_mul_eq_mul_div]
    refine div_le_div_of_nonneg_right ?_ hden.le
    rw [mul_sub]
    linarith
  linarith [div_sub_le_log_sub_log hp hy]

/-- Helper for Example 24.53: for `a > 1 / w`, the displayed root `t` lies in `]0,w[` and solves
`(a - t) (w - t) = 1`. -/
private theorem barrier_root {w a : ℝ} (hw : 0 < w) (ha : w⁻¹ < a) :
    let t := (a + w - Real.sqrt ((a - w) ^ (2 : ℕ) + 4)) / 2
    0 < t ∧ t < w ∧ (a - t) * (w - t) = 1 := by
  intro t
  have haw : 1 < a * w := by
    have := mul_lt_mul_of_pos_right ha hw
    rwa [inv_mul_cancel₀ hw.ne'] at this
  have ha0 : 0 < a := (inv_pos.2 hw).trans ha
  have hsq := Real.sq_sqrt (by positivity : 0 ≤ (a - w) ^ (2 : ℕ) + 4)
  have hs0 := Real.sqrt_nonneg ((a - w) ^ (2 : ℕ) + 4)
  have hlow : a - w < Real.sqrt ((a - w) ^ (2 : ℕ) + 4) := Real.lt_sqrt_of_sq_lt (by linarith)
  have hupp : Real.sqrt ((a - w) ^ (2 : ℕ) + 4) < a + w :=
    (Real.sqrt_lt' (by linarith)).2 (by nlinarith)
  simp only [t]
  generalize Real.sqrt ((a - w) ^ (2 : ℕ) + 4) = s at hsq hs0 hlow hupp ⊢
  refine ⟨by linarith, by linarith, ?_⟩
  linarith

/-- Example 24.53 (5): the proximity operator of `φ = logAbsBarrier ω` is the displayed
piecewise scalar thresholder from `(24.99)`. -/
theorem prox_logAbsBarrier_eq_piecewise (ω : PosReal) :
    Prox[logAbsBarrier ω, logAbsBarrier_mem_gammaZero ω] =
      fun ξ : ℝ ↦
        if (ω : ℝ)⁻¹ < |ξ| then
          Real.sign ξ *
            ((|ξ| + (ω : ℝ) -
                Real.sqrt ((|ξ| - (ω : ℝ)) ^ (2 : ℕ) + 4)) / 2)
        else
          0 := by
  have hω : 0 < (ω : ℝ) := ω.2
  funext ξ
  symm
  -- Proposition 16.44 reduces the claim to a supporting line of the barrier.
  have hreduce : ∀ p c : ℝ, |p| < (ω : ℝ) → |c| ≤ 1 → c * p = |p| →
      ξ - p = c / ((ω : ℝ) - |p|) →
        p = Prox[logAbsBarrier ω, logAbsBarrier_mem_gammaZero ω] ξ := by
    intro p c hp hc hcp hslope
    refine (eq_proximityOperator_iff_sub_mem_subdifferential
      (hf := logAbsBarrier_mem_gammaZero ω) (x := ξ) (p := p)).2 ?_
    rw [mem_subdifferential_iff]
    intro y
    change ((⟪y - p, ξ - p⟫_ℝ : ℝ) : EReal) + (logAbsBarrier ω p : EReal) ≤
      (logAbsBarrier ω y : EReal)
    by_cases hy : |y| < (ω : ℝ)
    · rw [logAbsBarrier_apply_of_abs_lt ω hp, logAbsBarrier_apply_of_abs_lt ω hy,
        ← EReal.coe_add, EReal.coe_le_coe_iff, real_inner_eq_mul, hslope]
      linarith [barrier_supporting_line hp hy hc hcp]
    · rw [logAbsBarrier_apply_of_le_abs ω (not_lt.1 hy)]
      exact le_top
  by_cases hξ : (ω : ℝ)⁻¹ < |ξ|
  · rw [if_pos hξ]
    obtain ⟨ht0, htω, hroot⟩ := barrier_root hω hξ
    generalize (|ξ| + (ω : ℝ) - Real.sqrt ((|ξ| - (ω : ℝ)) ^ (2 : ℕ) + 4)) / 2 = t
      at ht0 htω hroot ⊢
    have hξ0 : ξ ≠ 0 := abs_pos.1 ((inv_pos.2 hω).trans hξ)
    have hden : 0 < (ω : ℝ) - t := sub_pos.2 htω
    have hquot : |ξ| - t = 1 / ((ω : ℝ) - t) := (eq_div_iff hden.ne').2 hroot
    rcases lt_or_gt_of_ne hξ0 with hneg | hpos
    · rw [Real.sign_of_neg hneg]
      rw [abs_of_neg hneg] at hquot
      have habs : |-1 * t| = t := by rw [neg_one_mul, abs_neg, abs_of_pos ht0]
      refine hreduce _ (-1) (by rwa [habs]) (by simp) (by rw [habs]; ring) ?_
      rw [habs, neg_div, ← hquot]
      ring
    · rw [Real.sign_of_pos hpos]
      rw [abs_of_pos hpos] at hquot
      have habs : |1 * t| = t := by rw [one_mul, abs_of_pos ht0]
      refine hreduce _ 1 (by rwa [habs]) (by simp) (by rw [habs]; ring) ?_
      rw [habs, ← hquot, one_mul]
  · rw [if_neg hξ]
    have hle : |ξ| ≤ (ω : ℝ)⁻¹ := not_lt.1 hξ
    refine hreduce 0 (ξ * (ω : ℝ)) (by simpa using hω) ?_ (by simp) ?_
    · rw [abs_mul, abs_of_pos hω]
      calc
        |ξ| * (ω : ℝ) ≤ (ω : ℝ)⁻¹ * (ω : ℝ) := mul_le_mul_of_nonneg_right hle hω.le
        _ = 1 := inv_mul_cancel₀ hω.ne'
    · rw [abs_zero, sub_zero, sub_zero, mul_div_assoc, div_self hω.ne', mul_one]

end

end ERealFunction
