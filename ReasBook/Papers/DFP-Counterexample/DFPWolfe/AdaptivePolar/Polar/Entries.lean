/-
Copyright (c) 2026 Zichen Wang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang
-/
module

public import DFPWolfe.AdaptivePolar.Polar.WorkedCycle
import all DFPWolfe.AdaptivePolar.Polar.WorkedCycle

/-!
# Lemma 4. Uniform entry estimates for the adaptive recurrence

At zero scale and zero amplitude, each turn resets the corresponding state
independently of the incoming entries. This identifies first-order terms on
the whole invariant tube from the first cycle. The reciprocal scale increment
then controls the change of scale in the even terms. These apply from the
first completed cycle onward, with the initial matrix specified separately.
-/

@[expose] public section
noncomputable section

open Filter
open scoped Matrix Topology ContDiff

namespace DFPWolfe.AdaptivePolar

open DFP.Polar.General Reference WorkedCycle

/-- Helper for lem:fixed-continuation. A first-cycle entry with cubic
remainder has a uniform quadratic error after retaining the term in `s^(3/2)`. -/
private theorem firstCycleBound {f : ℝ → ℝ} {a b c : ℝ}
    (h : Expansion (fun s ↦ s ^ (3 / 2 : ℝ)) f a b c) :
    ∃ K ≥ 0, ∃ δ > 0, ∀ s : ℝ, 0 < s → s < δ →
      |f s - a - b * s ^ (3 / 2 : ℝ)| ≤ K * s ^ 2 := by
  obtain ⟨D, hd⟩ := h.corrected.bound
  obtain ⟨δ, hδ, hb⟩ := Metric.mem_nhdsWithin_iff.mp hd
  refine ⟨|D| + |c|, add_nonneg (abs_nonneg _) (abs_nonneg _), min δ 1,
    lt_min hδ zero_lt_one, ?_⟩
  intro s hs ht
  obtain ⟨htδ, ht₁⟩ := lt_min_iff.mp ht
  have hm : s ∈ Metric.ball (0 : ℝ) δ := by
    rwa [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_pos hs]
  have hx := hb (a := s) ⟨hm, hs⟩
  have h3 : 0 ≤ s ^ 3 := pow_nonneg hs.le _
  simp only [Set.mem_setOf_eq, Real.norm_eq_abs, abs_of_nonneg h3] at hx
  have hpow : s ^ 3 ≤ s ^ 2 := by
    rw [pow_succ]
    exact mul_le_of_le_one_right (sq_nonneg _) ht₁.le
  have hD := mul_le_mul (le_abs_self D) hpow h3 (abs_nonneg D)
  have he := abs_sub_le (f s - a) (b * s ^ (3 / 2 : ℝ) + c * s ^ 2) (b * s ^ (3 / 2 : ℝ))
  rw [← sub_sub, add_sub_cancel_left, abs_mul, abs_of_nonneg (sq_nonneg s)] at he
  rw [add_mul]
  exact he.trans (add_le_add (hx.trans hD) le_rfl)

/-- Helper for lem:fixed-continuation. A smooth coordinate of either update
inherits its first-cycle expansion uniformly along the invariant tube when
it is constant at zero input and even in the turn at zero amplitude. -/
private theorem uniformCycleEntry (f : (ℝ × ℝ) → ℝ × ℝ → ℝ) {a b c k : ℝ}
    (hf : ContDiffAt ℝ 2 (Function.uncurry f) (concrete.center, 0))
    (hc : ∀ x, f x 0 = k)
    (he : ∀ s : ℝ, f concrete.center (-s, 0) = f concrete.center (s, 0))
    (hfirst : Expansion (fun s ↦ s ^ (3 / 2 : ℝ))
      (fun s ↦ f concrete.center (inputs (1 / 2) s)) a b c) :
    ∃ C > 0, ∃ ε > 0, ∀ τ : ℝ, 0 < τ → τ < ε → ∀ j,
      let z := concrete.orbit (1 / 2) τ j
      |f z.2 (inputs (1 / 2) z.1) - a - b * z.1 ^ (3 / 2 : ℝ)| ≤ C * z.1 ^ 2 := by
  have hpath : DifferentiableAt ℝ (fun t : ℝ ↦ (concrete.center, ((0, t) : ℝ × ℝ))) 0 := by
    fun_prop
  have hd : DifferentiableAt ℝ (fun t : ℝ ↦ f concrete.center (0, t)) 0 :=
    (hf.differentiableAt two_ne_zero).comp (f := fun t : ℝ ↦ (concrete.center, (0, t))) 0 hpath
  have hβ : (0 : ℝ) < 1 / 2 := by norm_num
  have hβ' : (1 / 2 : ℝ) < 1 := by norm_num
  obtain ⟨C, hC, ε, hε, hu⟩ := concrete.uniformExpansion hf hc he hd.hasDerivAt hβ hβ'
  obtain ⟨K, hK, δ, hδ, hk⟩ := firstCycleBound hfirst
  obtain ⟨_, _, _, _, _, _, η, hη, ht⟩ := concrete.existsTube hβ hβ'
  refine ⟨2 * C + K, add_pos_of_pos_of_nonneg (mul_pos zero_lt_two hC) hK,
    min ε (min δ η), lt_min hε (lt_min hδ hη), ?_⟩
  intro τ hτ hs j z
  obtain ⟨hε', hδ', hη'⟩ := (lt_min_iff.mp hs).imp_right lt_min_iff.mp
  have h := ht τ hτ hη'
  have hz : 0 < z.1 := h.pos j
  have hzτ : z.1 ≤ τ := h.decreasing.antitone (Nat.zero_le j)
  have hj := hu τ hτ hε' j
  have h₀ := hu z.1 hz (hzτ.trans_lt hε') 0
  have ha := hk z.1 hz (hzτ.trans_lt hδ')
  have hpow : (1 : ℝ) + 1 / 2 = 3 / 2 := by norm_num
  have hinit : concrete.orbit (1 / 2) z.1 0 = (z.1, concrete.center) := rfl
  simp only [hinit, hpow] at h₀ hj
  rw [abs_le] at h₀ hj ha ⊢
  constructor
  · linarith only [h₀.2, hj.1, ha.1]
  · linarith only [h₀.1, hj.2, ha.2]

/-- Helper for lem:fixed-continuation. The uniform first-order expansion
of each odd coordinate has the same coefficient as at the initial boundary. -/
private theorem uniformOddEntry (q : State → ℝ) (hq : ContDiff ℝ 2 q) {a b c : ℝ}
    (hfirst : Expansion (fun s ↦ s ^ (3 / 2 : ℝ))
      (fun s ↦ q (concrete.oddOutput concrete.center (s, s ^ (3 / 2 : ℝ)))) a b c) :
    ∃ C > 0, ∃ ε > 0, ∀ τ : ℝ, 0 < τ → τ < ε → ∀ j,
      let z := concrete.orbit (1 / 2) τ j
      |q (concrete.oddOutput z.2 (inputs (1 / 2) z.1)) - a - b * z.1 ^ (3 / 2 : ℝ)| ≤
        C * z.1 ^ 2 := by
  let f := fun x u ↦ q (concrete.oddOutput x u)
  have hx : 0 < concrete.center.1 := by norm_num [center, concrete]
  have hf : ContDiffAt ℝ 2 (Function.uncurry f) (concrete.center, 0) :=
    hq.contDiffAt.comp _ (concrete.oddOutput_analytic hx concrete.firstTurn_pos).contDiffAt
  have hc (x : ℝ × ℝ) : f x 0 = q (cycleState concrete.γ concrete.o) := by
    simp only [f, oddOutput_zero]
  have he (s : ℝ) : f concrete.center (-s, 0) = f concrete.center (s, 0) := by
    simp only [f, oddOutput, Normalized.stage_neg]
  have hpow : (1 : ℝ) + 1 / 2 = 3 / 2 := by norm_num
  apply uniformCycleEntry f (c := c) hf hc he
  simpa only [f, inputs, hpow] using hfirst

/-- Helper for lem:fixed-continuation. The three normalized odd entries share
a quadratic remainder bound, with respective linear corrections `-3`, `-2`, `-2/3`. -/
private theorem uniformOddBounds :
    ∃ C > 0, ∃ ε > 0, ∀ τ : ℝ, 0 < τ → τ < ε → ∀ j,
      let z := concrete.orbit (1 / 2) τ j
      let w := concrete.oddOutput z.2 (inputs (1 / 2) z.1)
      |w.1 - 9 / 4 - (-3) * z.1 ^ (3 / 2 : ℝ)| ≤ C * z.1 ^ 2 ∧
      |w.2.1 - 3 / 4 - (-2) * z.1 ^ (3 / 2 : ℝ)| ≤ C * z.1 ^ 2 ∧
      |w.2.2 - 5 / 4 - (-2 / 3) * z.1 ^ (3 / 2 : ℝ)| ≤ C * z.1 ^ 2 := by
  have h := (firstUpdate correctionLimit).2
  have ha : ContDiff ℝ 2 (fun x : State ↦ x.1) := by fun_prop
  have hb : ContDiff ℝ 2 (fun x : State ↦ x.2.1) := by fun_prop
  have hc : ContDiff ℝ 2 (fun x : State ↦ x.2.2) := by fun_prop
  obtain ⟨A, hA, α, hα, hr⟩ := uniformOddEntry _ ha h.radial
  obtain ⟨B, hB, β, hβ, hm⟩ := uniformOddEntry _ hb h.mixed
  obtain ⟨C, hC, γ, hγ, ht⟩ := uniformOddEntry _ hc h.tangent
  refine ⟨A + B + C, add_pos (add_pos hA hB) hC, min α (min β γ),
    lt_min hα (lt_min hβ hγ), ?_⟩
  intro τ hτ hs j z w
  obtain ⟨ha', hb', hc'⟩ := (lt_min_iff.mp hs).imp_right lt_min_iff.mp
  have hsq := sq_nonneg z.1
  refine ⟨(hr τ hτ ha' j).trans ?_, (hm τ hτ hb' j).trans ?_, (ht τ hτ hc' j).trans ?_⟩
  all_goals apply mul_le_mul_of_nonneg_right _ hsq
  all_goals linarith

/-- Helper for lem:fixed-continuation. The two free entries after completing
and rescaling the cycle are smooth functions of the state and inputs. -/
private theorem rescaledSmooth :
    ContDiffAt ℝ 2 (fun y : (ℝ × ℝ) × ℝ × ℝ ↦
      concrete.rescaled (concrete.output y.1 y.2)) (concrete.center, 0) := by
  have hx : 0 < concrete.center.1 := by norm_num [center, concrete]
  have ho : ContDiffAt ℝ 2 (Function.uncurry concrete.output) (concrete.center, 0) :=
    (concrete.output_analytic hx concrete.firstTurn_pos).contDiffAt
  have hr : ContDiffAt ℝ 2 (Function.uncurry concrete.scaleRatio) (concrete.center, 0) :=
    concrete.scaleRatioAnalytic.contDiffAt
  simpa only [Function.uncurry, scaleRatio, rescaled, div_eq_mul_inv] using
    (ho.snd.fst.mul hr).prodMk ho.snd.snd

/-- Helper for lem:fixed-continuation. The successor's normalized entries
have the first-cycle coefficients when measured at the incoming scale. -/
private theorem uniformEvenEntry (q : ℝ × ℝ → ℝ) (hq : ContDiff ℝ 2 q) {a b c : ℝ}
    (hfirst : Expansion (fun s ↦ s ^ (3 / 2 : ℝ))
      (fun s ↦ q (concrete.orbit (1 / 2) s 1).2) a b c) :
    ∃ C > 0, ∃ ε > 0, ∀ τ : ℝ, 0 < τ → τ < ε → ∀ j,
      let z := concrete.orbit (1 / 2) τ
      |q (z (j + 1)).2 - a - b * (z j).1 ^ (3 / 2 : ℝ)| ≤ C * (z j).1 ^ 2 := by
  let f := fun x u ↦ q (concrete.rescaled (concrete.output x u))
  have hf : ContDiffAt ℝ 2 (Function.uncurry f) (concrete.center, 0) :=
    hq.contDiffAt.comp _ rescaledSmooth
  have hc (x : ℝ × ℝ) : f x 0 = q (concrete.rescaled (concrete.γ, concrete.center)) := by
    simp only [f, output_zero]
  have he (s : ℝ) : f concrete.center (-s, 0) = f concrete.center (s, 0) := by
    simp only [f, output, oddOutput, Normalized.stage_neg]
  exact uniformCycleEntry f hf hc he (a := a) (b := b) (c := c) hfirst

/-- Helper for lem:fixed-continuation. The reciprocal scale quotient
has amplitude derivative one, uniformly up to a quadratic remainder. -/
private theorem clockRatioExpansion :
    ∃ C > 0, ∃ ε > 0, ∀ τ : ℝ, 0 < τ → τ < ε → ∀ j,
      let z := concrete.orbit (1 / 2) τ j
      |concrete.scaleRatio z.2 (inputs (1 / 2) z.1) ^ (-(1 + 1 / 2 : ℝ)) - 1 -
        z.1 ^ (1 + 1 / 2 : ℝ)| ≤ C * z.1 ^ 2 := by
  let f := fun x u ↦ concrete.scaleRatio x u ^ (-(1 + 1 / 2 : ℝ))
  have hr : ContDiffAt ℝ 2 (Function.uncurry concrete.scaleRatio) (concrete.center, 0) :=
    concrete.scaleRatioAnalytic.contDiffAt
  have h0 : concrete.scaleRatio concrete.center (0, 0) = 1 := concrete.scaleRatio_zero _
  have hn : concrete.scaleRatio concrete.center (0, 0) ≠ 0 := h0.trans_ne one_ne_zero
  have hf : ContDiffAt ℝ 2 (Function.uncurry f) (concrete.center, 0) :=
    hr.rpow contDiffAt_const hn
  have hc (x : ℝ × ℝ) : f x 0 = 1 := by
    simp only [f, scaleRatio_zero, Real.one_rpow]
  have he (s : ℝ) : f concrete.center (-s, 0) = f concrete.center (s, 0) := by
    simp only [f, scaleRatio, output, oddOutput, Normalized.stage_neg]
  have hd : HasDerivAt (fun t ↦ f concrete.center (0, t)) 1 0 := by
    have h := concrete.scaleRatioDerivative.rpow_const (p := -(1 + 1 / 2 : ℝ)) (Or.inl hn)
    rw [h0, Real.one_rpow, concreteValues.2.2.1] at h
    have hg : concrete.γ = 9 / 4 := rfl
    dsimp only [f]
    norm_num [hg] at h ⊢
    exact h
  have hβ : (0 : ℝ) < 1 / 2 := half_pos zero_lt_one
  have hβ' : (1 / 2 : ℝ) < 1 := half_lt_self zero_lt_one
  simpa only [f, mul_one] using concrete.uniformExpansion hf hc he hd hβ hβ'

/-- Helper for lem:fixed-continuation. Dividing a relative power change
by the current amplitude gives an increment of the reciprocal scale. -/
private theorem clockChange {s t : ℝ} (hs : 0 < s) (ht : 0 < t) :
    clock (1 / 2) t - clock (1 / 2) s =
      ((t / s) ^ (-(1 + 1 / 2 : ℝ)) - 1) / s ^ (1 + 1 / 2 : ℝ) := by
  have hp := Real.rpow_pos_of_pos hs (1 + 1 / 2)
  have hq := Real.rpow_pos_of_pos ht (1 + 1 / 2)
  rw [Real.rpow_neg (div_pos ht hs).le, Real.div_rpow ht.le hs.le, inv_div, clock, clock]
  field_simp

/-- Helper for lem:fixed-continuation. The two fixed rates bound every
single increment, starting with the first cycle. -/
private theorem uniformClockBounds :
    ∃ ε > 0, ∀ τ : ℝ, 0 < τ → τ < ε → ∀ j,
      let z := concrete.orbit (1 / 2) τ
      1 / 2 ≤ clock (1 / 2) (z (j + 1)).1 - clock (1 / 2) (z j).1 ∧
      clock (1 / 2) (z (j + 1)).1 - clock (1 / 2) (z j).1 ≤ 3 / 2 := by
  obtain ⟨C, _, ε, hε, hx⟩ := clockRatioExpansion
  have hβ : (1 / 2 : ℝ) < 1 := half_lt_self zero_lt_one
  have hh : (0 : ℝ) < 1 / 2 := half_pos zero_lt_one
  obtain ⟨δ, hδ, hq⟩ := smallQuadratic hβ hh C
  obtain ⟨_, _, _, _, _, _, η, hη, ht⟩ := concreteContinuation
  refine ⟨min ε (min δ η), lt_min hε (lt_min hδ hη), ?_⟩
  intro τ hτ hs j z
  obtain ⟨hε', hδ', hη'⟩ := (lt_min_iff.mp hs).imp_right lt_min_iff.mp
  have h := (ht τ hτ hη').1
  have hz : (z j).1 ≤ τ := h.decreasing.antitone (Nat.zero_le j)
  have he := (hx τ hτ hε' j).trans (hq (z j).1 (h.pos j) (hz.trans_lt hδ'))
  have ha := Real.rpow_pos_of_pos (h.pos j) (1 + 1 / 2)
  rw [abs_le] at he
  rw [clockChange (h.pos j) (h.pos (j + 1)), concrete.scaleRatio_eq j (h.pos j),
    le_div_iff₀ ha, div_le_iff₀ ha]
  constructor
  · linarith only [he.1]
  · linarith only [he.2]

/-- Helper for lem:fixed-continuation. Summing the bounds on the increments
puts the trajectory in a tube with rates `1/2` and `3/2`. -/
private theorem fixedClockTube {τ B l L : ℝ} (h : concrete.Tube (1 / 2) τ B l L)
    (hb : ∀ j,
      let z := concrete.orbit (1 / 2) τ
      1 / 2 ≤ clock (1 / 2) (z (j + 1)).1 - clock (1 / 2) (z j).1 ∧
      clock (1 / 2) (z (j + 1)).1 - clock (1 / 2) (z j).1 ≤ 3 / 2) :
    concrete.Tube (1 / 2) τ B (1 / 2) (3 / 2) := by
  refine ⟨h.pos, h.decreasing, h.limit, h.errors, fun j ↦ (hb j).2, ?_⟩
  intro j
  induction j with
  | zero => simp [orbit]
  | succ j ih =>
    rw [Nat.cast_succ]
    constructor
    · linarith only [ih.1, (hb j).1]
    · linarith only [ih.2, (hb j).2]

/-- Helper for lem:fixed-continuation. A bounded clock increment makes the
incoming scale comparable to the outgoing one and the difference in their
amplitudes quadratic in the outgoing scale. -/
private theorem adjacentScales {s t : ℝ} (ht : 0 < t) (hm : t < s) (hs : s < 1)
    (hi : clock (1 / 2) t - clock (1 / 2) s ≤ 3 / 2) :
    s ≤ 3 * t ∧ 0 ≤ s ^ (3 / 2 : ℝ) - t ^ (3 / 2 : ℝ) ∧
      s ^ (3 / 2 : ℝ) - t ^ (3 / 2 : ℝ) ≤ 5 * t ^ 2 := by
  have hp := ht.trans hm
  have hr := Real.sqrt_pos.mpr ht
  have ha := Real.rpow_pos_of_pos hp (3 / 2)
  have hb := Real.rpow_pos_of_pos ht (3 / 2)
  have hu : s ^ (3 / 2 : ℝ) ≤ s := by
    rw [correction_eq hp]
    exact mul_le_of_le_one_right hp.le (Real.sqrt_le_one.mpr hs.le)
  have hv : t ^ (3 / 2 : ℝ) ≤ t := by
    rw [correction_eq ht]
    exact mul_le_of_le_one_right ht.le (Real.sqrt_le_one.mpr (hm.trans hs).le)
  have hpow : (1 : ℝ) + 1 / 2 = 3 / 2 := by norm_num
  rw [clock, clock, hpow] at hi
  field_simp at hi
  have hcomp : s ^ (3 / 2 : ℝ) ≤ 3 * t ^ (3 / 2 : ℝ) := by
    have hle := mul_le_of_le_one_right hb.le (hu.trans hs.le)
    linarith only [hi, hle, hb]
  have hst : s ≤ 3 * t := by
    rw [correction_eq hp, correction_eq ht, ← mul_assoc] at hcomp
    exact le_of_mul_le_mul_right
      ((mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hm.le) hp.le).trans hcomp) hr
  have hmono : t ^ (3 / 2 : ℝ) ≤ s ^ (3 / 2 : ℝ) := by
    apply Real.rpow_le_rpow ht.le hm.le
    norm_num
  refine ⟨hst, sub_nonneg.mpr hmono, ?_⟩
  have hprod := mul_le_mul hv (hu.trans hst) ha.le ht.le
  linarith only [hi, hprod, sq_nonneg t]

/-- Helper for lem:fixed-continuation. A linear term in the incoming
amplitude remains valid at the next scale with a quadratic remainder. -/
private theorem transferEntry {s t x a b C : ℝ} (ht : 0 < t) (hm : t < s) (hs : s < 1)
    (hi : clock (1 / 2) t - clock (1 / 2) s ≤ 3 / 2)
    (hC : 0 < C) (hb : 0 ≤ b) (hb' : b ≤ 12)
    (h : |x - a - b * s ^ (3 / 2 : ℝ)| ≤ C * s ^ 2) :
    |x - a - b * t ^ (3 / 2 : ℝ)| ≤ (9 * C + 60) * t ^ 2 := by
  obtain ⟨hst, hpos, hdelta⟩ := adjacentScales ht hm hs hi
  have hsq := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (ht.trans hm).le hst 2) hC.le
  have h12 : (0 : ℝ) ≤ 12 := by norm_num
  have hcorr := mul_le_mul hb' hdelta hpos h12
  rw [abs_le] at h ⊢
  constructor
  · linarith only [h.1, hsq, mul_nonneg hb hpos, sq_nonneg t]
  · linarith only [h.2, hsq, hcorr]

/-- Helper for lem:fixed-continuation. The odd matrix uses the incoming
scale `z.1`. The even matrix after this cycle uses the new scale `w.1`,
so its correction terms start at `Z₂` and never apply to `Z₀`. -/
def EntryBounds (z w : Boundary) (C : ℝ) : Prop :=
  let s := z.1
  let t := w.1
  let E := concrete.evenMatrix w
  let Y := concrete.oddMatrix (1 / 2) z
  E 0 0 = 9 / 4 / t ^ 2 ∧ E 1 0 = E 0 1 ∧
    |E 0 1 - 3 / 2 / t - 10 * √t| ≤ C * t ∧
    |E 1 1 - 2 - 35 / 3 * t ^ (3 / 2 : ℝ)| ≤ C * t ^ 2 ∧
    Y 1 0 = Y 0 1 ∧ |Y 0 0 - 9 / 4 / s ^ 2 + 3 / √s| ≤ C ∧
    |Y 0 1 - 3 / 4 / s + 2 * √s| ≤ C * s ∧
    |Y 1 1 - 5 / 4 + 2 / 3 * s ^ (3 / 2 : ℝ)| ≤ C * s ^ 2

/-- Helper for lem:fixed-continuation. Undoing the diagonal rescaling
converts a quadratic normalized error into a bounded radial error. -/
private theorem rawRadialBound {s x C : ℝ} (hs : 0 < s)
    (h : |x - 9 / 4 - (-3) * s ^ (3 / 2 : ℝ)| ≤ C * s ^ 2) :
    |x / s ^ 2 - 9 / 4 / s ^ 2 + 3 / √s| ≤ C := by
  have hr := Real.sqrt_pos.mpr hs
  have he : 3 / √s = 3 * √s / s := by
    rw [div_eq_div_iff hr.ne' hs.ne', mul_assoc, ← sq, Real.sq_sqrt hs.le]
  have hd : x / s ^ 2 - 9 / 4 / s ^ 2 + 3 / √s =
      (x - 9 / 4 - (-3) * s ^ (3 / 2 : ℝ)) / s ^ 2 := by
    rw [he, correction_eq hs]
    field_simp
    ring
  rwa [hd, abs_div, abs_of_pos (pow_pos hs 2), div_le_iff₀ (pow_pos hs 2)]

/-- Helper for lem:fixed-continuation. The mixed entry loses one power
of the scale under the inverse congruence. -/
private theorem rawMixedBound {s x C : ℝ} (hs : 0 < s)
    (h : |x - 3 / 4 - (-2) * s ^ (3 / 2 : ℝ)| ≤ C * s ^ 2) :
    |x / s - 3 / 4 / s + 2 * √s| ≤ C * s := by
  have hd : x / s - 3 / 4 / s + 2 * √s =
      (x - 3 / 4 - (-2) * s ^ (3 / 2 : ℝ)) / s := by
    rw [correction_eq hs]
    field_simp
    ring
  rwa [hd, abs_div, abs_of_pos hs, div_le_iff₀ hs, mul_assoc, ← sq]

/-- Helper for lem:fixed-continuation. At the new scale the normalized
mixed correction becomes the term `10 * √t` in the even matrix. -/
private theorem evenMixedBound {t x C : ℝ} (ht : 0 < t)
    (h : |x - 3 / 2 - 10 * t ^ (3 / 2 : ℝ)| ≤ C * t ^ 2) :
    |x / t - 3 / 2 / t - 10 * √t| ≤ C * t := by
  have hd : x / t - 3 / 2 / t - 10 * √t =
      (x - 3 / 2 - 10 * t ^ (3 / 2 : ℝ)) / t := by
    rw [correction_eq ht]
    field_simp
  rwa [hd, abs_div, abs_of_pos ht, div_le_iff₀ ht, mul_assoc, ← sq]

/-- Helper for lem:fixed-continuation. Undoing the two congruences at
their respective scales gives the bounds in eq:fixed-tube. -/
private theorem rawEntryBounds {z w : Boundary} {C : ℝ} (hs : 0 < z.1) (ht : 0 < w.1)
    (hm : |w.2.1 - 3 / 2 - 10 * w.1 ^ (3 / 2 : ℝ)| ≤ C * w.1 ^ 2)
    (hy : |w.2.2 - 2 - 35 / 3 * w.1 ^ (3 / 2 : ℝ)| ≤ C * w.1 ^ 2)
    (ho : let w := concrete.oddOutput z.2 (inputs (1 / 2) z.1)
          |w.1 - 9 / 4 - (-3) * z.1 ^ (3 / 2 : ℝ)| ≤ C * z.1 ^ 2 ∧
          |w.2.1 - 3 / 4 - (-2) * z.1 ^ (3 / 2 : ℝ)| ≤ C * z.1 ^ 2 ∧
          |w.2.2 - 5 / 4 - (-2 / 3) * z.1 ^ (3 / 2 : ℝ)| ≤ C * z.1 ^ 2) :
    EntryBounds z w C := by
  have hg : concrete.γ = 9 / 4 := rfl
  simp only [EntryBounds, evenMatrix, oddMatrix, rawEntries, RealSymmetric2.matrix_eq,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one, Matrix.of_apply, hg, true_and]
  refine ⟨evenMixedBound ht hm, hy, rawRadialBound hs ho.1, rawMixedBound hs ho.2.1, ?_⟩
  simpa only [neg_div, neg_mul, sub_neg_eq_add] using ho.2.2

/-- Helper for lem:fixed-continuation. The initial even matrix is prescribed
exactly, before any of the positive-index correction terms appear. -/
private theorem initialEvenMatrix (τ : ℝ) :
    concrete.evenMatrix (concrete.orbit (1 / 2) τ 0) =
      !![9 / (4 * τ ^ 2), 3 / (2 * τ); 3 / (2 * τ), 2] := by
  have he : (concrete.γ, concrete.center) = ((9 / 4, 3 / 2, 2) : State) := by
    norm_num [center, concrete]
  simp only [orbit, evenMatrix, he, rawEntries, RealSymmetric2.matrix_eq, div_div]

/-- lem:fixed-continuation (Lemma 4). At all sufficiently small positive
initial scales, both updates remain feasible and the scales decrease to zero.
The growth rates for the reciprocal power are `1/2` and `3/2`. Starting
with the exact initial matrix, each cycle gives the expansion of `Z₂ⱼ₊₁`
at the current scale and of `Z₂ⱼ₊₂` at the next scale, uniformly in `τ` and `j`. -/
theorem concreteEntryContinuation :
    ∃ B > 0, ∃ C > 0, ∃ ε > 0, ∀ τ : ℝ, 0 < τ → τ < ε →
      let z := concrete.orbit (1 / 2) τ
      concrete.Tube (1 / 2) τ B (1 / 2) (3 / 2) ∧
      concrete.evenMatrix (z 0) = !![9 / (4 * τ ^ 2), 3 / (2 * τ); 3 / (2 * τ), 2] ∧
      ∀ j, concrete.FeasibleCycle (1 / 2) (z j) ∧ EntryBounds (z j) (z (j + 1)) C := by
  obtain ⟨B, hB, _, _, _, _, ε, hε, ht⟩ := concreteContinuation
  obtain ⟨δ, hδ, hd⟩ := uniformClockBounds
  obtain ⟨D, hD, η, hη, ho⟩ := uniformOddBounds
  have hf : ContDiff ℝ 2 (fun x : ℝ × ℝ ↦ x.1) := by fun_prop
  have hg : ContDiff ℝ 2 (fun x : ℝ × ℝ ↦ x.2) := by fun_prop
  obtain ⟨A, hA, α, hα, hm⟩ := uniformEvenEntry _ hf nextBoundary.mixed
  obtain ⟨F, hF, φ, hφ, hy⟩ := uniformEvenEntry _ hg nextBoundary.tangent
  let K := A + F
  have hK : 0 < K := add_pos hA hF
  refine ⟨B, hB, max D (9 * K + 60), lt_max_of_lt_left hD,
    min (min ε δ) (min η (min α (min φ 1))),
    lt_min (lt_min hε hδ) (lt_min hη (lt_min hα (lt_min hφ zero_lt_one))), ?_⟩
  intro τ hτ hs z
  obtain ⟨he, hv⟩ := lt_min_iff.mp hs
  obtain ⟨he', hd'⟩ := lt_min_iff.mp he
  obtain ⟨hη', hv'⟩ := lt_min_iff.mp hv
  obtain ⟨hα', hφ', h₁⟩ := (lt_min_iff.mp hv').imp_right lt_min_iff.mp
  obtain ⟨h, hfeas⟩ := ht τ hτ he'
  have htube := fixedClockTube h (hd τ hτ hd')
  refine ⟨htube, initialEvenMatrix τ, ?_⟩
  intro j
  have hlt : (z j).1 < 1 := lt_of_le_of_lt (h.decreasing.antitone (Nat.zero_le j)) h₁
  have hstep {x a b : ℝ} :=
    transferEntry (x := x) (a := a) (b := b) (h.pos (j + 1)) (h.decreasing (Nat.lt_succ_self j))
      hlt (htube.increment j) hK
  have hs₀ := sq_nonneg (z j).1
  have hmix := (hm τ hτ hα' j).trans
    (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right hF.le) hs₀)
  have htan := (hy τ hτ hφ' j).trans
    (mul_le_mul_of_nonneg_right (le_add_of_nonneg_left hA.le) hs₀)
  have hodd := mul_le_mul_of_nonneg_right (le_max_left D (9 * K + 60)) hs₀
  have heven := mul_le_mul_of_nonneg_right (le_max_right D (9 * K + 60))
    (sq_nonneg (z (j + 1)).1)
  obtain ⟨hr, hb, hc⟩ := ho τ hτ hη' j
  refine ⟨hfeas j, rawEntryBounds (h.pos j) (h.pos (j + 1)) ?_ ?_
    ⟨hr.trans hodd, hb.trans hodd, hc.trans hodd⟩⟩
  · refine (hstep ?_ ?_ hmix).trans heven
    all_goals norm_num
  · refine (hstep ?_ ?_ htan).trans heven
    all_goals norm_num

end DFPWolfe.AdaptivePolar
