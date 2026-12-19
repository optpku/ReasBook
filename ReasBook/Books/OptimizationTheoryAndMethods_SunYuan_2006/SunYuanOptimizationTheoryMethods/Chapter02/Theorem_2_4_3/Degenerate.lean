/-
Authors: Chenyi Li, Wanli Ma, Zichen Wang
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: optpku/ReasBook@f9674e6420188b5921fdbff7917aaf0e10cfa8a0:ReasBook/Books/OptimizationTheoryAndMethods_SunYuan_2006/README.md (Contributors).
-/

import SunYuanOptimizationTheoryMethods.Chapter02.Theorem_2_4_3
import SunYuanOptimizationTheoryMethods.Chapter02.Theorem_2_4_1.Degenerate

/-!
# The distinction between root order and a positive quotient in Sun–Yuan 2.4.3

The quartic from 2.4.1 also produces nonterminating, valid three-point runs.
Here the scaled error at the next step tends to zero faster than the product
of the first two errors. This rules out a positive quotient at the plastic number.
-/

open Filter Topology SecantQuartic

noncomputable section

namespace InterpolationQuartic

private def D (x y z : ℝ) := 2 + x^2 + y^2 + z^2 + x*y + x*z + y*z

private lemma formula {x y z : ℝ} (hx : x > y) (hy : y > z) :
    quadraticInterpolationStepDenominator objective x y z = D x y z / 4 ∧
    quadraticInterpolationStep objective x y z =
      (x+y) * (x+z) * (y+z) / (2 * D x y z) := by
  have hne : (x-y) * (x-z) * (y-z) ≠ 0 :=
    ne_of_gt (mul_pos (mul_pos (sub_pos.mpr hx) (sub_pos.mpr (hy.trans hx))) (sub_pos.mpr hy))
  have hden : quadraticInterpolationStepDenominator objective x y z = D x y z / 4 := by
    apply mul_right_cancel₀ hne
    rw [quadraticInterpolationStepDenominator_mul_commonDenominator hx.ne'
      (hy.trans hx).ne' hy.ne']
    unfold objective D
    ring
  have hnum : quadraticInterpolationStepNumerator objective x y z =
      (x+y) * (x+z) * (y+z) / 4 := by
    apply mul_right_cancel₀ hne
    rw [quadraticInterpolationStepNumerator_mul_commonDenominator hx.ne'
      (hy.trans hx).ne' hy.ne']
    unfold objective
    ring
  refine ⟨hden, ?_⟩
  rw [quadraticInterpolationStep, hnum, hden]
  ring

private structure Window (x y z : ℝ) : Prop where
  pos : 0 < z
  bounded : x ≤ 1
  left : 8 * y ≤ x
  right : 8 * z ≤ y
  lower : 16 * x^2 * y ≤ z

private lemma step {x y z : ℝ} (w : Window x y z) :
    let u := quadraticInterpolationStep objective x y z
    x > y ∧ y > z ∧ quadraticInterpolationStepDenominator objective x y z ≠ 0 ∧
    Window y z u ∧ u ≤ 2 * x^2 * y := by
  intro u
  have hz := w.pos
  have hzy : z < y := by linarith [w.right]
  have hy := hz.trans hzy
  have hyx : y < x := by linarith [w.left]
  have hx := hy.trans hyx
  have hzx := hzy.trans hyx
  have hx1 := w.bounded
  have hy1 := hyx.le.trans hx1
  have hz1 := hzy.le.trans hy1
  have hd : 2 ≤ D x y z := by
    unfold D
    linarith [sq_nonneg x, sq_nonneg y, sq_nonneg z, mul_pos hx hy, mul_pos hx hz, mul_pos hy hz]
  have hd' : D x y z ≤ 8 := by
    unfold D
    nlinarith [mul_le_mul hx1 hy1 hy.le zero_le_one, mul_le_mul hx1 hz1 hz.le zero_le_one,
      mul_le_mul hy1 hz1 hz.le zero_le_one]
  have hd0 : 0 < D x y z := by linarith
  have hd2 := mul_pos (show (0 : ℝ) < 2 by norm_num) hd0
  obtain ⟨hden, he⟩ := formula hyx hzy
  have hlo : x^2*y / 16 ≤ u := by
    unfold u
    rw [he]
    apply div_le_div₀ (by positivity) _ hd2 (by linarith)
    rw [sq]
    gcongr <;> linarith
  have hh : u ≤ 2 * x^2 * y := by
    unfold u
    rw [he]
    have hp : (x+y)*(x+z)*(y+z) ≤ (2*x)*(2*x)*(2*y) := by
      gcongr <;> linarith
    apply (div_le_iff₀ hd2).mpr
    calc
      _ ≤ _ := hp
      _ = 2 * x^2 * y * 4 := by ring
      _ ≤ _ := by gcongr; linarith
  have hu : 0 < u := lt_of_lt_of_le (by positivity) hlo
  refine ⟨hyx, hzy, by rw [hden]; positivity,
    ⟨hu, hy1, w.right, by linarith [w.lower], ?_⟩, hh⟩
  calc
    16*y^2*z ≤ (8*y)^2 * (8*z) / 16 := by
      nlinarith [mul_nonneg (sq_nonneg y) hz.le]
    _ ≤ x^2*y / 16 := by gcongr <;> first | exact w.left | exact w.right
    _ ≤ u := hlo

/-- A positive plastic-order quotient would force a positive limit for the
coefficient of the two oldest errors. -/
private lemma plastic {x : ℕ → ℝ} (hx : ∀ k, 0 < x k)
    (hsmall : ∀ k, x (k+3) ≤ 2 * x k ^ 2 * x (k+1)) :
    ¬ ∃ β, HasQOrderConvergenceTo x 0 quadraticInterpolationOrder β := by
  rintro ⟨β, hq⟩
  let p := quadraticInterpolationOrder
  have hp : 1 < p := quadraticInterpolationOrder_one_lt
  let R := fun k : ℕ => x (k+1) / (x k ^ p)
  have hR : Tendsto R atTop (𝓝 β) := by
    apply hq.ratio_tendsto.congr'
    filter_upwards with k
    simp only [qErrorRatio, R, sub_zero, Real.norm_eq_abs, abs_of_pos (hx _)]
    rfl
  let q := p^2 - 1
  have hqp : p * q = 1 := by
    have h : p^3 = p+1 := quadraticInterpolationOrder_isRoot
    dsimp [q]
    nlinarith
  have hrec (k : ℕ) :
      R (k+2) * (R (k+1) ^ p) * (R k ^ q) = x (k+3) / (x k * x (k+1)) := by
    have h1 : p * p = q+1 := by dsimp [q]; ring
    have hx0 := hx k
    have hx1 := hx (k+1)
    have hx2 := hx (k+2)
    unfold R
    rw [Real.div_rpow hx2.le (by positivity), Real.div_rpow hx1.le (by positivity),
      ← Real.rpow_mul hx1.le, ← Real.rpow_mul hx0.le, hqp, Real.rpow_one, h1,
      Real.rpow_add hx1, Real.rpow_one]
    field_simp
  have hR' : Tendsto (fun n => R (n+1)) atTop (𝓝 β) := hR.comp (tendsto_add_atTop_nat 1)
  have hR'' : Tendsto (fun n => R (n+2)) atTop (𝓝 β) := hR.comp (tendsto_add_atTop_nat 2)
  have hpos := (hR''.mul (hR'.rpow_const (p := p) (Or.inl hq.beta_pos.ne'))).mul
    (hR.rpow_const (p := q) (Or.inl hq.beta_pos.ne'))
  have hzero : Tendsto (fun n => 2 * x n) atTop (𝓝 0) := by
    simpa using! hq.tendsto.const_mul 2
  have hle : β * β ^ p * β ^ q ≤ 0 := by
    apply le_of_tendsto_of_tendsto hpos hzero
    filter_upwards with n
    change R (n+2) * R (n+1)^p * R n ^ q ≤ _
    rw [hrec]
    apply (div_le_iff₀ (mul_pos (hx _) (hx _))).mpr
    exact (hsmall n).trans_eq (by ring)
  have := hq.beta_pos
  exact (by positivity : 0 < β * β ^ p * β ^ q).not_ge hle

/-- In every neighborhood there are three distinct positive starting points
whose run remains valid forever and violates the strict quotient conclusion. -/
theorem failure_of_positive_plastic_quotient (δ : ℝ) (hδ : 0 < δ) :
    ∃ a b c : ℝ, let x := quadraticInterpolationSequence objective a b c
      |a - 0| < δ ∧ |b - 0| < δ ∧ |c - 0| < δ ∧
      IsValidQuadraticInterpolationRun objective 0 x ∧
      ¬ ∃ β, HasQOrderConvergenceTo x 0 quadraticInterpolationOrder β := by
  let a := min (δ / 2) (1 / 16)
  let b := a / 8
  let c := b / 8
  let x := quadraticInterpolationSequence objective a b c
  have ha : 0 < a := by unfold a; positivity
  have hb : 0 < b := by unfold b; positivity
  have hc : 0 < c := by unfold c; positivity
  have ha1 : a ≤ 1 / 16 := min_le_right _ _
  have hd : a < δ := (min_le_left _ _).trans_lt (half_lt_self hδ)
  have w (k : ℕ) : Window (x k) (x (k+1)) (x (k+2)) := by
    induction k with
    | zero =>
      change Window a b c
      refine ⟨hc, by linarith, by unfold b; linarith, by unfold c; linarith, ?_⟩
      have h : 16*a^2 ≤ 1 / 8 := by nlinarith
      unfold c
      linarith [mul_le_mul_of_nonneg_right h hb.le]
    | succ k ih =>
      change Window (x (k+1)) (x (k+2)) (x (k+3))
      have he : x (k+3) = quadraticInterpolationStep objective (x k) (x (k+1)) (x (k+2)) :=
        quadraticInterpolationSequence_step_eq objective a b c k
      rw [he]
      exact (step ih).2.2.2.1
  have hx (k : ℕ) : 0 < x k :=
    ((w k).pos.trans (step (w k)).2.1).trans (step (w k)).1
  refine ⟨a, b, c, ?_, ?_, ?_, ?_, plastic hx ?_⟩
  · simpa [abs_of_pos ha] using hd
  · rw [sub_zero, abs_of_pos hb]; unfold b; linarith
  · rw [sub_zero, abs_of_pos hc]; unfold c b; linarith
  · exact ⟨fun k => (step (w k)).1.ne',
      fun k => ((step (w k)).2.1.trans (step (w k)).1).ne',
      fun k => (step (w k)).2.1.ne', fun k => (step (w k)).2.2.1⟩
  · intro k
    rw [quadraticInterpolationSequence_step_eq]
    exact (step (w k)).2.2.2.2

theorem counterexample :
    ContDiff ℝ 4 objective ∧ deriv objective 0 = 0 ∧ iteratedDeriv 2 objective 0 ≠ 0 ∧
    ¬ ∃ δ > 0, ∀ a b c : ℝ, let x := quadraticInterpolationSequence objective a b c
      |a - 0| < δ → |b - 0| < δ → |c - 0| < δ →
      IsValidQuadraticInterpolationRun objective 0 x →
      ∃ β, HasQOrderConvergenceTo x 0 quadraticInterpolationOrder β := by
  refine ⟨by unfold objective; fun_prop, by simp [gradient], by simp [curvature], ?_⟩
  rintro ⟨δ, hδ, h⟩
  obtain ⟨a, b, c, ha, hb, hc, hv, hn⟩ := failure_of_positive_plastic_quotient δ hδ
  exact hn (h a b c ha hb hc hv)

end InterpolationQuartic
