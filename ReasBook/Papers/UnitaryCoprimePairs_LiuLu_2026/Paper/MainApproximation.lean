/-
Authors: Yankun Wang
-/

import UnitaryCoprimePairs_LiuLu_2026.Paper.PairSteinModel
import UnitaryCoprimePairs_LiuLu_2026.Paper.FiniteSteinGraph
import UnitaryCoprimePairs_LiuLu_2026.Paper.GaussianSteinBounds
import UnitaryCoprimePairs_LiuLu_2026.Paper.Probability
import UnitaryCoprimePairs_LiuLu_2026.Paper.DensityComparison

/-! Quantitative normal approximation for the concrete pair model. The last
step to a uniform theorem is an arithmetic lower bound on the variance. -/

open MeasureTheory ProbabilityTheory

namespace Paper.MainApproximation

private theorem rate_arithmetic {v c r : ℝ} {L : NNReal} {M : ℝ}
    (hc : 0 < c) (hr : 0 < r) (hM : 0 ≤ M) (hv : c*r^3 ≤ v) :
    (L : ℝ)*r^2*(4*r)^2*(1/Real.sqrt v)^3 +
        M*Real.sqrt (8*r^2*(4*r)^3*(1/Real.sqrt v)^4) ≤
      ((16*(L : ℝ)/(Real.sqrt c)^3) + M*Real.sqrt 512/c) * r^(-(1:ℝ)/2) := by
  let u := Real.sqrt c
  let t := Real.sqrt r
  have hu : 0 < u := Real.sqrt_pos.2 hc
  have ht : 0 < t := Real.sqrt_pos.2 hr
  have hu2 : u^2 = c := Real.sq_sqrt hc.le
  have ht2 : t^2 = r := Real.sq_sqrt hr.le
  have hlow : u*t^3 ≤ Real.sqrt v := by
    apply Real.le_sqrt_of_sq_le
    calc
      (u*t^3)^2 = u^2*(t^2)^3 := by ring
      _ = c*r^3 := by rw [hu2, ht2]
      _ ≤ v := hv
  have hi := one_div_le_one_div_of_le (show 0 < u*t^3 by positivity) hlow
  have hσ : 0 < Real.sqrt v := (show 0 < u*t^3 by positivity).trans_le hlow
  have hInv : 1/t = r^(-(1:ℝ)/2) := by
    have hexp : -(1:ℝ)/2 = -(1/2:ℝ) := by ring
    rw [hexp, Real.rpow_neg hr.le, ← Real.sqrt_eq_rpow]
    simp only [t, one_div]
  have hroot : Real.sqrt (8*r^2*(4*r)^3*(1/(u*t^3))^4) = Real.sqrt 512/(u^2*t) := by
    rw [← Real.sqrt_sq (show 0 ≤ Real.sqrt 512/(u^2*t) by positivity)]
    congr 1
    rw [← ht2]
    simp only [div_pow, Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 512)]
    field_simp [hu.ne', ht.ne']
    ring
  calc
    _ ≤ (L : ℝ)*r^2*(4*r)^2*(1/(u*t^3))^3 + M*Real.sqrt (8*r^2*(4*r)^3*(1/(u*t^3))^4) := by
      gcongr
    _ = ((16*(L : ℝ)/u^3) + M*Real.sqrt 512/c) * (1/t) := by
      rw [hroot, ← hu2, ← ht2]
      field_simp [hu.ne', ht.ne']
      ring
    _ = _ := by rw [hInv]

/-- For the paper's actual sample law the Wasserstein test estimate follows
from a pointwise cubic variance lower bound with a positive coefficient. -/
theorem exists_test_rate : ∃ (B : ℝ → ℝ), (∀ c > 0, 0 < B c) ∧
    ∀ (kind : PairKind) (l m n : ℕ) (hn : 0 < n) (hm : 0 < m) (c : ℝ),
      0 < c → c*(m:ℝ)^3 ≤ variance kind l m n →
      WassersteinMeasureBound (normalizedLaw kind l m n hn) standardNormal
        (B c * (m:ℝ)^(-(1:ℝ)/2)) := by
  obtain ⟨M,hM,L,hFactors⟩ := GaussianStein.exists_stein_factors
  let B (c : ℝ) := 1 + (16*(L:ℝ)/(Real.sqrt c)^3 + M*Real.sqrt 512/c)
  refine ⟨B, fun c hc => by dsimp [B]; positivity, ?_⟩
  intro kind l m n hn hm c hc hvar h hh
  let μ : Measure (Sample m n) := sampleLaw m n hn
  let Y := PairSteinModel.summand kind l m n
  let D := 4*m
  let b := 1 / PairSteinModel.deviation kind l m n
  let W := normalized kind l m n
  let Q := FiniteStein.quadraticSum Y edgeNeighborhood
  have hmR : 0 < (m:ℝ) := by exact_mod_cast hm
  have hv : 0 < variance kind l m n := (show 0 < c*(m:ℝ)^3 by positivity).trans_le hvar
  have hb : 0 ≤ b := by dsimp [b, PairSteinModel.deviation]; positivity
  have hW : FiniteStein.total Y = W := funext (PairSteinModel.sum_summand_eq_normalized kind l m n)
  have hY := PairSteinModel.abs_summand_le kind l m n hn
  have hmean := PairSteinModel.summand_mean_zero kind l m n hn
  have hind := PairSteinModel.independent_outside_sum kind l m n hn
  have hcard := PairSteinModel.card_neighborhood_le (m := m)
  have hsecond : (∫ x, FiniteStein.total Y x ^ 2 ∂μ) = 1 := by
    rw [hW]
    exact PairSteinModel.normalized_second_moment kind l m n hn hv
  have hQ : (∫ x, Q x ∂μ) = 1 := FiniteStein.integral_quadratic_eq_one μ Y edgeNeighborhood hmean hind hsecond
  have hQV : ProbabilityTheory.variance Q μ ≤
      8*(Fintype.card (PairIndex m) : ℝ)*(D:ℝ)^3*b^4 :=
    FiniteStein.quadratic_variance_bound μ Y edgeNeighborhood D hb hY hcard
      PairSteinModel.neighborhood_symm (PairSteinModel.independent_products kind l m n hn)
  have hEq : (∫ x, (1-Q x)^2 ∂μ) = ProbabilityTheory.variance Q μ := by
    rw [ProbabilityTheory.variance_eq_integral (measurable_of_finite Q).aemeasurable, hQ]
    apply integral_congr_ae
    filter_upwards with x
    ring
  obtain ⟨f,f',hf,hfM,hfL,hEqStein⟩ := hFactors h hh
  have hMeas := (measurable_of_finite W).aemeasurable (μ := μ)
  have hμmap : ((normalizedLaw kind l m n hn : ProbabilityMeasure ℝ) : Measure ℝ) = μ.map W := rfl
  have hIntW : Integrable h (μ.map W) :=
    (integrable_map_measure hh.continuous.aestronglyMeasurable hMeas).2
      (FiniteStein.integrable_finite μ (h ∘ W))
  refine ⟨hμmap.symm ▸ hIntW, GaussianStein.integrable_normal hh, ?_⟩
  rw [hμmap, integral_map hMeas hh.continuous.aestronglyMeasurable]
  change |(∫ x, h (W x) ∂μ) - (∫ t, h t ∂gaussianReal 0 1)| ≤ _
  have hGap : (∫ x, f' (W x) - W x * f (W x) ∂μ) =
      (∫ x, h (W x) ∂μ) - (∫ t, h t ∂gaussianReal 0 1) := by
    simp_rw [hEqStein]
    rw [integral_sub (FiniteStein.integrable_finite μ _) (integrable_const _)]
    simp
  rw [← hGap, ← hW]
  have hCount : (Fintype.card (PairIndex m) : ℝ) ≤ (m:ℝ)^2 := by
    exact_mod_cast PairSteinModel.card_index_le m
  calc
    _ ≤ (L : ℝ)*(Fintype.card (PairIndex m):ℝ)*(D:ℝ)^2*b^3 +
        M*Real.sqrt (∫ x, (1-Q x)^2 ∂μ) :=
      FiniteStein.residual_bound μ Y edgeNeighborhood D hb hM hY hcard hmean hind hf hfL hfM
    _ ≤ (L:ℝ)*(m:ℝ)^2*(4*(m:ℝ))^2*b^3 +
        M*Real.sqrt (8*(m:ℝ)^2*(4*(m:ℝ))^3*b^4) := by
      rw [hEq]
      simp only [D, Nat.cast_mul, Nat.cast_ofNat] at hQV ⊢
      gcongr
      exact hQV.trans (by gcongr)
    _ ≤ ((16*(L:ℝ)/(Real.sqrt c)^3) + M*Real.sqrt 512/c) * (m:ℝ)^(-(1:ℝ)/2) :=
      rate_arithmetic hc hmR hM hvar
    _ ≤ _ := by
      apply mul_le_mul_of_nonneg_right _ (by positivity)
      dsimp [B]
      linarith

/-- The uniform arithmetic input for the two principal rate statements. -/
def CubicVarianceLower (kind : PairKind) : Prop :=
  ∀ l : ℕ, 0 < l → ∃ N : ℕ, 0 < N ∧ ∃ c : ℝ, 0 < c ∧
    ∀ m n : ℕ, 2 ≤ m → 2 ≤ n → l ≤ n → N < n → c*(m:ℝ)^3 ≤ variance kind l m n

/-- Conditional rate with exactly the quantifiers of the source; in particular
`B` and the cutoff do not depend on `n` or `m`. -/
theorem uniform_testRate_of_variance (kind : PairKind) (hvar : CubicVarianceLower kind) :
    ∀ l : ℕ, 0 < l → ∃ N : ℕ, 0 < N ∧ ∃ B : ℝ, 0 < B ∧
      ∀ m n : ℕ, 2 ≤ m → ∀ hn : 2 ≤ n, l ≤ n → N < n →
        WassersteinMeasureBound (normalizedLaw kind l m n (by omega)) standardNormal
          (B*(m:ℝ)^(-(1:ℝ)/2)) := by
  obtain ⟨B,hB,hRate⟩ := exists_test_rate
  intro l hl
  obtain ⟨N,hN,c,hc,hLower⟩ := hvar l hl
  exact ⟨N,hN,B c,hB c hc, fun m n hm hn hlN hNn =>
    hRate kind l m n (by omega) (by omega) c hc (hLower m n hm hn hlN hNn)⟩

/-- The full semi-unitary statement follows from the cubic variance estimate. -/
theorem semi_main_of_cubic_variance (hvar : CubicVarianceLower .semi) :
    MainTheoremStatement .semi :=
  DensityComparison.mainTheorem_of_testRate .semi (uniform_testRate_of_variance .semi hvar)

/-- The original unitary theorem requires only the Wasserstein conclusion. -/
theorem unitary_main_of_cubic_variance (hvar : CubicVarianceLower .unitary) :
    UnitaryMainStatement := by
  intro l hl
  obtain ⟨N,hN,B,hB,hRate⟩ := uniform_testRate_of_variance .unitary hvar l hl
  exact ⟨N,hN,B,hB,fun m n hm hn hln hNn =>
    DensityComparison.wassersteinMetric_le_of_test_bound (hRate m n hm hn hln hNn)⟩

end Paper.MainApproximation
