/-
Authors: Chengliang Tan
Released under Apache 2.0 license as described in the file LICENSE.
Formalization tool: Quokka.
-/
module

public import HigherDerivativeSendov_2026.ReasLib.Analysis.Complex.EnclosingRadius
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Tactic

@[expose] public section

namespace Complex

open ComplexConjugate

/-- Subtracting the mean centers a triple and expresses its second moment through
its second elementary symmetric function. -/
private lemma centeredTripleMoments (p z₁ z₂ z₃ : ℂ)
    (hsum : z₁ + z₂ + z₃ = 3 * p) :
    (p - z₁) + (p - z₂) + (p - z₃) = 0 ∧
      (p - z₁) ^ 2 + (p - z₂) ^ 2 + (p - z₃) ^ 2 =
        6 * p ^ 2 - 2 * (z₁ * z₂ + z₁ * z₃ + z₂ * z₃) := by
  -- The first moment vanishes; expanding the second uses only the given mean.
  constructor
  · linear_combination -hsum
  · linear_combination (z₁ + z₂ + z₃ + p) * hsum

/-- The centered moments of a triple with the prescribed symmetric sums are
zero and `4 * (2 * lam - 1) * (lam - 2) / 3`. -/
private lemma symmetricSumCenteredMoments (lam w₂ w₃ w₄ : ℂ)
    (hsum : w₂ + w₃ + w₄ = 2 * (1 + lam))
    (hpair : w₂ * w₃ + w₂ * w₄ + w₃ * w₄ = 6 * lam) :
    let p := 2 * (1 + lam) / 3
    (p - w₂) + (p - w₃) + (p - w₄) = 0 ∧
      (p - w₂) ^ 2 + (p - w₃) ^ 2 + (p - w₄) ^ 2 =
        4 * ((2 * lam - 1) * (lam - 2)) / 3 := by
  -- Specialize the general centered-moment identity before simplifying coefficients.
  have hmean : w₂ + w₃ + w₄ = 3 * (2 * (1 + lam) / 3) := by
    linear_combination hsum
  obtain ⟨hzero, hsecond⟩ := centeredTripleMoments _ _ _ _ hmean
  refine ⟨hzero, ?_⟩
  rw [hsecond, hpair]
  ring

/-- For a centered triple, translating the origin adds three times the squared
norm of the translation to the sum of squared distances. -/
private lemma centeredTripleVariance (z₁ z₂ z₃ c : ℂ)
    (hsum : z₁ + z₂ + z₃ = 0) :
    ‖z₁ - c‖ ^ 2 + ‖z₂ - c‖ ^ 2 + ‖z₃ - c‖ ^ 2 =
      ‖z₁‖ ^ 2 + ‖z₂‖ ^ 2 + ‖z₃‖ ^ 2 + 3 * ‖c‖ ^ 2 := by
  -- Real and imaginary first moments cancel the two cross terms separately.
  have hre := congrArg re hsum
  have him := congrArg im hsum
  simp only [add_re, zero_re] at hre
  simp only [add_im, zero_im] at him
  simp only [Complex.sq_norm, normSq_apply, sub_re, sub_im]
  linear_combination -2 * c.re * hre - 2 * c.im * him

/-- The modulus of the second moment of a centered triple in a disk is at most
three times the squared radius. -/
private lemma centeredTripleSecondMomentBound (z₁ z₂ z₃ c : ℂ) (R : ℝ)
    (hsum : z₁ + z₂ + z₃ = 0) (hR : 0 ≤ R)
    (h₁ : ‖z₁ - c‖ ≤ R) (h₂ : ‖z₂ - c‖ ≤ R) (h₃ : ‖z₃ - c‖ ≤ R) :
    ‖z₁ ^ 2 + z₂ ^ 2 + z₃ ^ 2‖ ≤ 3 * R ^ 2 := by
  -- Variance bounds the sum of squared moduli, which bounds the second moment.
  have hvariance := centeredTripleVariance z₁ z₂ z₃ c hsum
  have hnorm : ‖z₁ ^ 2 + z₂ ^ 2 + z₃ ^ 2‖ ≤
      ‖z₁‖ ^ 2 + ‖z₂‖ ^ 2 + ‖z₃‖ ^ 2 := by
    simpa only [norm_pow] using
      (norm_add₃_le : ‖z₁ ^ 2 + z₂ ^ 2 + z₃ ^ 2‖ ≤
        ‖z₁ ^ 2‖ + ‖z₂ ^ 2‖ + ‖z₃ ^ 2‖)
  have hs₁ := sq_le_sq₀ (norm_nonneg (z₁ - c)) hR
  have hs₂ := sq_le_sq₀ (norm_nonneg (z₂ - c)) hR
  have hs₃ := sq_le_sq₀ (norm_nonneg (z₃ - c)) hR
  nlinarith [hs₁.mpr h₁, hs₂.mpr h₂, hs₃.mpr h₃, sq_nonneg ‖c‖]

/-- A point in a disk containing the origin has modulus at most twice its radius. -/
private lemma normLeTwiceRadius (z c : ℂ) (R : ℝ)
    (hc : ‖c‖ ≤ R) (hz : ‖z - c‖ ≤ R) : ‖z‖ ≤ 2 * R := by
  -- Split the displacement through the center.
  have htriangle := norm_add_le (z - c) c
  rw [sub_add_cancel] at htriangle
  linarith

/-- The prescribed second symmetric sum bounds `‖lam‖` by twice the squared
radius of any disk containing the four points. -/
private lemma symmetricPairDiskBound (lam w₂ w₃ w₄ c : ℂ) (R : ℝ)
    (hpair : w₂ * w₃ + w₂ * w₄ + w₃ * w₄ = 6 * lam)
    (hc : ‖c‖ ≤ R) (h₂ : ‖w₂ - c‖ ≤ R)
    (h₃ : ‖w₃ - c‖ ≤ R) (h₄ : ‖w₄ - c‖ ≤ R) :
    ‖lam‖ ≤ 2 * R ^ 2 := by
  -- Bound the three products after bounding each point by the disk diameter.
  have hR : 0 ≤ R := (norm_nonneg c).trans hc
  have hw₂ := normLeTwiceRadius w₂ c R hc h₂
  have hw₃ := normLeTwiceRadius w₃ c R hc h₃
  have hw₄ := normLeTwiceRadius w₄ c R hc h₄
  have hdiam : 0 ≤ 2 * R := by positivity
  have hp₂₃ := mul_le_mul hw₂ hw₃ (norm_nonneg w₃) hdiam
  have hp₂₄ := mul_le_mul hw₂ hw₄ (norm_nonneg w₄) hdiam
  have hp₃₄ := mul_le_mul hw₃ hw₄ (norm_nonneg w₄) hdiam
  have htriangle : ‖w₂ * w₃ + w₂ * w₄ + w₃ * w₄‖ ≤
      ‖w₂ * w₃‖ + ‖w₂ * w₄‖ + ‖w₃ * w₄‖ := norm_add₃_le
  rw [hpair] at htriangle
  simp only [norm_mul, norm_ofNat] at htriangle
  nlinarith

/-- The three elementary symmetric functions determine the monic cubic
vanishing at each of the three entries. -/
private lemma cubicVanishesAtEntry (a b c z : ℂ) (hz : z = a ∨ z = b ∨ z = c) :
    z ^ 3 - (a + b + c) * z ^ 2 + (a * b + a * c + b * c) * z - a * b * c = 0 := by
  -- One of the three factors vanishes, and expansion gives the coefficient form.
  have hzero : (z - a) * (z - b) * (z - c) = 0 := by
    rcases hz with rfl | rfl | rfl
    all_goals simp
  linear_combination hzero

/-- If three nonnegative numbers bounded by `D > 0` maximize the sum of their
pairwise products, the first number equals `D`. -/
private lemma eqOfMaximalTripleProducts (a b c D : ℝ)
    (ha₀ : 0 ≤ a) (hc₀ : 0 ≤ c) (hD : 0 < D)
    (ha : a ≤ D) (hb : b ≤ D) (hc : c ≤ D)
    (hsum : 3 * D ^ 2 ≤ a * b + a * c + b * c) : a = D := by
  -- Keeping the first factor visible turns maximality into a sharp linear bound.
  have hab := mul_le_mul_of_nonneg_left hb ha₀
  have hac := mul_le_mul_of_nonneg_left hc ha₀
  have hbc := mul_le_mul hb hc hc₀ hD.le
  nlinarith

/-- A point at the full diameter of a disk containing the origin is twice
the center. -/
private lemma eqDoubleCenterOfDiameter (z c : ℂ) (R : ℝ) (hR : 0 ≤ R)
    (hc : ‖c‖ ≤ R) (hz : ‖z - c‖ ≤ R) (hdiam : ‖z‖ = 2 * R) : z = 2 * c := by
  -- A parallelogram identity forces the remaining squared distance to vanish.
  have hid : ‖z - 2 * c‖ ^ 2 =
      2 * ‖z - c‖ ^ 2 + 2 * ‖c‖ ^ 2 - ‖z‖ ^ 2 := by
    simp only [Complex.sq_norm, normSq_apply, sub_re, sub_im, mul_re, mul_im,
      re_ofNat, im_ofNat]
    ring
  have hc₂ := (sq_le_sq₀ (norm_nonneg c) hR).mpr hc
  have hz₂ := (sq_le_sq₀ (norm_nonneg (z - c)) hR).mpr hz
  have hzero : ‖z - 2 * c‖ = 0 := by nlinarith [sq_nonneg ‖z - 2 * c‖]
  exact sub_eq_zero.mp (norm_eq_zero.mp hzero)

/-- The two symmetric sums exclude the endpoint `‖lam‖ = 3 / 2` for any
containing disk of squared radius at most `3 / 4`. -/
private lemma symmetricSumDiskStrictParameter (lam w₂ w₃ w₄ c : ℂ) (R : ℝ)
    (hsum : w₂ + w₃ + w₄ = 2 * (1 + lam))
    (hpair : w₂ * w₃ + w₂ * w₄ + w₃ * w₄ = 6 * lam)
    (hsmall : R ^ 2 ≤ 3 / 4) (hc : ‖c‖ ≤ R)
    (h₂ : ‖w₂ - c‖ ≤ R) (h₃ : ‖w₃ - c‖ ≤ R) (h₄ : ‖w₄ - c‖ ≤ R) :
    ‖lam‖ < 3 / 2 := by
  -- Equality in the diameter estimate would collapse all three entries.
  have hR : 0 ≤ R := (norm_nonneg c).trans hc
  have hlam := symmetricPairDiskBound lam w₂ w₃ w₄ c R hpair hc h₂ h₃ h₄
  by_contra hstrict
  have heq : ‖lam‖ = 3 / 2 := by nlinarith
  have hRpos : 0 < 2 * R := by nlinarith
  have hw₂ := normLeTwiceRadius w₂ c R hc h₂
  have hw₃ := normLeTwiceRadius w₃ c R hc h₃
  have hw₄ := normLeTwiceRadius w₄ c R hc h₄
  have htriangle : ‖w₂ * w₃ + w₂ * w₄ + w₃ * w₄‖ ≤
      ‖w₂ * w₃‖ + ‖w₂ * w₄‖ + ‖w₃ * w₄‖ := norm_add₃_le
  rw [hpair] at htriangle
  simp only [norm_mul, norm_ofNat, heq] at htriangle
  have hmax : 3 * (2 * R) ^ 2 ≤ ‖w₂‖ * ‖w₃‖ + ‖w₂‖ * ‖w₄‖ + ‖w₃‖ * ‖w₄‖ := by
    nlinarith
  have he₂ := eqOfMaximalTripleProducts _ _ _ _ (norm_nonneg w₂)
    (norm_nonneg w₄) hRpos hw₂ hw₃ hw₄ hmax
  have hmax₃ : 3 * (2 * R) ^ 2 ≤ ‖w₃‖ * ‖w₂‖ + ‖w₃‖ * ‖w₄‖ + ‖w₂‖ * ‖w₄‖ := by
    nlinarith [hmax]
  have he₃ := eqOfMaximalTripleProducts _ _ _ _ (norm_nonneg w₃)
    (norm_nonneg w₄) hRpos hw₃ hw₂ hw₄ hmax₃
  have hmax₄ : 3 * (2 * R) ^ 2 ≤ ‖w₄‖ * ‖w₂‖ + ‖w₄‖ * ‖w₃‖ + ‖w₂‖ * ‖w₃‖ := by
    nlinarith [hmax]
  have he₄ := eqOfMaximalTripleProducts _ _ _ _ (norm_nonneg w₄)
    (norm_nonneg w₃) hRpos hw₄ hw₂ hw₃ hmax₄
  have hz₂ := eqDoubleCenterOfDiameter w₂ c R hR hc h₂ he₂
  have hz₃ := eqDoubleCenterOfDiameter w₃ c R hR hc h₃ he₃
  have hz₄ := eqDoubleCenterOfDiameter w₄ c R hR hc h₄ he₄
  rw [hz₂, hz₃, hz₄] at hsum hpair
  have hroots : (2 * c - 1) * (c - 1) = 0 := by
    linear_combination hpair / 6 - hsum / 2
  rcases mul_eq_zero.mp hroots with hhalf | hone
  · have hcval : c = 1 / 2 := by linear_combination hhalf / 2
    have hlval : lam = 1 / 2 := by
      rw [hcval] at hpair
      linear_combination -hpair / 6
    norm_num [hlval] at heq
  · have hcval : c = 1 := sub_eq_zero.mp hone
    have hlval : lam = 2 := by
      rw [hcval] at hpair
      linear_combination -hpair / 6
    norm_num [hlval] at heq

/-- A nonzero complex number admits a unit rotation whose squared action sends
it to the negative real axis. -/
private lemma existsUnitNegativeSquare (u : ℂ) (hu : u ≠ 0) :
    ∃ q : ℂ, ‖q‖ = 1 ∧ q ^ 2 * u = -(‖u‖ : ℂ) := by
  -- Take a square root of the desired phase and use its norm to certify it is a unit.
  obtain ⟨q, hq⟩ := IsAlgClosed.exists_pow_nat_eq (-(‖u‖ : ℂ) / u) zero_lt_two
  have hqu : q ^ 2 * u = -(‖u‖ : ℂ) := (eq_div_iff hu).mp hq
  have hnorm : ‖q‖ ^ 2 * ‖u‖ = 1 * ‖u‖ := by
    simpa only [norm_mul, norm_pow, norm_neg, norm_real, Real.norm_eq_abs,
      abs_of_nonneg (norm_nonneg u), one_mul] using congrArg norm hqu
  have hsquare := mul_right_cancel₀ (norm_ne_zero_iff.mpr hu) hnorm
  have hunit : ‖q‖ = 1 := by nlinarith [norm_nonneg q]
  exact ⟨q, hunit, hqu⟩

/-- Three reals with zero sum and the same squared magnitude can have that
magnitude only if it is zero. -/
private lemma zeroOfEqualTripleSquares (a b c R : ℝ) (hsum : a + b + c = 0)
    (ha : a ^ 2 = R ^ 2) (hb : b ^ 2 = R ^ 2) (hc : c ^ 2 = R ^ 2) : R = 0 := by
  -- An odd number of signs cannot balance a nonzero common magnitude.
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp ha with ha | ha
  all_goals rcases sq_eq_sq_iff_eq_or_eq_neg.mp hb with hb | hb
  all_goals rcases sq_eq_sq_iff_eq_or_eq_neg.mp hc with hc | hc
  all_goals linarith

/-- A centered triple in a disk of positive radius has a negative real second
moment strictly smaller in magnitude than three times the squared radius. -/
private lemma centeredTripleNegativeMomentStrict (z₁ z₂ z₃ c : ℂ) (R m : ℝ)
    (hR : 0 < R) (hsum : z₁ + z₂ + z₃ = 0)
    (hmoment : z₁ ^ 2 + z₂ ^ 2 + z₃ ^ 2 = -(m : ℂ))
    (h₁ : ‖z₁ - c‖ ≤ R) (h₂ : ‖z₂ - c‖ ≤ R) (h₃ : ‖z₃ - c‖ ≤ R) :
    m < 3 * R ^ 2 := by
  -- Equality would put three collinear boundary points at equal distance from zero.
  have hvariance := centeredTripleVariance z₁ z₂ z₃ c hsum
  have hre := congrArg re hmoment
  have him := congrArg im hsum
  simp only [add_re, pow_two, mul_re, neg_re, ofReal_re] at hre
  simp only [add_im, zero_im] at him
  have hs₁ := (sq_le_sq₀ (norm_nonneg (z₁ - c)) hR.le).mpr h₁
  have hs₂ := (sq_le_sq₀ (norm_nonneg (z₂ - c)) hR.le).mpr h₂
  have hs₃ := (sq_le_sq₀ (norm_nonneg (z₃ - c)) hR.le).mpr h₃
  have hbudget : ‖z₁‖ ^ 2 + ‖z₂‖ ^ 2 + ‖z₃‖ ^ 2 + 3 * ‖c‖ ^ 2 ≤ 3 * R ^ 2 := by
    linarith
  rw [Complex.sq_norm, normSq_apply, Complex.sq_norm, normSq_apply,
    Complex.sq_norm, normSq_apply] at hbudget
  by_contra hstrict
  have hrealBudget : 2 * (z₁.re ^ 2 + z₂.re ^ 2 + z₃.re ^ 2) + 3 * ‖c‖ ^ 2 ≤ 0 := by
    nlinarith only [hre, hbudget, not_lt.mp hstrict]
  have hx₁ : z₁.re = 0 := by
    nlinarith only [hrealBudget, sq_nonneg z₁.re, sq_nonneg z₂.re, sq_nonneg z₃.re,
      sq_nonneg ‖c‖]
  have hx₂ : z₂.re = 0 := by
    nlinarith only [hrealBudget, sq_nonneg z₁.re, sq_nonneg z₂.re, sq_nonneg z₃.re,
      sq_nonneg ‖c‖]
  have hx₃ : z₃.re = 0 := by
    nlinarith only [hrealBudget, sq_nonneg z₁.re, sq_nonneg z₂.re, sq_nonneg z₃.re,
      sq_nonneg ‖c‖]
  have hc : c = 0 := by
    apply norm_eq_zero.mp
    nlinarith only [hrealBudget, sq_nonneg z₁.re, sq_nonneg z₂.re, sq_nonneg z₃.re,
      norm_nonneg c]
  rw [hc, sub_zero] at hs₁ hs₂ hs₃
  simp only [Complex.sq_norm, normSq_apply, hx₁, hx₂, hx₃, zero_mul, zero_add] at hs₁ hs₂ hs₃
  simp only [hx₁, hx₂, hx₃, zero_mul, zero_sub] at hre
  have hsumSquares : 3 * R ^ 2 ≤ z₁.im ^ 2 + z₂.im ^ 2 + z₃.im ^ 2 := by
    nlinarith only [hre, not_lt.mp hstrict]
  have hy₁ : z₁.im ^ 2 = R ^ 2 := by nlinarith only [hs₁, hs₂, hs₃, hsumSquares]
  have hy₂ : z₂.im ^ 2 = R ^ 2 := by nlinarith only [hs₁, hs₂, hs₃, hsumSquares]
  have hy₃ : z₃.im ^ 2 = R ^ 2 := by nlinarith only [hs₁, hs₂, hs₃, hsumSquares]
  have hzero := zeroOfEqualTripleSquares _ _ _ R him hy₁ hy₂ hy₃
  linarith

/-- A small containing disk yields strict parameter bounds and centered,
unit-rotated coordinates with negative real second moment. -/
private lemma centeredDiskParameters (lam w₂ w₃ w₄ c : ℂ) (R : ℝ)
    (hnorm : 1 ≤ ‖lam‖) (hsum : w₂ + w₃ + w₄ = 2 * (1 + lam))
    (hpair : w₂ * w₃ + w₂ * w₄ + w₃ * w₄ = 6 * lam)
    (hsmall : R ^ 2 ≤ 3 / 4) (hc : ‖c‖ ≤ R)
    (h₂ : ‖w₂ - c‖ ≤ R) (h₃ : ‖w₃ - c‖ ≤ R) (h₄ : ‖w₄ - c‖ ≤ R) :
    let p := 2 * (1 + lam) / 3
    let u := (2 * lam - 1) * (lam - 2)
    ‖lam‖ < 3 / 2 ∧ 0 < ‖u‖ ∧ ‖u‖ < 27 / 16 ∧
      ∃ q : ℂ, ‖q‖ = 1 ∧ q ^ 2 * u = -(‖u‖ : ℂ) ∧
        q * (p - w₂) + q * (p - w₃) + q * (p - w₄) = 0 ∧
        (q * (p - w₂)) ^ 2 + (q * (p - w₃)) ^ 2 + (q * (p - w₄)) ^ 2 =
          -((4 * ‖u‖ / 3 : ℝ) : ℂ) ∧
        ‖q * p - q * (p - c)‖ ≤ R ∧
        ‖q * (p - w₂) - q * (p - c)‖ ≤ R ∧
        ‖q * (p - w₃) - q * (p - c)‖ ≤ R ∧
        ‖q * (p - w₄) - q * (p - c)‖ ≤ R := by
  -- The symmetric sums give the centered moments and exclude the two roots of `u`.
  let p := 2 * (1 + lam) / 3
  let u := (2 * lam - 1) * (lam - 2)
  have hlam := symmetricSumDiskStrictParameter lam w₂ w₃ w₄ c R
    hsum hpair hsmall hc h₂ h₃ h₄
  have hu : u ≠ 0 := by
    intro hzero
    rcases mul_eq_zero.mp hzero with hhalf | htwo
    · have hlval : lam = 1 / 2 := by linear_combination hhalf / 2
      norm_num [hlval] at hnorm
    · have hlval : lam = 2 := sub_eq_zero.mp htwo
      norm_num [hlval] at hlam
  have hRnonneg : 0 ≤ R := (norm_nonneg c).trans hc
  have hpairBound := symmetricPairDiskBound lam w₂ w₃ w₄ c R hpair hc h₂ h₃ h₄
  have hR : 0 < R := by nlinarith only [hnorm, hpairBound, hRnonneg]
  obtain ⟨hmzero, hmsecond⟩ := symmetricSumCenteredMoments lam w₂ w₃ w₄ hsum hpair
  obtain ⟨q, hunit, hqu⟩ := existsUnitNegativeSquare u hu
  -- Centering and the unit rotation preserve every containing-disk inequality.
  have hrot (w : ℂ) : ‖q * (p - w) - q * (p - c)‖ = ‖w - c‖ := by
    have hdiff : q * (p - w) - q * (p - c) = -(q * (w - c)) := by ring
    rw [hdiff, norm_neg, norm_mul, hunit, one_mul]
  have hzsum : q * (p - w₂) + q * (p - w₃) + q * (p - w₄) = 0 := by
    linear_combination q * hmzero
  have hzsecond : (q * (p - w₂)) ^ 2 + (q * (p - w₃)) ^ 2 +
      (q * (p - w₄)) ^ 2 = -((4 * ‖u‖ / 3 : ℝ) : ℂ) := by
    push_cast
    linear_combination q ^ 2 * hmsecond + (4 / 3 : ℂ) * hqu
  have hd₂ : ‖q * (p - w₂) - q * (p - c)‖ ≤ R := (hrot w₂).trans_le h₂
  have hd₃ : ‖q * (p - w₃) - q * (p - c)‖ ≤ R := (hrot w₃).trans_le h₃
  have hd₄ : ‖q * (p - w₄) - q * (p - c)‖ ≤ R := (hrot w₄).trans_le h₄
  have hd₀ : ‖q * p - q * (p - c)‖ ≤ R := by
    rw [← mul_sub, sub_sub_cancel, norm_mul, hunit, one_mul]
    exact hc
  -- Strictness uses the impossibility of three opposite collinear boundary points.
  have hmomentBound := centeredTripleNegativeMomentStrict _ _ _ _ R (4 * ‖u‖ / 3)
    hR hzsum hzsecond hd₂ hd₃ hd₄
  have huBound : ‖u‖ < 27 / 16 := by nlinarith only [hmomentBound, hsmall]
  exact ⟨hlam, norm_pos_iff.mpr hu, huBound, q, hunit, hqu,
    hzsum, hzsecond, hd₀, hd₂, hd₃, hd₄⟩

/-- Every complex parameter has a Joukowski preimage of modulus at least one. -/
private lemma existsJoukowskiParameter (lam : ℂ) :
    ∃ k : ℂ, 1 ≤ ‖k‖ ∧ k ≠ 0 ∧ lam = (3 * k + 1) * (k + 3) / (8 * k) := by
  -- The two quadratic roots have product one, so one lies outside the open unit disk.
  obtain ⟨d, hd⟩ := IsAlgClosed.exists_pow_nat_eq ((8 * lam - 10) ^ 2 - 36) zero_lt_two
  let a := (8 * lam - 10 + d) / 6
  let b := (8 * lam - 10 - d) / 6
  have hab : a * b = 1 := by
    dsimp only [a, b]
    linear_combination -hd / 36
  have ha : 3 * a ^ 2 + (10 - 8 * lam) * a + 3 = 0 := by
    dsimp only [a]
    linear_combination hd / 12
  have hb : 3 * b ^ 2 + (10 - 8 * lam) * b + 3 = 0 := by
    dsimp only [b]
    linear_combination hd / 12
  have hproduct : ‖a‖ * ‖b‖ = 1 := by
    simpa only [norm_mul, norm_one] using congrArg norm hab
  have hroot : ∃ k : ℂ, 1 ≤ ‖k‖ ∧ 3 * k ^ 2 + (10 - 8 * lam) * k + 3 = 0 := by
    by_cases hlarge : 1 ≤ ‖a‖
    · exact ⟨a, hlarge, ha⟩
    · have hbLarge : 1 ≤ ‖b‖ := by
        nlinarith only [hproduct, not_le.mp hlarge, norm_nonneg a, norm_nonneg b]
      exact ⟨b, hbLarge, hb⟩
  obtain ⟨k, hkNorm, hkRoot⟩ := hroot
  have hk : k ≠ 0 := by
    intro hzero
    simp only [hzero, norm_zero] at hkNorm
    norm_num at hkNorm
  have height : (8 : ℂ) ≠ 0 := by norm_num
  refine ⟨k, hkNorm, hk, (eq_div_iff (mul_ne_zero height hk)).mpr ?_⟩
  linear_combination -hkRoot

/-- Three directions separated by `2π / 3` detect at least half the Euclidean
length of any vector in the plane. -/
private lemma threeDirectionsMax (x y : ℝ) :
    Real.sqrt (x ^ 2 + y ^ 2) / 2 ≤
      max x (max ((-x + Real.sqrt 3 * y) / 2) ((-x - Real.sqrt 3 * y) / 2)) := by
  -- If all three projections were smaller, their two sloping bounds would
  -- contradict the equation for the Euclidean length.
  let r := Real.sqrt (x ^ 2 + y ^ 2)
  have hnonneg : 0 ≤ x ^ 2 + y ^ 2 := add_nonneg (sq_nonneg x) (sq_nonneg y)
  have hrsq : r ^ 2 = x ^ 2 + y ^ 2 := Real.sq_sqrt hnonneg
  have hthree : (0 : ℝ) ≤ 3 := by norm_num
  have hsy : (Real.sqrt 3 * y) ^ 2 = 3 * y ^ 2 := by
    rw [mul_pow, Real.sq_sqrt hthree]
  by_contra hmax
  have hx : x < r / 2 := lt_of_le_of_lt (le_max_left _ _) (not_le.mp hmax)
  have hplus : (-x + Real.sqrt 3 * y) / 2 < r / 2 :=
    lt_of_le_of_lt ((le_max_left _ _).trans (le_max_right _ _)) (not_le.mp hmax)
  have hminus : (-x - Real.sqrt 3 * y) / 2 < r / 2 :=
    lt_of_le_of_lt ((le_max_right _ _).trans (le_max_right _ _)) (not_le.mp hmax)
  have hleft : 0 < r + x - Real.sqrt 3 * y := by linarith only [hplus]
  have hright : 0 < r + x + Real.sqrt 3 * y := by linarith only [hminus]
  have hprod := mul_pos hleft hright
  have hlength : 3 * y ^ 2 < (r + x) ^ 2 := by nlinarith only [hprod, hsy]
  have hgap : 0 < r - 2 * x := by linarith only [hx]
  have hsum : 0 < r + x := by linarith only [hleft, hright]
  have hpositive := mul_pos hgap hsum
  nlinarith only [hlength, hrsq, hpositive]

/-- The Joukowski parameter expresses the centered mean and quadratic invariant
as rational functions with only powers of the nonzero parameter in denominators. -/
private lemma joukowskiCenteredIdentities (lam k : ℂ) (hk : k ≠ 0)
    (hlam : lam = (3 * k + 1) * (k + 3) / (8 * k)) :
    2 * (1 + lam) / 3 = (k ^ 2 + 6 * k + 1) / (4 * k) ∧
    (2 * lam - 1) * (lam - 2) = 9 * (k ^ 2 - 1) ^ 2 / (32 * k ^ 2) := by
  -- Clear the nonzero parameter once in each rational identity.
  rw [hlam]
  constructor
  · field_simp [hk]
    ring
  · field_simp [hk]
    ring

/-- The centered Joukowski invariants have squared-modulus formulas in terms of
`‖k‖²`, `‖k² + 6k + 1‖²`, and `‖k² - 1‖²`. -/
private lemma joukowskiCenteredNorms (lam k : ℂ) (hk : k ≠ 0)
    (hlam : lam = (3 * k + 1) * (k + 3) / (8 * k)) :
    ‖2 * (1 + lam) / 3‖ ^ 2 = ‖k ^ 2 + 6 * k + 1‖ ^ 2 / (16 * ‖k‖ ^ 2) ∧
    ‖(2 * lam - 1) * (lam - 2)‖ = 9 * ‖k ^ 2 - 1‖ ^ 2 / (32 * ‖k‖ ^ 2) := by
  -- Norm multiplicativity transports the rational identities without coordinate expansion.
  obtain ⟨hmean, hinvariant⟩ := joukowskiCenteredIdentities lam k hk hlam
  rw [hmean, hinvariant]
  simp only [norm_div, norm_mul, norm_pow, norm_ofNat, div_pow, mul_pow]
  norm_num

/-- The Joukowski relation turns the squared modulus of `lam` into an explicit
product in the squared modulus and real part of its preimage. -/
private lemma joukowskiNormIdentity (lam k : ℂ) (hk : k ≠ 0)
    (hlam : lam = (3 * k + 1) * (k + 3) / (8 * k)) :
    64 * ‖k‖ ^ 2 * ‖lam‖ ^ 2 =
      (9 * ‖k‖ ^ 2 + 6 * k.re + 1) * (‖k‖ ^ 2 + 6 * k.re + 9) := by
  -- Compute the norms of the two affine factors, keeping division out of coordinates.
  have height : (8 : ℂ) ≠ 0 := by norm_num
  have hmul := (eq_div_iff (mul_ne_zero height hk)).mp hlam
  have hnorm := congrArg (fun z : ℂ ↦ ‖z‖ ^ 2) hmul
  have hleft : ‖3 * k + 1‖ ^ 2 = 9 * ‖k‖ ^ 2 + 6 * k.re + 1 := by
    simp only [Complex.sq_norm, normSq_apply, add_re, add_im, mul_re, mul_im,
      re_ofNat, im_ofNat, one_re, one_im]
    ring
  have hright : ‖k + 3‖ ^ 2 = ‖k‖ ^ 2 + 6 * k.re + 9 := by
    simp only [Complex.sq_norm, normSq_apply, add_re, add_im, re_ofNat, im_ofNat]
    ring
  simp only [norm_mul, mul_pow, norm_ofNat, hleft, hright] at hnorm
  nlinarith only [hnorm]

/-- The squared numerator of the centered mean in Joukowski coordinates
`t = ‖k‖² - 1` and `v = ‖k‖² + 6k.re + 1`. -/
private noncomputable def joukowskiMeanNumerator (t v : ℝ) : ℝ :=
  t ^ 2 + 36 * (t + 1) + 2 * (v - t - 2) * (t + 2) + (v - t - 2) ^ 2 / 9

/-- The squared numerator of the centered second moment in Joukowski coordinates. -/
private noncomputable def joukowskiMomentNumerator (t v : ℝ) : ℝ :=
  (t + 2) ^ 2 - (v - t - 2) ^ 2 / 9

/-- The squared Joukowski numerator norms are explicit polynomials in the
real parameters `t = ‖k‖² - 1` and `v = ‖k‖² + 6k.re + 1`. -/
private lemma joukowskiNumeratorIdentities (k : ℂ) :
    let t := ‖k‖ ^ 2 - 1
    let v := ‖k‖ ^ 2 + 6 * k.re + 1
    ‖k ^ 2 + 6 * k + 1‖ ^ 2 = joukowskiMeanNumerator t v ∧
    ‖k ^ 2 - 1‖ ^ 2 = joukowskiMomentNumerator t v ∧
    ((k ^ 2 + 6 * k + 1) * conj (k ^ 2 - 1)).re = t * v := by
  -- Compute each numerator at the coordinate level, before any rational transport.
  dsimp only
  simp only [Complex.sq_norm, normSq_apply]
  simp only [pow_two, add_re, add_im, sub_re, sub_im,
    mul_re, mul_im, re_ofNat, im_ofNat, one_re, one_im, conj_re, conj_im]
  dsimp only [joukowskiMeanNumerator, joukowskiMomentNumerator]
  refine ⟨?_, ?_, ?_⟩
  · ring
  · ring
  · ring

/-- The parameter region `1 ≤ ‖lam‖ < 3/2` and the strict second-moment bound
give all polynomial side conditions of the Joukowski certificates. -/
private lemma joukowskiParameterRegion (lam k : ℂ) (hlarge : 1 ≤ ‖k‖) (hk : k ≠ 0)
    (hlam : lam = (3 * k + 1) * (k + 3) / (8 * k))
    (hlower : 1 ≤ ‖lam‖) (hupper : ‖lam‖ < 3 / 2)
    (hu : ‖(2 * lam - 1) * (lam - 2)‖ < 27 / 16) :
    let t := ‖k‖ ^ 2 - 1
    let v := ‖k‖ ^ 2 + 6 * k.re + 1
    0 ≤ t ∧ 0 ≤ v ∧ 0 < 6 + t - v ∧
    0 ≤ -t ^ 2 + 2 * t * v + 32 * t - v ^ 2 + 4 * v + 32 ∧
    0 < -8 * t * v + 80 * t - v ^ 2 - 16 * v + 80 ∧
    0 < -8 * t ^ 2 - 2 * t * v + 22 * t + v ^ 2 - 4 * v + 22 := by
  -- The norm of the Joukowski preimage supplies a positive denominator.
  let S := ‖k‖ ^ 2
  let t := S - 1
  let v := S + 6 * k.re + 1
  have hS : 1 ≤ S := by nlinarith only [hlarge, norm_nonneg k]
  have hSpos : 0 < S := by linarith only [hS]
  have hcoord : S = k.re ^ 2 + k.im ^ 2 := by
    simp only [S, Complex.sq_norm, normSq_apply, ← sq]
  have hnorm : 64 * S * ‖lam‖ ^ 2 =
      (9 * S + 6 * k.re + 1) * (S + 6 * k.re + 9) :=
    joukowskiNormIdentity lam k hk hlam
  have hfactor : 64 * S * (‖lam‖ ^ 2 - 1) =
      3 * v * (3 * S + 2 * k.re + 3) := by
    dsimp only [v]
    nlinarith only [hnorm]
  have hsecondFactor : 0 < 3 * S + 2 * k.re + 3 := by
    nlinarith only [hcoord, sq_nonneg (k.re + 1 / 3), sq_nonneg k.im]
  have hproductNonneg : 0 ≤ 3 * v * (3 * S + 2 * k.re + 3) := by
    rw [← hfactor]
    have hnormSquare : 0 ≤ ‖lam‖ ^ 2 - 1 := by nlinarith only [hlower]
    positivity
  have hv : 0 ≤ v := by nlinarith only [hproductNonneg, hsecondFactor]
  -- The upper norm bound excludes real part at least `2/3`.
  have hx : k.re < 2 / 3 := by
    by_contra hnot
    have hfirst : 9 * S + 5 ≤ 9 * S + 6 * k.re + 1 := by linarith only [not_lt.mp hnot]
    have hsecond : S + 13 ≤ S + 6 * k.re + 9 := by linarith only [not_lt.mp hnot]
    have hfirstNonneg : 0 ≤ 9 * S + 6 * k.re + 1 := by linarith only [hfirst, hS]
    have hsecondNonneg : 0 ≤ S + 13 := by linarith only [hS]
    have hmult := mul_le_mul hfirst hsecond hsecondNonneg hfirstNonneg
    have hnormUpper : ‖lam‖ ^ 2 < 9 / 4 := by nlinarith only [hupper, hlower]
    have hupperProduct := mul_lt_mul_of_pos_left hnormUpper hSpos
    nlinarith only [hmult, hnorm, hupperProduct, sq_nonneg (3 * S - 11 / 3)]
  have hD₁ : -t ^ 2 + 2 * t * v + 32 * t - v ^ 2 + 4 * v + 32 = 36 * k.im ^ 2 := by
    dsimp only [t, v]
    nlinarith only [hcoord]
  have hD₂ : -8 * t * v + 80 * t - v ^ 2 - 16 * v + 80 =
      64 * S * (9 / 4 - ‖lam‖ ^ 2) := by
    dsimp only [t, v]
    nlinarith only [hnorm]
  obtain ⟨_, hmomentNorm⟩ := joukowskiCenteredNorms lam k hk hlam
  obtain ⟨_, hmomentPoly, _⟩ := joukowskiNumeratorIdentities k
  have hUeq : ‖(2 * lam - 1) * (lam - 2)‖ =
      9 * joukowskiMomentNumerator t v / (32 * S) := by
    simpa only [hmomentPoly] using hmomentNorm
  have hdenom : 32 * S ≠ 0 := by positivity
  have hUeqMul : ‖(2 * lam - 1) * (lam - 2)‖ * (32 * S) =
      9 * joukowskiMomentNumerator t v := (eq_div_iff hdenom).mp hUeq
  have hD₃ : -8 * t ^ 2 - 2 * t * v + 22 * t + v ^ 2 - 4 * v + 22 =
      32 * S * (27 / 16 - ‖(2 * lam - 1) * (lam - 2)‖) := by
    dsimp only [joukowskiMomentNumerator, t, v] at hUeqMul ⊢
    nlinarith only [hUeqMul]
  have ht : 0 ≤ t := sub_nonneg.mpr hS
  have hrealGap : 0 < 6 + t - v := by
    dsimp only [t, v]
    linarith only [hx]
  have hD₁nonneg : 0 ≤ -t ^ 2 + 2 * t * v + 32 * t - v ^ 2 + 4 * v + 32 := by
    rw [hD₁]
    positivity
  have hD₂pos : 0 < -8 * t * v + 80 * t - v ^ 2 - 16 * v + 80 := by
    rw [hD₂]
    have hgap : 0 < 9 / 4 - ‖lam‖ ^ 2 := by nlinarith only [hupper, hlower]
    positivity
  have hD₃pos : 0 < -8 * t ^ 2 - 2 * t * v + 22 * t + v ^ 2 - 4 * v + 22 := by
    rw [hD₃]
    positivity
  exact ⟨ht, hv, hrealGap, hD₁nonneg, hD₂pos, hD₃pos⟩

/-- A unit phase that makes a squared quotient negative real gives a stable
formula for the square of any quotient with the same denominator. -/
private lemma negativeQuotientSquare (A B k q : ℂ) (hk : k ≠ 0) (hB : B ≠ 0)
    (hphase : q ^ 2 * (B / k) ^ 2 = -((‖B / k‖ ^ 2 : ℝ) : ℂ)) :
    ((‖k‖ ^ 2 * ‖B‖ ^ 2 : ℝ) : ℂ) * (q * (A / k)) ^ 2 = -(A * conj B) ^ 2 := by
  -- Replace norms by products with conjugates, then cancel the nonzero quotient.
  have hconjk : conj k ≠ 0 := by
    intro hzero
    have h := congrArg conj hzero
    simp only [conj_conj, map_zero] at h
    exact hk h
  have hnorm (z : ℂ) : ((‖z‖ ^ 2 : ℝ) : ℂ) = conj z * z := by
    rw [Complex.sq_norm, normSq_eq_conj_mul_self]
  rw [hnorm] at hphase
  simp only [map_div₀] at hphase
  field_simp [hk, hconjk] at hphase
  have hcancel : q ^ 2 * B * conj k = -(conj B * k) := by
    linear_combination hphase
  rw [ofReal_mul, hnorm, hnorm]
  field_simp [hk, hconjk]
  linear_combination (A ^ 2 * conj B) * hcancel

/-- The unit-rotated centered mean has an explicit squared value in terms
of the Joukowski numerator and its conjugate moment numerator. -/
private lemma normalizedJoukowskiSquare (lam k q : ℂ) (hk : k ≠ 0)
    (hlam : lam = (3 * k + 1) * (k + 3) / (8 * k))
    (hu : (2 * lam - 1) * (lam - 2) ≠ 0)
    (hphase : q ^ 2 * ((2 * lam - 1) * (lam - 2)) =
      -(‖(2 * lam - 1) * (lam - 2)‖ : ℂ)) :
    ((16 * ‖k‖ ^ 2 * ‖k ^ 2 - 1‖ ^ 2 : ℝ) : ℂ) *
        (q * (2 * (1 + lam) / 3)) ^ 2 =
      -((k ^ 2 + 6 * k + 1) * conj (k ^ 2 - 1)) ^ 2 := by
  -- Scale out the positive factor in the quadratic invariant before applying the quotient identity.
  obtain ⟨hmean, hinvariant⟩ := joukowskiCenteredIdentities lam k hk hlam
  obtain ⟨_, hnormInvariant⟩ := joukowskiCenteredNorms lam k hk hlam
  have hB : k ^ 2 - 1 ≠ 0 := by
    intro hzero
    rw [hinvariant, hzero] at hu
    norm_num at hu
  have hnormQuotient : ‖(k ^ 2 - 1) / k‖ ^ 2 = ‖k ^ 2 - 1‖ ^ 2 / ‖k‖ ^ 2 := by
    rw [norm_div, div_pow]
  have hphaseQuotient : q ^ 2 * ((k ^ 2 - 1) / k) ^ 2 =
      -((‖(k ^ 2 - 1) / k‖ ^ 2 : ℝ) : ℂ) := by
    rw [hnormInvariant, hinvariant] at hphase
    rw [hnormQuotient]
    push_cast at hphase ⊢
    rw [div_pow]
    linear_combination (32 / 9 : ℂ) * hphase
  have hquotient := negativeQuotientSquare (k ^ 2 + 6 * k + 1) (k ^ 2 - 1) k q hk hB hphaseQuotient
  push_cast at hquotient
  rw [hmean]
  push_cast
  field_simp [hk] at hquotient ⊢
  linear_combination 16 * hquotient

/-- The normalized mean coordinates are rational functions of the Joukowski
numerator polynomials, with a nonnegative square-root cross term. -/
private lemma normalizedJoukowskiCoordinates (lam k q : ℂ) (hk : k ≠ 0)
    (hlam : lam = (3 * k + 1) * (k + 3) / (8 * k))
    (hu : (2 * lam - 1) * (lam - 2) ≠ 0) (hq : ‖q‖ = 1)
    (hphase : q ^ 2 * ((2 * lam - 1) * (lam - 2)) =
      -(‖(2 * lam - 1) * (lam - 2)‖ : ℂ))
    (hA : 0 ≤ (‖k‖ ^ 2 - 1) * (‖k‖ ^ 2 + 6 * k.re + 1)) :
    let S := ‖k‖ ^ 2
    let t := S - 1
    let v := S + 6 * k.re + 1
    let H := joukowskiMeanNumerator t v
    let L := joukowskiMomentNumerator t v
    let P := q * (2 * (1 + lam) / 3)
    let U := ‖(2 * lam - 1) * (lam - 2)‖
    0 < S ∧ 0 < L ∧ ‖P‖ ^ 2 = H / (16 * S) ∧ U = 9 * L / (32 * S) ∧
    P.re ^ 2 = (H * L - (t * v) ^ 2) / (16 * S * L) ∧
    P.im ^ 2 = (t * v) ^ 2 / (16 * S * L) ∧
    Real.sqrt (2 * U) * |P.im| = 3 * t * v / (16 * S) := by
  -- Fix stable names for the rational invariants and the two complex numerators.
  let S := ‖k‖ ^ 2
  let t := S - 1
  let v := S + 6 * k.re + 1
  let H := joukowskiMeanNumerator t v
  let L := joukowskiMomentNumerator t v
  let P := q * (2 * (1 + lam) / 3)
  let U := ‖(2 * lam - 1) * (lam - 2)‖
  let A := k ^ 2 + 6 * k + 1
  let B := k ^ 2 - 1
  let C := A * conj B
  have hS : 0 < S := sq_pos_of_ne_zero (norm_ne_zero_iff.mpr hk)
  have hB : B ≠ 0 := by
    obtain ⟨_, hinvariant⟩ := joukowskiCenteredIdentities lam k hk hlam
    intro hzero
    dsimp only [B] at hzero
    rw [hinvariant, hzero] at hu
    norm_num at hu
  have hnumerators : ‖A‖ ^ 2 = H ∧ ‖B‖ ^ 2 = L ∧ (A * conj B).re = t * v :=
    joukowskiNumeratorIdentities k
  obtain ⟨hH, hL, hreal⟩ := hnumerators
  have hLraw : ‖k ^ 2 - 1‖ ^ 2 = L := hL
  have hLpos : 0 < L := hL ▸ sq_pos_of_ne_zero (norm_ne_zero_iff.mpr hB)
  have hdenomPos : 0 < 16 * S := by positivity
  have hdenom : 16 * S ≠ 0 := hdenomPos.ne'
  have hdenomL : 16 * S * L ≠ 0 := by positivity
  obtain ⟨hmean, hmoment⟩ := joukowskiCenteredNorms lam k hk hlam
  have hnormP : ‖P‖ ^ 2 = H / (16 * S) := by
    dsimp only [P]
    rw [norm_mul, hq, one_mul, hmean, hH]
  have hU : U = 9 * L / (32 * S) := by simpa only [hLraw] using hmoment
  have hproductNorm : C.re ^ 2 + C.im ^ 2 = H * L := by
    have hnorm : ‖A * conj B‖ ^ 2 = H * L := by
      rw [norm_mul, mul_pow, norm_conj, hH, hL]
    simpa only [Complex.sq_norm, normSq_apply, ← sq] using hnorm
  have hnormMul : (P.re ^ 2 + P.im ^ 2) * (16 * S) = H := by
    have heq := (eq_div_iff hdenom).mp hnormP
    simpa only [Complex.sq_norm, normSq_apply, ← sq] using heq
  have hcomplexSquare : ((16 * S * L : ℝ) : ℂ) * P ^ 2 = -C ^ 2 := by
    simpa only [hLraw] using normalizedJoukowskiSquare lam k q hk hlam hu hphase
  have hrealSquare := congrArg re hcomplexSquare
  simp only [mul_re, ofReal_re, ofReal_im, zero_mul, sub_zero,
    neg_re, pow_two] at hrealSquare
  have hrealC : C.re = t * v := hreal
  rw [hrealC] at hrealSquare hproductNorm
  have hbetaMul : 16 * S * L * P.im ^ 2 = (t * v) ^ 2 := by
    linear_combination (L * hnormMul - hrealSquare - hproductNorm) / 2
  have halphaMul : 16 * S * L * P.re ^ 2 = H * L - (t * v) ^ 2 := by
    linear_combination L * hnormMul - hbetaMul
  have halpha : P.re ^ 2 = (H * L - (t * v) ^ 2) / (16 * S * L) := by
    apply (eq_div_iff hdenomL).mpr
    nlinarith only [halphaMul]
  have hbeta : P.im ^ 2 = (t * v) ^ 2 / (16 * S * L) := by
    apply (eq_div_iff hdenomL).mpr
    nlinarith only [hbetaMul]
  -- Both sides of the square-root identity are nonnegative, so squaring is reversible.
  have hrootArg : 0 ≤ 2 * U := by
    dsimp only [U]
    positivity
  have hrootSquare : (Real.sqrt (2 * U) * |P.im|) ^ 2 = (3 * t * v / (16 * S)) ^ 2 := by
    rw [mul_pow, Real.sq_sqrt hrootArg, sq_abs, hbeta, hU]
    field_simp [hS.ne', hLpos.ne']
    ring
  have hleft : 0 ≤ Real.sqrt (2 * U) * |P.im| := by positivity
  have hright : 0 ≤ 3 * t * v / (16 * S) := by
    have htv : 0 ≤ t * v := hA
    apply div_nonneg _ hdenomPos.le
    nlinarith only [htv]
  have hroot : Real.sqrt (2 * U) * |P.im| = 3 * t * v / (16 * S) := by
    nlinarith only [hrootSquare, hleft, hright]
  exact ⟨hS, hLpos, hnormP, hU, halpha, hbeta, hroot⟩

/-- The three numerators governing the positive ellipse weights are strictly
positive on the constrained Joukowski parameter region. -/
private lemma joukowskiWeightPolynomialsPositive (t v : ℝ) (ht : 0 ≤ t) (hv : 0 ≤ v)
    (hx : 0 < 6 + t - v)
    (hD₁ : 0 ≤ -t ^ 2 + 2 * t * v + 32 * t - v ^ 2 + 4 * v + 32)
    (hD₂ : 0 < -8 * t * v + 80 * t - v ^ 2 - 16 * v + 80)
    (hD₃ : 0 < -8 * t ^ 2 - 2 * t * v + 22 * t + v ^ 2 - 4 * v + 22) :
    let H := joukowskiMeanNumerator t v
    let L := joukowskiMomentNumerator t v
    let N := H - 2 * L - t * v
    0 < N ∧ 0 < H * L - (t * v) ^ 2 - N * (L - t * v) ∧
      0 < 3 * (H * L - (t * v) ^ 2) - N * (L + t * v) := by
  -- Each exact polynomial identity separates nonnegative constraints from a positive remainder.
  let D₁ := -t ^ 2 + 2 * t * v + 32 * t - v ^ 2 + 4 * v + 32
  let D₂ := -8 * t * v + 80 * t - v ^ 2 - 16 * v + 80
  let D₃ := -8 * t ^ 2 - 2 * t * v + 22 * t + v ^ 2 - 4 * v + 22
  let H := joukowskiMeanNumerator t v
  let L := joukowskiMomentNumerator t v
  let N := H - 2 * L - t * v
  have hid₁ : 18 * N = 6 * D₁ + 6 * D₃ +
      (6 * t ^ 2 + 6 * t * v + 60 * t + 6 * v ^ 2 + 48 * v + 60) := by
    dsimp only [N, H, L, D₁, D₃, joukowskiMeanNumerator, joukowskiMomentNumerator]
    ring
  have hN : 0 < N := by
    have hpositive : 0 < 6 * D₁ + 6 * D₃ +
        (6 * t ^ 2 + 6 * t * v + 60 * t + 6 * v ^ 2 + 48 * v + 60) := by positivity
    linarith only [hid₁, hpositive]
  have hid₂ : 81 * (H * L - (t * v) ^ 2 - N * (L - t * v)) =
      (21 / 16 * t * v ^ 2 + v ^ 3 / 2) * D₁ +
      (t ^ 3 / 16 + 55 / 8 * t * v) * D₃ +
      (25 / 16 * t ^ 3 + 5 / 16 * t * v ^ 2 + 115 / 8 * t * v +
        11 / 8 * v ^ 2 + 23 / 2 * v + 409 / 16) * D₂ +
      (t ^ 5 / 2 + 101 / 8 * t ^ 4 * v + 13 / 8 * t ^ 4 + 45 / 16 * t ^ 3 * v ^ 2 +
        t ^ 3 * v / 4 + 7181 / 8 * t ^ 3 + 3 / 8 * t ^ 2 * v ^ 3 +
        7 / 4 * t ^ 2 * v ^ 2 + 4395 / 4 * t ^ 2 * v + 3072 * t ^ 2 +
        5 / 8 * t * v ^ 4 + 49 / 4 * t * v ^ 3 + 657 / 2 * t * v ^ 2 +
        3069 / 4 * t * v + 2051 * t + v ^ 5 / 2 + 11 / 8 * v ^ 4 +
        3 / 2 * v ^ 3 + 57 / 16 * v ^ 2 + v + 3) := by
    dsimp only [N, H, L, D₁, D₂, D₃, joukowskiMeanNumerator, joukowskiMomentNumerator]
    ring
  have hN₂ : 0 < H * L - (t * v) ^ 2 - N * (L - t * v) := by
    have hpositive : 0 <
        (21 / 16 * t * v ^ 2 + v ^ 3 / 2) * D₁ +
        (t ^ 3 / 16 + 55 / 8 * t * v) * D₃ +
        (25 / 16 * t ^ 3 + 5 / 16 * t * v ^ 2 + 115 / 8 * t * v +
          11 / 8 * v ^ 2 + 23 / 2 * v + 409 / 16) * D₂ +
        (t ^ 5 / 2 + 101 / 8 * t ^ 4 * v + 13 / 8 * t ^ 4 + 45 / 16 * t ^ 3 * v ^ 2 +
          t ^ 3 * v / 4 + 7181 / 8 * t ^ 3 + 3 / 8 * t ^ 2 * v ^ 3 +
          7 / 4 * t ^ 2 * v ^ 2 + 4395 / 4 * t ^ 2 * v + 3072 * t ^ 2 +
          5 / 8 * t * v ^ 4 + 49 / 4 * t * v ^ 3 + 657 / 2 * t * v ^ 2 +
          3069 / 4 * t * v + 2051 * t + v ^ 5 / 2 + 11 / 8 * v ^ 4 +
          3 / 2 * v ^ 3 + 57 / 16 * v ^ 2 + v + 3) := by positivity
    linarith only [hid₂, hpositive]
  have hid₃ : 3 * (H * L - (t * v) ^ 2) - N * (L + t * v) =
      (23 / 8 * t * v + 41 / 8 * v + 89 / 8) * (6 + t - v) + v ^ 2 * D₁ / 6 +
      2 * v * D₃ / 3 + (7 / 12 * t * v + 7 / 2 * t + v ^ 2 / 8 + 2 * v / 3 + 2) * D₂ +
      (64 / 9 * t ^ 3 * v + 512 / 9 * t ^ 3 + 47 / 18 * t ^ 2 * v ^ 2 +
        113 / 72 * t ^ 2 * v + 40 / 9 * t ^ 2 + 13 / 36 * t * v ^ 3 +
        91 / 72 * t * v ^ 2 + 181 / 72 * t * v + 287 / 72 * t +
        7 / 24 * v ^ 4 + 4 / 9 * v ^ 3 + 113 / 72 * v ^ 2 + 91 / 72 * v + 29 / 36) := by
    dsimp only [N, H, L, D₁, D₂, D₃, joukowskiMeanNumerator, joukowskiMomentNumerator]
    ring
  have hN₃ : 0 < 3 * (H * L - (t * v) ^ 2) - N * (L + t * v) := by
    rw [hid₃]
    positivity
  exact ⟨hN, hN₂, hN₃⟩

/-- The normalized Joukowski mean exceeds the sharp radius and satisfies
the strict squared separation inequality needed for center control. -/
private lemma joukowskiMeanPolynomialsPositive (t v : ℝ) (ht : 0 ≤ t) (hv : 0 ≤ v)
    (hx : 0 < 6 + t - v)
    (hD₁ : 0 ≤ -t ^ 2 + 2 * t * v + 32 * t - v ^ 2 + 4 * v + 32)
    (hD₂ : 0 < -8 * t * v + 80 * t - v ^ 2 - 16 * v + 80)
    (hD₃ : 0 < -8 * t ^ 2 - 2 * t * v + 22 * t + v ^ 2 - 4 * v + 22) :
    let H := joukowskiMeanNumerator t v
    let L := joukowskiMomentNumerator t v
    let W := H + 6 * L - 12 * (1 + t)
    0 < H - 12 * (1 + t) ∧ 0 < W ∧ 0 < W ^ 2 - 48 * H * (1 + t) := by
  -- Exact decompositions leave only polynomials with positive coefficients.
  let D₁ := -t ^ 2 + 2 * t * v + 32 * t - v ^ 2 + 4 * v + 32
  let D₂ := -8 * t * v + 80 * t - v ^ 2 - 16 * v + 80
  let D₃ := -8 * t ^ 2 - 2 * t * v + 22 * t + v ^ 2 - 4 * v + 22
  let H := joukowskiMeanNumerator t v
  let L := joukowskiMomentNumerator t v
  let W := H + 6 * L - 12 * (1 + t)
  have hfirstIdentity : H - 12 * (1 + t) =
      v * (6 + t - v) / 2 + D₃ / 2 +
      (28 / 9 * t ^ 2 + 41 / 18 * t * v + 49 / 9 * t + v ^ 2 / 9 + 23 / 9 * v + 49 / 9) := by
    dsimp only [H, D₃, joukowskiMeanNumerator]
    ring
  have hfirst : 0 < H - 12 * (1 + t) := by
    rw [hfirstIdentity]
    positivity
  have hsecondIdentity : 36 * W = 41 * D₁ +
      (201 * t ^ 2 + 30 * t * v + 48 * t + 21 * v ^ 2 + 60 * v + 48) := by
    dsimp only [W, H, L, D₁, joukowskiMeanNumerator, joukowskiMomentNumerator]
    ring
  have hsecond : 0 < W := by
    have hpositive : 0 < 41 * D₁ +
        (201 * t ^ 2 + 30 * t * v + 48 * t + 21 * v ^ 2 + 60 * v + 48) := by positivity
    linarith only [hsecondIdentity, hpositive]
  have hthirdIdentity : W ^ 2 - 48 * H * (1 + t) =
      13 / 3 * v * (6 + t - v) + v ^ 2 * D₁ / 3 +
      (2 * t * v + 2 * t / 3 + v ^ 2 / 3 + 10 * v / 3 + 2 / 3) * D₂ +
      (1600 / 81 * t ^ 4 + 2240 / 81 * t ^ 3 * v + 30656 / 81 * t ^ 3 +
        569 / 27 * t ^ 2 * v ^ 2 + 1360 / 27 * t ^ 2 * v + 10448 / 27 * t ^ 2 +
        44 / 81 * t * v ^ 3 + 362 / 27 * t * v ^ 2 + 923 / 27 * t * v + 1376 / 81 * t +
        79 / 81 * v ^ 4 + 34 / 81 * v ^ 3 + 335 / 27 * v ^ 2 + 1414 / 81 * v + 688 / 81) := by
    dsimp only [W, H, L, D₁, D₂, joukowskiMeanNumerator, joukowskiMomentNumerator]
    ring
  have hthird : 0 < W ^ 2 - 48 * H * (1 + t) := by
    rw [hthirdIdentity]
    positivity
  exact ⟨hfirst, hsecond, hthird⟩

/-- The Joukowski remainder polynomial has an explicit nonnegative lower
bound, which detects the unique equality parameters. -/
private lemma joukowskiRemainderPolynomialBound (t v : ℝ) (ht : 0 ≤ t) (hv : 0 ≤ v)
    (hx : 0 ≤ 6 + t - v) :
    let H := joukowskiMeanNumerator t v
    let L := joukowskiMomentNumerator t v
    let N := H - 2 * L - t * v
    let Φ := L * N ^ 2 / 4 - 3 * (H * L - (t * v) ^ 2) * (16 * (1 + t) - 3 * L) / 4
    256 * (1 + t) * (81 * ((1 + t) ^ 2 - 1) ^ 2 + 108 * v) ≤ 729 * Φ := by
  -- A factorization exhibits the gap as `81 * (1+t) * v` times a positive remainder.
  let H := joukowskiMeanNumerator t v
  let L := joukowskiMomentNumerator t v
  let N := H - 2 * L - t * v
  let Φ := L * N ^ 2 / 4 - 3 * (H * L - (t * v) ^ 2) * (16 * (1 + t) - 3 * L) / 4
  let G := ((6 + t - v) *
      (40 * t ^ 3 + 24 * t ^ 2 * v + 80 * t * v + 288 * t + 8 * v ^ 2 + 192 * v + 512) +
      (24 * t ^ 4 + 464 * t ^ 3 + 4 * t ^ 2 * v + 2400 * t ^ 2 +
        2 * t * v ^ 3 + 2880 * t + v ^ 4 + 1024)) / 3
  have hid : 729 * Φ - 256 * (1 + t) * (81 * ((1 + t) ^ 2 - 1) ^ 2 + 108 * v) =
      81 * (1 + t) * v * (G - 1024 / 3) := by
    dsimp only [Φ, N, H, L, G, joukowskiMeanNumerator, joukowskiMomentNumerator]
    ring
  have hG : 0 ≤ G - 1024 / 3 := by
    dsimp only [G]
    have hpositive : 0 ≤ (6 + t - v) *
        (40 * t ^ 3 + 24 * t ^ 2 * v + 80 * t * v + 288 * t + 8 * v ^ 2 + 192 * v + 512) := by
      positivity
    have htail : 0 ≤ 24 * t ^ 4 + 464 * t ^ 3 + 4 * t ^ 2 * v + 2400 * t ^ 2 +
        2 * t * v ^ 3 + 2880 * t + v ^ 4 := by positivity
    linarith only [hpositive, htail]
  have hnonneg : 0 ≤ 81 * (1 + t) * v * (G - 1024 / 3) := by positivity
  have hbound : 0 ≤ 729 * Φ - 256 * (1 + t) * (81 * ((1 + t) ^ 2 - 1) ^ 2 + 108 * v) := by
    rw [hid]
    exact hnonneg
  exact sub_nonneg.mp hbound

/-- Rational normalized mean coordinates transport the three strict positive
polynomial numerators into the positivity conditions for the ellipse weights. -/
private lemma normalizedWeightConditions (P : ℂ) (U S H L A : ℝ)
    (hS : 0 < S) (hL : 0 < L) (hU : 0 < U)
    (hmean : ‖P‖ ^ 2 = H / (16 * S)) (hUeq : U = 9 * L / (32 * S))
    (halpha : P.re ^ 2 = (H * L - A ^ 2) / (16 * S * L))
    (hroot : Real.sqrt (2 * U) * |P.im| = 3 * A / (16 * S))
    (hN : 0 < H - 2 * L - A)
    (hN₂ : 0 < H * L - A ^ 2 - (H - 2 * L - A) * (L - A))
    (hN₃ : 0 < 3 * (H * L - A ^ 2) - (H - 2 * L - A) * (L + A)) :
    let J := 9 / 2 * ‖P‖ ^ 2 - 2 * U - 3 / 2 * Real.sqrt (2 * U) * |P.im|
    J = 9 * (H - 2 * L - A) / (32 * S) ∧ 0 < J ∧
      2 * J * (1 - 3 * |P.im| / Real.sqrt (2 * U)) < 9 * P.re ^ 2 ∧
      2 * J * (1 + 3 * |P.im| / Real.sqrt (2 * U)) < 27 * P.re ^ 2 := by
  -- Keep one spelling for the square-root parameter while matching rational formulas.
  let s := Real.sqrt (2 * U)
  let J := 9 / 2 * ‖P‖ ^ 2 - 2 * U - 3 / 2 * Real.sqrt (2 * U) * |P.im|
  have hsArg : 0 < 2 * U := by positivity
  have hs : 0 < s := Real.sqrt_pos.mpr hsArg
  have hsq : s ^ 2 = 2 * U := Real.sq_sqrt hsArg.le
  have hdenom : 16 * S ≠ 0 := by positivity
  have hrootMul : s * |P.im| * (16 * S) = 3 * A :=
    (eq_div_iff hdenom).mp hroot
  have hsqMul : 16 * S * s ^ 2 = 9 * L := by
    rw [hsq, hUeq]
    field_simp
    ring
  have hratio : 3 * |P.im| / s = A / L := by
    field_simp
    linear_combination (s * hrootMul - |P.im| * hsqMul) / 3
  have hJ : J = 9 * (H - 2 * L - A) / (32 * S) := by
    dsimp only [J]
    rw [mul_assoc (3 / 2 : ℝ), hroot, hmean, hUeq]
    field_simp
    ring
  have hJpos : 0 < J := by
    rw [hJ]
    positivity
  have hgap₂ : 9 * P.re ^ 2 - 2 * J * (1 - 3 * |P.im| / s) =
      9 * (H * L - A ^ 2 - (H - 2 * L - A) * (L - A)) / (16 * S * L) := by
    rw [halpha, hratio, hJ]
    field_simp
    ring
  have hgap₃ : 27 * P.re ^ 2 - 2 * J * (1 + 3 * |P.im| / s) =
      9 * (3 * (H * L - A ^ 2) - (H - 2 * L - A) * (L + A)) / (16 * S * L) := by
    rw [halpha, hratio, hJ]
    field_simp
    ring
  have hweight₂ : 0 < 9 * P.re ^ 2 - 2 * J * (1 - 3 * |P.im| / s) := by
    rw [hgap₂]
    positivity
  have hweight₃ : 0 < 27 * P.re ^ 2 - 2 * J * (1 + 3 * |P.im| / s) := by
    rw [hgap₃]
    positivity
  exact ⟨hJ, hJpos, sub_pos.mp hweight₂, sub_pos.mp hweight₃⟩

/-- The strict Joukowski mean polynomials yield the two geometric separation
inequalities on the normalized mean. -/
private lemma normalizedMeanSeparation (P : ℂ) (U S H L : ℝ)
    (hS : 0 < S) (hmean : ‖P‖ ^ 2 = H / (16 * S)) (hU : U = 9 * L / (32 * S))
    (hH : 0 < H - 12 * S) (hW : 0 < H + 6 * L - 12 * S)
    (hWsq : 0 < (H + 6 * L - 12 * S) ^ 2 - 48 * H * S) :
    3 / 4 < ‖P‖ ^ 2 ∧ 3 / 2 - 4 * U / 3 < (‖P‖ - Real.sqrt 3 / 2) ^ 2 := by
  -- Scale the strict quadratic certificate before comparing positive square roots.
  have hdenom : 16 * S ≠ 0 := by positivity
  have hHnorm : H = ‖P‖ ^ 2 * (16 * S) := ((eq_div_iff hdenom).mp hmean).symm
  have hmeanGap : 3 / 4 < ‖P‖ ^ 2 := by nlinarith only [hH, hHnorm, hS]
  have hthree : (0 : ℝ) ≤ 3 := by norm_num
  have hsqrt := Real.sq_sqrt hthree
  have hsqrtNonneg := Real.sqrt_nonneg (3 : ℝ)
  have hscaledSquare : (16 * S * Real.sqrt 3 * ‖P‖) ^ 2 = 48 * H * S := by
    rw [hHnorm, mul_pow, mul_pow, mul_pow, hsqrt]
    ring
  have hscaledNonneg : 0 ≤ 16 * S * Real.sqrt 3 * ‖P‖ := by positivity
  have hgreater : 16 * S * Real.sqrt 3 * ‖P‖ < H + 6 * L - 12 * S := by
    rw [← hscaledSquare] at hWsq
    nlinarith only [hWsq, hW, hscaledNonneg]
  have hUdenom : 32 * S ≠ 0 := by positivity
  have hUscaled : U * (32 * S) = 9 * L := (eq_div_iff hUdenom).mp hU
  have hid : 16 * S * ((‖P‖ - Real.sqrt 3 / 2) ^ 2 - (3 / 2 - 4 * U / 3)) =
      H + 6 * L - 12 * S - 16 * S * Real.sqrt 3 * ‖P‖ := by
    linear_combination 4 * S * hsqrt - hHnorm + (2 / 3 : ℝ) * hUscaled
  have hpositive : 0 < 16 * S * ((‖P‖ - Real.sqrt 3 / 2) ^ 2 - (3 / 2 - 4 * U / 3)) := by
    rw [hid]
    exact sub_pos.mpr hgreater
  have hscaleNonneg : 0 ≤ 16 * S := by positivity
  have hgap : 0 < (‖P‖ - Real.sqrt 3 / 2) ^ 2 - (3 / 2 - 4 * U / 3) :=
    pos_of_mul_pos_right hpositive hscaleNonneg
  exact ⟨hmeanGap, sub_pos.mp hgap⟩

/-- The normalized discriminant is a positive multiple of the exact
Joukowski remainder polynomial. -/
private lemma normalizedDiscriminantIdentity (P : ℂ) (U S H L A J : ℝ)
    (hS : S ≠ 0) (hL : L ≠ 0)
    (hU : U = 9 * L / (32 * S))
    (halpha : P.re ^ 2 = (H * L - A ^ 2) / (16 * S * L))
    (hJ : J = 9 * (H - 2 * L - A) / (32 * S)) :
    4 * J ^ 2 - 81 * P.re ^ 2 * (3 - 2 * U) =
      81 * (L * (H - 2 * L - A) ^ 2 / 4 -
        3 * (H * L - A ^ 2) * (16 * S - 3 * L) / 4) / (64 * S ^ 2 * L) := by
  -- Clearing positive denominators leaves the same polynomial as in the remainder certificate.
  rw [hU, halpha, hJ]
  field_simp
  ring

/-- The equality Joukowski parameters `‖k‖² = 1` and
`‖k‖² + 6k.re + 1 = 0` correspond to `lam = 1`. -/
private lemma joukowskiEqualityParameter (lam k : ℂ) (hk : k ≠ 0)
    (hlam : lam = (3 * k + 1) * (k + 3) / (8 * k))
    (hS : ‖k‖ ^ 2 = 1) (hv : ‖k‖ ^ 2 + 6 * k.re + 1 = 0) : lam = 1 := by
  -- The unit-norm quadratic for `k` becomes the Joukowski quadratic for `lam = 1`.
  have hx : k.re = -1 / 3 := by linarith only [hS, hv]
  have hnorm : conj k * k = 1 := by
    rw [← normSq_eq_conj_mul_self, ← Complex.sq_norm, hS]
    norm_num
  have hsum := add_conj k
  have hquad : k ^ 2 - 2 * (k.re : ℂ) * k + 1 = 0 := by
    push_cast at hsum
    linear_combination k * hsum - hnorm
  rw [hx] at hquad
  push_cast at hquad
  have height : (8 : ℂ) ≠ 0 := by norm_num
  have hmul := (eq_div_iff (mul_ne_zero height hk)).mp hlam
  have hzero : (lam - 1) * k = 0 := by
    linear_combination hmul / 8 + 3 * hquad / 8
  exact sub_eq_zero.mp ((mul_eq_zero.mp hzero).resolve_right hk)

/-- The centered, rotated mean satisfies all strict algebraic ellipse
conditions, and its discriminant vanishes exactly for `lam = 1`. -/
private lemma normalizedAlgebraicConditions (lam q : ℂ)
    (hlower : 1 ≤ ‖lam‖) (hupper : ‖lam‖ < 3 / 2)
    (huPositive : 0 < ‖(2 * lam - 1) * (lam - 2)‖)
    (huSmall : ‖(2 * lam - 1) * (lam - 2)‖ < 27 / 16) (hq : ‖q‖ = 1)
    (hphase : q ^ 2 * ((2 * lam - 1) * (lam - 2)) =
      -(‖(2 * lam - 1) * (lam - 2)‖ : ℂ)) :
    let P := q * (2 * (1 + lam) / 3)
    let U := ‖(2 * lam - 1) * (lam - 2)‖
    let J := 9 / 2 * ‖P‖ ^ 2 - 2 * U - 3 / 2 * Real.sqrt (2 * U) * |P.im|
    0 < J ∧
      2 * J * (1 - 3 * |P.im| / Real.sqrt (2 * U)) < 9 * P.re ^ 2 ∧
      2 * J * (1 + 3 * |P.im| / Real.sqrt (2 * U)) < 27 * P.re ^ 2 ∧
      3 / 4 < ‖P‖ ^ 2 ∧ 3 / 2 - 4 * U / 3 < (‖P‖ - Real.sqrt 3 / 2) ^ 2 ∧
      0 ≤ 4 * J ^ 2 - 81 * P.re ^ 2 * (3 - 2 * U) ∧
      (4 * J ^ 2 - 81 * P.re ^ 2 * (3 - 2 * U) = 0 ↔ lam = 1) := by
  -- The Joukowski region and exact polynomial certificates provide all sign information.
  obtain ⟨k, hkLarge, hk, hlam⟩ := existsJoukowskiParameter lam
  let S := ‖k‖ ^ 2
  let t := S - 1
  let v := S + 6 * k.re + 1
  let H := joukowskiMeanNumerator t v
  let L := joukowskiMomentNumerator t v
  let P := q * (2 * (1 + lam) / 3)
  let U := ‖(2 * lam - 1) * (lam - 2)‖
  let J := 9 / 2 * ‖P‖ ^ 2 - 2 * U - 3 / 2 * Real.sqrt (2 * U) * |P.im|
  have hregion : 0 ≤ t ∧ 0 ≤ v ∧ 0 < 6 + t - v ∧
      0 ≤ -t ^ 2 + 2 * t * v + 32 * t - v ^ 2 + 4 * v + 32 ∧
      0 < -8 * t * v + 80 * t - v ^ 2 - 16 * v + 80 ∧
      0 < -8 * t ^ 2 - 2 * t * v + 22 * t + v ^ 2 - 4 * v + 22 :=
    joukowskiParameterRegion lam k hkLarge hk hlam hlower hupper huSmall
  obtain ⟨ht, hv, hx, hD₁, hD₂, hD₃⟩ := hregion
  have htv : 0 ≤ t * v := mul_nonneg ht hv
  have hu : (2 * lam - 1) * (lam - 2) ≠ 0 := norm_pos_iff.mp huPositive
  have hcoordinates : 0 < S ∧ 0 < L ∧ ‖P‖ ^ 2 = H / (16 * S) ∧ U = 9 * L / (32 * S) ∧
      P.re ^ 2 = (H * L - (t * v) ^ 2) / (16 * S * L) ∧
      P.im ^ 2 = (t * v) ^ 2 / (16 * S * L) ∧
      Real.sqrt (2 * U) * |P.im| = 3 * t * v / (16 * S) :=
    normalizedJoukowskiCoordinates lam k q hk hlam hu hq hphase htv
  obtain ⟨hS, hL, hmean, hUeq, halpha, _, hroot⟩ := hcoordinates
  have hpolys : 0 < H - 2 * L - t * v ∧
      0 < H * L - (t * v) ^ 2 - (H - 2 * L - t * v) * (L - t * v) ∧
      0 < 3 * (H * L - (t * v) ^ 2) - (H - 2 * L - t * v) * (L + t * v) :=
    joukowskiWeightPolynomialsPositive t v ht hv hx hD₁ hD₂ hD₃
  obtain ⟨hN, hN₂, hN₃⟩ := hpolys
  have hroot' : Real.sqrt (2 * U) * |P.im| = 3 * (t * v) / (16 * S) := by
    simpa only [mul_assoc] using hroot
  have hweights : J = 9 * (H - 2 * L - t * v) / (32 * S) ∧ 0 < J ∧
      2 * J * (1 - 3 * |P.im| / Real.sqrt (2 * U)) < 9 * P.re ^ 2 ∧
      2 * J * (1 + 3 * |P.im| / Real.sqrt (2 * U)) < 27 * P.re ^ 2 :=
    normalizedWeightConditions P U S H L (t * v) hS hL huPositive hmean hUeq halpha
      hroot' hN hN₂ hN₃
  obtain ⟨hJ, hJpos, hweight₂, hweight₃⟩ := hweights
  have hmeanPolys : 0 < H - 12 * S ∧ 0 < H + 6 * L - 12 * S ∧
      0 < (H + 6 * L - 12 * S) ^ 2 - 48 * H * S := by
    simpa only [t, sub_add_cancel, add_sub_cancel] using
      joukowskiMeanPolynomialsPositive t v ht hv hx hD₁ hD₂ hD₃
  obtain ⟨hHgap, hW, hWsq⟩ := hmeanPolys
  obtain ⟨hmeanGap, hmeanSeparation⟩ :=
    normalizedMeanSeparation P U S H L hS hmean hUeq hHgap hW hWsq
  -- The exact remainder bound proves nonnegativity and records its equality parameters.
  let Φ := L * (H - 2 * L - t * v) ^ 2 / 4 -
    3 * (H * L - (t * v) ^ 2) * (16 * S - 3 * L) / 4
  have hΦbound : 256 * S * (81 * (S ^ 2 - 1) ^ 2 + 108 * v) ≤ 729 * Φ := by
    simpa only [t, add_sub_cancel] using joukowskiRemainderPolynomialBound t v ht hv hx.le
  have hΦ : 0 ≤ Φ := by
    have hnonneg : 0 ≤ 256 * S * (81 * (S ^ 2 - 1) ^ 2 + 108 * v) := by positivity
    linarith only [hΦbound, hnonneg]
  have hdiscriminant : 4 * J ^ 2 - 81 * P.re ^ 2 * (3 - 2 * U) = 81 * Φ / (64 * S ^ 2 * L) :=
    normalizedDiscriminantIdentity P U S H L (t * v) J hS.ne' hL.ne' hUeq halpha hJ
  have hnonneg : 0 ≤ 4 * J ^ 2 - 81 * P.re ^ 2 * (3 - 2 * U) := by
    rw [hdiscriminant]
    positivity
  have hequality : 4 * J ^ 2 - 81 * P.re ^ 2 * (3 - 2 * U) = 0 ↔ lam = 1 := by
    constructor
    · intro hzero
      have hΦzero : Φ = 0 := by
        rw [hdiscriminant] at hzero
        have hdenom : 64 * S ^ 2 * L ≠ 0 := by positivity
        have hcoefficient : (81 : ℝ) ≠ 0 := by norm_num
        exact (mul_eq_zero.mp
          ((div_eq_zero_iff.mp hzero).resolve_right hdenom)).resolve_left hcoefficient
      rw [hΦzero, mul_zero] at hΦbound
      have hscale : 0 < 256 * S := by positivity
      have hbaseNonpos : 81 * (S ^ 2 - 1) ^ 2 + 108 * v ≤ 0 :=
        nonpos_of_mul_nonpos_right hΦbound hscale
      have hSsquareZero : (S ^ 2 - 1) ^ 2 = 0 := by
        nlinarith only [hbaseNonpos, hv, sq_nonneg (S ^ 2 - 1)]
      have hSsquare : S ^ 2 = 1 := sub_eq_zero.mp (sq_eq_zero_iff.mp hSsquareZero)
      have hSone : S = 1 := by nlinarith only [hSsquare, hS]
      have hvZero : v = 0 := by nlinarith only [hbaseNonpos, hv, sq_nonneg (S ^ 2 - 1)]
      exact joukowskiEqualityParameter lam k hk hlam hSone hvZero
    · intro hlambdaOne
      have hqCases : q = 1 ∨ q = -1 := by
        rw [hlambdaOne] at hphase
        norm_num at hphase
        exact hphase
      rcases hqCases with hqOne | hqNegOne
      · dsimp only [J, P, U]
        rw [hlambdaOne, hqOne]
        norm_num
      · dsimp only [J, P, U]
        rw [hlambdaOne, hqNegOne]
        norm_num
  exact ⟨hJpos, hweight₂, hweight₃, hmeanGap, hmeanSeparation, hnonneg, hequality⟩

/-- The nonreal cube root of unity in the upper half-plane. -/
private noncomputable def cubicRootUnity : ℂ := (-1 + (Real.sqrt 3 : ℂ) * I) / 2

/-- The upper cube root of unity satisfies its quadratic equation. -/
private lemma cubicRootUnitySquare : cubicRootUnity ^ 2 = -cubicRootUnity - 1 := by
  -- The coordinate calculation reduces to the square of `Real.sqrt 3`.
  have hthree : (0 : ℝ) ≤ 3 := by norm_num
  have hsqrt := Real.sq_sqrt hthree
  apply Complex.ext
  · simp [cubicRootUnity, pow_two, mul_re, mul_im]
    nlinarith only [hsqrt]
  · simp [cubicRootUnity, pow_two, mul_re, mul_im]
    ring

/-- The upper cube root of unity has cube one. -/
private lemma cubicRootUnityCube : cubicRootUnity ^ 3 = 1 := by
  -- Multiply the quadratic relation by the missing linear factor.
  linear_combination (cubicRootUnity - 1) * cubicRootUnitySquare

/-- The fourth power of the upper cube root of unity equals itself. -/
private lemma cubicRootUnityPowerFour : cubicRootUnity ^ 4 = cubicRootUnity := by
  -- Reduce the exponent by one full turn.
  rw [pow_succ, cubicRootUnityCube, one_mul]

/-- Conjugation exchanges the two nonreal cube roots of unity. -/
private lemma cubicRootUnityConjugate : conj cubicRootUnity = cubicRootUnity ^ 2 := by
  -- The quadratic relation identifies the lower root with the conjugate.
  rw [cubicRootUnitySquare]
  apply Complex.ext
  all_goals
    simp [cubicRootUnity, conj_ofNat]
    ring

/-- A centered complex triple is reconstructed from its two nonconstant
three-point Fourier coefficients. -/
private lemma centeredTripleFourier (z₁ z₂ z₃ : ℂ) (hsum : z₁ + z₂ + z₃ = 0) :
    let P := (z₁ + cubicRootUnity ^ 2 * z₂ + cubicRootUnity * z₃) / 3
    let Q := (z₁ + cubicRootUnity * z₂ + cubicRootUnity ^ 2 * z₃) / 3
    z₁ = P + Q ∧ z₂ = P * cubicRootUnity + Q * cubicRootUnity ^ 2 ∧
    z₃ = P * cubicRootUnity ^ 2 + Q * cubicRootUnity ∧
    6 * P * Q = z₁ ^ 2 + z₂ ^ 2 + z₃ ^ 2 := by
  -- Fourier inversion and the second-moment identity need only the quadratic relation.
  dsimp only
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [cubicRootUnitySquare]
    linear_combination hsum / 3
  · ring_nf
    simp only [cubicRootUnityPowerFour, cubicRootUnityCube, cubicRootUnitySquare]
    linear_combination hsum / 3
  · ring_nf
    simp only [cubicRootUnityPowerFour, cubicRootUnityCube, cubicRootUnitySquare]
    linear_combination hsum / 3
  · ring_nf
    simp only [cubicRootUnityPowerFour, cubicRootUnityCube, cubicRootUnitySquare]
    linear_combination -(z₁ + z₂ + z₃) * hsum / 3

/-- Squared distances of a Fourier triple consist of a common mean plus a
single Fourier mode. -/
private lemma fourierSquaredDistance (P Q d v : ℂ) (hv : v ^ 3 = 1)
    (hconj : conj v = v ^ 2) :
    ‖P * v + Q * v ^ 2 - d‖ ^ 2 = ‖P‖ ^ 2 + ‖Q‖ ^ 2 + ‖d‖ ^ 2 +
      ((2 * conj P * Q - 2 * (P * conj d + conj Q * d)) * v).re := by
  -- Work in the complex ring after replacing real parts and norm squares by conjugates.
  have hv₄ : v ^ 4 = v := by linear_combination v * hv
  have hv₅ : v ^ 5 = v ^ 2 := by linear_combination v ^ 2 * hv
  have hv₆ : v ^ 6 = 1 := by linear_combination (v ^ 3 + 1) * hv
  simp only [Complex.sq_norm]
  apply ofReal_injective
  push_cast
  simp only [normSq_eq_conj_mul_self, re_eq_add_conj, map_sub, map_add, map_mul,
    map_pow, conj_ofNat, conj_conj, hconj]
  ring_nf
  simp only [hv₆, hv₅, hv₄, hv]
  ring

/-- Among the three Fourier projections, one is at least half the modulus. -/
private lemma fourierProjectionBound (B : ℂ) :
    ‖B‖ / 2 ≤ max B.re (max (B * cubicRootUnity).re (B * cubicRootUnity ^ 2).re) := by
  -- The coordinate maximum is exactly the three-direction estimate.
  have h := threeDirectionsMax B.re B.im
  rw [cubicRootUnitySquare]
  simp only [norm_def, normSq_apply]
  simp only [cubicRootUnity, mul_re, mul_im, div_ofNat_re, div_ofNat_im,
    sub_re, sub_im, add_re, add_im, neg_re, neg_im, ofReal_re, ofReal_im,
    I_re, I_im, one_re, one_im]
  ring_nf at h ⊢
  simpa only [max_comm] using h

/-- The three nonconstant Fourier projections sum to zero. -/
private lemma fourierProjectionSum (B : ℂ) :
    B.re + (B * cubicRootUnity).re + (B * cubicRootUnity ^ 2).re = 0 := by
  -- Factor their complex sum by the quadratic equation of the cube root.
  have hzero : B + B * cubicRootUnity + B * cubicRootUnity ^ 2 = 0 := by
    linear_combination B * cubicRootUnitySquare
  simpa only [add_re, zero_re] using congrArg re hzero

/-- The three Fourier distances have the same constant term and the three
projections of one amplitude. -/
private lemma fourierSquaredDistances (P Q d : ℂ) :
    let C := ‖P‖ ^ 2 + ‖Q‖ ^ 2 + ‖d‖ ^ 2
    let B := 2 * conj P * Q - 2 * (P * conj d + conj Q * d)
    ‖P + Q - d‖ ^ 2 = C + B.re ∧
    ‖P * cubicRootUnity + Q * cubicRootUnity ^ 2 - d‖ ^ 2 = C + (B * cubicRootUnity).re ∧
    ‖P * cubicRootUnity ^ 2 + Q * cubicRootUnity - d‖ ^ 2 = C + (B * cubicRootUnity ^ 2).re := by
  -- Specialize the single-mode identity to the three roots of unity.
  have hone : (1 : ℂ) ^ 3 = 1 := by norm_num
  have hconjOne : conj (1 : ℂ) = (1 : ℂ) ^ 2 := by norm_num
  have hsquareCube : (cubicRootUnity ^ 2) ^ 3 = 1 := by
    linear_combination (cubicRootUnity ^ 3 + 1) * cubicRootUnityCube
  have hconjSquare : conj (cubicRootUnity ^ 2) = (cubicRootUnity ^ 2) ^ 2 := by
    rw [map_pow, cubicRootUnityConjugate]
  have hzero := fourierSquaredDistance P Q d 1 hone hconjOne
  have hfirst := fourierSquaredDistance P Q d cubicRootUnity
    cubicRootUnityCube cubicRootUnityConjugate
  have hsecond := fourierSquaredDistance P Q d (cubicRootUnity ^ 2) hsquareCube hconjSquare
  simp only [mul_one, one_pow] at hzero
  norm_num only [← pow_mul, cubicRootUnityPowerFour] at hsecond
  exact ⟨hzero, hfirst, hsecond⟩

/-- The mean squared distance of a Fourier triple is the sum of its squared
Fourier coefficients and the squared norm of the center. -/
private lemma fourierDistanceMean (P Q d : ℂ) :
    ‖P + Q - d‖ ^ 2 +
      ‖P * cubicRootUnity + Q * cubicRootUnity ^ 2 - d‖ ^ 2 +
      ‖P * cubicRootUnity ^ 2 + Q * cubicRootUnity - d‖ ^ 2 =
        3 * (‖P‖ ^ 2 + ‖Q‖ ^ 2 + ‖d‖ ^ 2) := by
  -- The nonconstant Fourier mode disappears after summing over the three points.
  obtain ⟨hzero, hfirst, hsecond⟩ := fourierSquaredDistances P Q d
  have hsum := fourierProjectionSum (2 * conj P * Q - 2 * (P * conj d + conj Q * d))
  linarith only [hzero, hfirst, hsecond, hsum]

/-- A disk containing a Fourier triple bounds its common squared-distance mean
plus half the amplitude. -/
private lemma fourierDiskAmplitudeBound (P Q d : ℂ) (S : ℝ)
    (hzero : ‖P + Q - d‖ ^ 2 ≤ S)
    (hfirst : ‖P * cubicRootUnity + Q * cubicRootUnity ^ 2 - d‖ ^ 2 ≤ S)
    (hsecond : ‖P * cubicRootUnity ^ 2 + Q * cubicRootUnity - d‖ ^ 2 ≤ S) :
    ‖P‖ ^ 2 + ‖Q‖ ^ 2 + ‖d‖ ^ 2 +
      ‖2 * conj P * Q - 2 * (P * conj d + conj Q * d)‖ / 2 ≤ S := by
  -- One of the three Fourier projections detects half of the amplitude.
  obtain ⟨hz, hf, hs⟩ := fourierSquaredDistances P Q d
  have hmax : max (2 * conj P * Q - 2 * (P * conj d + conj Q * d)).re
      (max ((2 * conj P * Q - 2 * (P * conj d + conj Q * d)) * cubicRootUnity).re
        ((2 * conj P * Q - 2 * (P * conj d + conj Q * d)) * cubicRootUnity ^ 2).re) ≤
      S - (‖P‖ ^ 2 + ‖Q‖ ^ 2 + ‖d‖ ^ 2) := by
    refine max_le ?_ (max_le ?_ ?_)
    · linarith only [hz, hzero]
    · linarith only [hf, hfirst]
    · linarith only [hs, hsecond]
  have hbound :=
    (fourierProjectionBound (2 * conj P * Q - 2 * (P * conj d + conj Q * d))).trans hmax
  linarith only [hbound]

/-- A negative real product of Fourier coefficients identifies the center term
in the ellipse disk estimates. -/
private lemma fourierCenterNorm (P Q d : ℂ) (U : ℝ)
    (hproduct : P * Q = -((2 * U / 9 : ℝ) : ℂ)) :
    ‖P * conj d + conj Q * d‖ ^ 2 =
      (‖P‖ ^ 2 + ‖Q‖ ^ 2 - 4 * U / 9) * ‖d‖ ^ 2 + 8 * U * d.im ^ 2 / 9 := by
  -- The product controls both cross terms in the coordinate expansion.
  have hre := congrArg re hproduct
  have him := congrArg im hproduct
  simp only [mul_re, neg_re, ofReal_re] at hre
  simp only [mul_im, neg_im, ofReal_im, neg_zero] at him
  simp only [Complex.sq_norm, normSq_apply, add_re, add_im, mul_re, mul_im,
    conj_re, conj_im]
  linear_combination 2 * (d.re ^ 2 - d.im ^ 2) * hre + 4 * d.re * d.im * him

/-- A centered triple with negative real second moment satisfies the two
ellipse bounds for every containing disk, including a degenerate ellipse. -/
private lemma centeredTripleDiskBounds (z₁ z₂ z₃ d : ℂ) (U S : ℝ)
    (hU : 0 < U) (hsum : z₁ + z₂ + z₃ = 0)
    (hsecond : z₁ ^ 2 + z₂ ^ 2 + z₃ ^ 2 = -((4 * U / 3 : ℝ) : ℂ))
    (h₁ : ‖z₁ - d‖ ^ 2 ≤ S) (h₂ : ‖z₂ - d‖ ^ 2 ≤ S) (h₃ : ‖z₃ - d‖ ^ 2 ≤ S) :
    ∃ a : ℝ, 0 ≤ a ∧ ‖z₁‖ ^ 2 + ‖z₂‖ ^ 2 + ‖z₃‖ ^ 2 = 3 * a + 4 * U / 3 ∧
      a + 2 * U / 9 + ‖d‖ ^ 2 + Real.sqrt (‖d‖ ^ 2 * a + 8 * U * d.im ^ 2 / 9) ≤ S ∧
      a + 2 * U / 3 + ‖d‖ ^ 2 - Real.sqrt (‖d‖ ^ 2 * a + 8 * U * d.im ^ 2 / 9) ≤ S := by
  -- Fourier inversion exposes a single complex amplitude for the three distances.
  let P := (z₁ + cubicRootUnity ^ 2 * z₂ + cubicRootUnity * z₃) / 3
  let Q := (z₁ + cubicRootUnity * z₂ + cubicRootUnity ^ 2 * z₃) / 3
  have hfourier : z₁ = P + Q ∧ z₂ = P * cubicRootUnity + Q * cubicRootUnity ^ 2 ∧
      z₃ = P * cubicRootUnity ^ 2 + Q * cubicRootUnity ∧
      6 * P * Q = z₁ ^ 2 + z₂ ^ 2 + z₃ ^ 2 :=
    centeredTripleFourier z₁ z₂ z₃ hsum
  obtain ⟨hz₁, hz₂, hz₃, hpq⟩ := hfourier
  have hproduct : P * Q = -((2 * U / 9 : ℝ) : ℂ) := by
    push_cast at hsecond ⊢
    linear_combination (hpq.trans hsecond) / 6
  have hnormProduct : ‖P‖ * ‖Q‖ = 2 * U / 9 := by
    have hnonneg : 0 ≤ 2 * U / 9 := by positivity
    simpa only [norm_mul, norm_neg, norm_real, Real.norm_eq_abs, abs_of_nonneg hnonneg]
      using congrArg norm hproduct
  let a := ‖P‖ ^ 2 + ‖Q‖ ^ 2 - 4 * U / 9
  have ha : 0 ≤ a := by
    dsimp only [a]
    nlinarith only [sq_nonneg (‖P‖ - ‖Q‖), hnormProduct]
  have hmean := fourierDistanceMean P Q 0
  norm_num only [sub_zero, norm_zero, add_zero] at hmean
  have hmoment : ‖z₁‖ ^ 2 + ‖z₂‖ ^ 2 + ‖z₃‖ ^ 2 = 3 * a + 4 * U / 3 := by
    rw [hz₁, hz₂, hz₃]
    dsimp only [a]
    linarith only [hmean]
  rw [hz₁] at h₁
  rw [hz₂] at h₂
  rw [hz₃] at h₃
  have hbound := fourierDiskAmplitudeBound P Q d S h₁ h₂ h₃
  -- The reverse triangle inequality supplies both signs of the ellipse bound.
  let T := P * conj d + conj Q * d
  have hcenter : Real.sqrt (‖d‖ ^ 2 * a + 8 * U * d.im ^ 2 / 9) = ‖T‖ := by
    have hnorm := fourierCenterNorm P Q d U hproduct
    have hid : ‖d‖ ^ 2 * a + 8 * U * d.im ^ 2 / 9 = ‖T‖ ^ 2 := by
      dsimp only [a, T]
      nlinarith only [hnorm]
    rw [hid, Real.sqrt_sq (norm_nonneg T)]
  have hcross : ‖2 * conj P * Q‖ = 4 * U / 9 := by
    rw [norm_mul, norm_mul, norm_ofNat, norm_conj]
    nlinarith only [hnormProduct]
  have hforward := norm_sub_norm_le (2 * conj P * Q) (2 * T)
  have hbackward := norm_sub_norm_le (2 * T) (2 * conj P * Q)
  rw [norm_sub_rev] at hbackward
  rw [hcross, norm_mul, norm_ofNat] at hforward hbackward
  refine ⟨a, ha, hmoment, ?_, ?_⟩
  · rw [hcenter]
    dsimp only [a]
    linarith only [hbound, hbackward]
  · rw [hcenter]
    dsimp only [a]
    linarith only [hbound, hforward]

/-- When the center norm is at most twice the vertical contribution, the two
ellipse bounds remain valid after removing the squared minor semiaxis. -/
private lemma ellipseBoundsWithoutSemiaxis (a C k K U S : ℝ)
    (ha : 0 ≤ a) (hC : 0 ≤ C) (hk : 0 ≤ k) (hK : 0 ≤ K)
    (hKsquare : K ^ 2 = C * a + k ^ 2) (hcenter : C ≤ 2 * k)
    (hfirst : a + 2 * U / 9 + C + K ≤ S)
    (hsecond : a + 2 * U / 3 + C - K ≤ S) :
    C + k + 2 * U / 9 ≤ S ∧ C - k + 2 * U / 3 ≤ S := by
  -- The first bound uses `K ≥ k`; the second uses `K ≤ a + k`.
  have hCa : 0 ≤ C * a := mul_nonneg hC ha
  have hlower : k ≤ K := by nlinarith only [hKsquare, hCa, hk, hK]
  have hupper : K ≤ a + k := by
    have hmul := mul_le_mul_of_nonneg_right hcenter ha
    nlinarith only [hKsquare, hmul, ha, hk, hK, sq_nonneg a]
  constructor
  · linarith only [hfirst, hlower, ha]
  · linarith only [hsecond, hupper]

/-- If the squared center norm exceeds twice the vertical contribution, the
third ellipse bound forces a strict lower bound independent of the semiaxis. -/
private lemma ellipseBoundOfLargeCenter (a C k K U S : ℝ)
    (ha : 0 ≤ a) (hk : 0 ≤ k)
    (hKsquare : K ^ 2 = C * a + k ^ 2) (hcenter : 2 * k < C)
    (hsecond : a + 2 * U / 3 + C - K ≤ S) :
    2 * U / 3 + C / 2 < S := by
  -- Compare `K` with `a + C/2` by taking the difference of their squares.
  have hC : 0 < C := by linarith only [hk, hcenter]
  have hgap : k ^ 2 < C ^ 2 / 4 := by nlinarith only [hk, hcenter, hC]
  have hupper : K < a + C / 2 := by
    nlinarith only [hKsquare, hgap, sq_nonneg a, ha, hC]
  linarith only [hsecond, hupper]

/-- A containing disk with squared radius at most `3 / 4` and the two strict
mean bounds forces the center condition used to eliminate the semiaxis. -/
private lemma ellipseCenterBound (P d : ℂ) (a U R : ℝ)
    (ha : 0 ≤ a) (hU : 0 < U) (hsmall : R ^ 2 ≤ 3 / 4)
    (horigin : ‖P - d‖ ≤ R) (hmean : 3 / 4 < ‖P‖ ^ 2)
    (hgap : 3 / 2 - 4 * U / 3 < (‖P‖ - Real.sqrt 3 / 2) ^ 2)
    (hsecond : a + 2 * U / 3 + ‖d‖ ^ 2 -
      Real.sqrt (‖d‖ ^ 2 * a + 8 * U * d.im ^ 2 / 9) ≤ R ^ 2) :
    ‖d‖ ^ 2 ≤ 4 * Real.sqrt (2 * U) * |d.im| / 3 := by
  -- The contrary case contradicts the gap between the normalized mean and disk center.
  let s := Real.sqrt (2 * U)
  let k := 2 * s * |d.im| / 3
  let K := Real.sqrt (‖d‖ ^ 2 * a + 8 * U * d.im ^ 2 / 9)
  have hsArg : 0 ≤ 2 * U := by positivity
  have hs : s ^ 2 = 2 * U := Real.sq_sqrt hsArg
  have hKarg : 0 ≤ ‖d‖ ^ 2 * a + 8 * U * d.im ^ 2 / 9 := by positivity
  have hKsquare : K ^ 2 = ‖d‖ ^ 2 * a + k ^ 2 := by
    dsimp only [K, k]
    rw [Real.sq_sqrt hKarg]
    rw [div_pow, mul_pow, mul_pow, hs, sq_abs]
    ring
  by_contra hcenter
  have hlarge : 2 * k < ‖d‖ ^ 2 := by
    dsimp only [k, s]
    linarith only [not_le.mp hcenter]
  have hk : 0 ≤ k := by
    dsimp only [k, s]
    positivity
  have hstrong := ellipseBoundOfLargeCenter a (‖d‖ ^ 2) k K U (R ^ 2) ha hk
    hKsquare hlarge hsecond
  have hthree : (0 : ℝ) ≤ 3 := by norm_num
  have hsqrt := Real.sq_sqrt hthree
  have hsqrtNonneg := Real.sqrt_nonneg (3 : ℝ)
  have hRle : R ≤ Real.sqrt 3 / 2 := by
    nlinarith only [hsmall, hsqrt, hsqrtNonneg]
  have hPlarge : Real.sqrt 3 / 2 < ‖P‖ := by
    nlinarith only [hmean, norm_nonneg P, hsqrt, hsqrtNonneg]
  have htriangle := (norm_sub_norm_le P d).trans horigin
  have hdist : ‖P‖ - Real.sqrt 3 / 2 ≤ ‖d‖ := by linarith only [htriangle, hRle]
  have hlower : (‖P‖ - Real.sqrt 3 / 2) ^ 2 ≤ ‖d‖ ^ 2 := by
    nlinarith only [hdist, hPlarge, norm_nonneg d]
  linarith only [hstrong, hsmall, hgap, hlower]

/-- Positive weights for the three squared ellipse bounds sum to one and
complete their weighted sum into two squares. -/
private lemma ellipseWeightIdentities (A B X Y U s J : ℝ) (hA : A ≠ 0) (hs : s ≠ 0)
    (hsquare : s ^ 2 = 2 * U)
    (hJ : J = 9 / 2 * (A ^ 2 + B ^ 2) - 2 * U - 3 / 2 * s * B) :
    let μ₁ := J / (9 * A ^ 2)
    let μ₂ := (9 * A ^ 2 - 2 * J * (1 - 3 * B / s)) / (36 * A ^ 2)
    let μ₃ := (27 * A ^ 2 - 2 * J * (1 + 3 * B / s)) / (36 * A ^ 2)
    μ₁ + μ₂ + μ₃ = 1 ∧
      μ₁ * ((X - A) ^ 2 + (Y - B) ^ 2) +
        μ₂ * (X ^ 2 + Y ^ 2 + 2 * s * Y / 3 + 2 * U / 9) +
        μ₃ * (X ^ 2 + Y ^ 2 - 2 * s * Y / 3 + 2 * U / 3) =
      (X - μ₁ * A) ^ 2 + (Y - s / 6) ^ 2 + U / 2 + J ^ 2 / (81 * A ^ 2) := by
  -- Express `U` and `J` through the square-root parameter before clearing denominators.
  have hU : U = s ^ 2 / 2 := by linarith only [hsquare]
  dsimp only
  constructor
  · field_simp [hA, hs]
    ring
  · rw [hJ, hU]
    field_simp [hA, hs]
    ring

/-- The positive weighted average of the three ellipse bounds controls the
two completed squares and the optimal center-independent lower bound. -/
private lemma weightedEllipseQuadraticBound (A B X Y U s J S : ℝ)
    (hA : A ≠ 0) (hs : 0 < s) (hsquare : s ^ 2 = 2 * U)
    (hJ : J = 9 / 2 * (A ^ 2 + B ^ 2) - 2 * U - 3 / 2 * s * B)
    (hJpos : 0 < J) (hweight₂ : 2 * J * (1 - 3 * B / s) < 9 * A ^ 2)
    (hweight₃ : 2 * J * (1 + 3 * B / s) < 27 * A ^ 2)
    (hzero : (X - A) ^ 2 + (Y - B) ^ 2 ≤ S)
    (hfirst : X ^ 2 + Y ^ 2 + 2 * s * Y / 3 + 2 * U / 9 ≤ S)
    (hsecond : X ^ 2 + Y ^ 2 - 2 * s * Y / 3 + 2 * U / 3 ≤ S) :
    (X - J / (9 * A ^ 2) * A) ^ 2 + (Y - s / 6) ^ 2 +
      U / 2 + J ^ 2 / (81 * A ^ 2) ≤ S := by
  -- Positivity licenses weighting each genuine disk bound.
  let μ₁ := J / (9 * A ^ 2)
  let μ₂ := (9 * A ^ 2 - 2 * J * (1 - 3 * B / s)) / (36 * A ^ 2)
  let μ₃ := (27 * A ^ 2 - 2 * J * (1 + 3 * B / s)) / (36 * A ^ 2)
  have hdenom : 0 < A ^ 2 := sq_pos_of_ne_zero hA
  have hμ₁ : 0 ≤ μ₁ := by
    dsimp only [μ₁]
    positivity
  have hdenomPos : 0 < 36 * A ^ 2 := by positivity
  have hμ₂ : 0 ≤ μ₂ := by
    dsimp only [μ₂]
    exact le_of_lt (div_pos (sub_pos.mpr hweight₂) hdenomPos)
  have hμ₃ : 0 ≤ μ₃ := by
    dsimp only [μ₃]
    exact le_of_lt (div_pos (sub_pos.mpr hweight₃) hdenomPos)
  have hid := ellipseWeightIdentities A B X Y U s J hA hs.ne' hsquare hJ
  obtain ⟨hsum, hcomplete⟩ := hid
  have hz := mul_le_mul_of_nonneg_left hzero hμ₁
  have hf := mul_le_mul_of_nonneg_left hfirst hμ₂
  have ht := mul_le_mul_of_nonneg_left hsecond hμ₃
  have hsumS : μ₁ * S + μ₂ * S + μ₃ * S = S := by
    linear_combination S * hsum
  -- Square completion retains the equality information for the sharp cases.
  linarith only [hz, hf, ht, hcomplete, hsumS]

/-- Replacing the coordinates of two complex points by their absolute values
does not increase their squared distance. -/
private lemma absoluteCoordinateDistanceBound (P d : ℂ) :
    (|d.re| - |P.re|) ^ 2 + (|d.im| - |P.im|) ^ 2 ≤ ‖P - d‖ ^ 2 := by
  -- Apply the reverse triangle inequality in each real coordinate.
  have hre := abs_abs_sub_abs_le_abs_sub d.re P.re
  have him := abs_abs_sub_abs_le_abs_sub d.im P.im
  have hreSquare := (sq_le_sq₀ (abs_nonneg _) (abs_nonneg _)).mpr hre
  have himSquare := (sq_le_sq₀ (abs_nonneg _) (abs_nonneg _)).mpr him
  simp only [sq_abs] at hreSquare himSquare
  simp only [Complex.sq_norm, normSq_apply, sub_re, sub_im]
  nlinarith only [hreSquare, himSquare]

/-- The ellipse bounds and strict mean conditions give a quantitative
weighted-square lower bound independent of the minor semiaxis. -/
private lemma weightedEllipseRadiusBound (P d : ℂ) (a U R J : ℝ)
    (ha : 0 ≤ a) (hU : 0 < U) (hR : 0 ≤ R) (hsmall : R ^ 2 ≤ 3 / 4)
    (horigin : ‖P - d‖ ≤ R)
    (hJ : J = 9 / 2 * ‖P‖ ^ 2 - 2 * U - 3 / 2 * Real.sqrt (2 * U) * |P.im|)
    (hJpos : 0 < J)
    (hweight₂ : 2 * J * (1 - 3 * |P.im| / Real.sqrt (2 * U)) < 9 * P.re ^ 2)
    (hweight₃ : 2 * J * (1 + 3 * |P.im| / Real.sqrt (2 * U)) < 27 * P.re ^ 2)
    (hmean : 3 / 4 < ‖P‖ ^ 2)
    (hgap : 3 / 2 - 4 * U / 3 < (‖P‖ - Real.sqrt 3 / 2) ^ 2)
    (hfirst : a + 2 * U / 9 + ‖d‖ ^ 2 +
      Real.sqrt (‖d‖ ^ 2 * a + 8 * U * d.im ^ 2 / 9) ≤ R ^ 2)
    (hsecond : a + 2 * U / 3 + ‖d‖ ^ 2 -
      Real.sqrt (‖d‖ ^ 2 * a + 8 * U * d.im ^ 2 / 9) ≤ R ^ 2) :
    (|d.re| - J / (9 * P.re ^ 2) * |P.re|) ^ 2 +
      (|d.im| - Real.sqrt (2 * U) / 6) ^ 2 + U / 2 + J ^ 2 / (81 * P.re ^ 2) ≤ R ^ 2 := by
  -- First eliminate the semiaxis by forcing the small-center alternative.
  have hcenter := ellipseCenterBound P d a U R ha hU hsmall horigin hmean hgap hsecond
  let s := Real.sqrt (2 * U)
  let k := 2 * s * |d.im| / 3
  let K := Real.sqrt (‖d‖ ^ 2 * a + 8 * U * d.im ^ 2 / 9)
  have hsArg : 0 < 2 * U := by positivity
  have hsPos : 0 < s := Real.sqrt_pos.mpr hsArg
  have hsquare : s ^ 2 = 2 * U := Real.sq_sqrt hsArg.le
  have hKarg : 0 ≤ ‖d‖ ^ 2 * a + 8 * U * d.im ^ 2 / 9 := by positivity
  have hKsquare : K ^ 2 = ‖d‖ ^ 2 * a + k ^ 2 := by
    dsimp only [K, k]
    rw [Real.sq_sqrt hKarg, div_pow, mul_pow, mul_pow, hsquare, sq_abs]
    ring
  have hcenter' : ‖d‖ ^ 2 ≤ 2 * k := by
    dsimp only [k]
    linarith only [hcenter]
  have hk : 0 ≤ k := by
    dsimp only [k]
    positivity
  obtain ⟨hfirst', hsecond'⟩ := ellipseBoundsWithoutSemiaxis a (‖d‖ ^ 2) k K U (R ^ 2)
    ha (sq_nonneg _) hk (Real.sqrt_nonneg _) hKsquare hcenter' hfirst hsecond
  -- The remaining bounds match the positive quadratic certificate coordinatewise.
  have hA : |P.re| ≠ 0 := by
    intro hzero
    have hnonneg : 0 ≤ 2 * J * (1 + 3 * |P.im| / Real.sqrt (2 * U)) := by positivity
    have hre : P.re = 0 := abs_eq_zero.mp hzero
    nlinarith only [hweight₃, hre, hnonneg]
  have hJ' : J = 9 / 2 * (|P.re| ^ 2 + |P.im| ^ 2) - 2 * U - 3 / 2 * s * |P.im| := by
    simpa only [Complex.sq_norm, normSq_apply, sq_abs, ← sq] using hJ
  have hweight₂' : 2 * J * (1 - 3 * |P.im| / s) < 9 * |P.re| ^ 2 := by
    simpa only [sq_abs] using hweight₂
  have hweight₃' : 2 * J * (1 + 3 * |P.im| / s) < 27 * |P.re| ^ 2 := by
    simpa only [sq_abs] using hweight₃
  have hzero := (absoluteCoordinateDistanceBound P d).trans
    ((sq_le_sq₀ (norm_nonneg _) hR).mpr horigin)
  have hfirstCoordinates : |d.re| ^ 2 + |d.im| ^ 2 + 2 * s * |d.im| / 3 + 2 * U / 9 ≤ R ^ 2 := by
    simpa only [Complex.sq_norm, normSq_apply, sq_abs, ← sq, k] using hfirst'
  have hsecondCoordinates : |d.re| ^ 2 + |d.im| ^ 2 - 2 * s * |d.im| / 3 + 2 * U / 3 ≤ R ^ 2 := by
    simpa only [Complex.sq_norm, normSq_apply, sq_abs, ← sq, k] using hsecond'
  simpa only [sq_abs] using weightedEllipseQuadraticBound |P.re| |P.im| |d.re| |d.im|
    U s J (R ^ 2) hA hsPos hsquare hJ' hJpos hweight₂' hweight₃'
      hzero hfirstCoordinates hsecondCoordinates

/-- The center-independent weighted lower bound differs from `3 / 4` by
the normalized discriminant divided by a positive factor. -/
private lemma weightedDiscriminantIdentity (A U J : ℝ) (hA : A ≠ 0) :
    U / 2 + J ^ 2 / (81 * A) = 3 / 4 + (4 * J ^ 2 - 81 * A * (3 - 2 * U)) / (324 * A) := by
  -- This identity makes the sign and equality cases of the discriminant explicit.
  field_simp
  ring

/-- A containing disk of squared radius at most `3 / 4` must have exactly
that squared radius, and the original parameter must equal one. -/
private lemma smallDiskRigidity (lam w₂ w₃ w₄ c : ℂ) (R : ℝ)
    (hnorm : 1 ≤ ‖lam‖) (hsum : w₂ + w₃ + w₄ = 2 * (1 + lam))
    (hpair : w₂ * w₃ + w₂ * w₄ + w₃ * w₄ = 6 * lam)
    (hsmall : R ^ 2 ≤ 3 / 4) (hc : ‖c‖ ≤ R)
    (h₂ : ‖w₂ - c‖ ≤ R) (h₃ : ‖w₃ - c‖ ≤ R) (h₄ : ‖w₄ - c‖ ≤ R) :
    R ^ 2 = 3 / 4 ∧ lam = 1 := by
  -- Normalize the containing disk, retaining all strict parameter inequalities.
  have hR : 0 ≤ R := (norm_nonneg c).trans hc
  obtain ⟨hlam, huPositive, huSmall, q, hunit, hphase, hsumRot, hsecondRot,
    horiginRot, h₂Rot, h₃Rot, h₄Rot⟩ :=
    centeredDiskParameters lam w₂ w₃ w₄ c R hnorm hsum hpair hsmall hc h₂ h₃ h₄
  let P := q * (2 * (1 + lam) / 3)
  let d := q * (2 * (1 + lam) / 3 - c)
  let U := ‖(2 * lam - 1) * (lam - 2)‖
  let J := 9 / 2 * ‖P‖ ^ 2 - 2 * U - 3 / 2 * Real.sqrt (2 * U) * |P.im|
  have hsmall₂ := (sq_le_sq₀ (norm_nonneg _) hR).mpr h₂Rot
  have hsmall₃ := (sq_le_sq₀ (norm_nonneg _) hR).mpr h₃Rot
  have hsmall₄ := (sq_le_sq₀ (norm_nonneg _) hR).mpr h₄Rot
  obtain ⟨a, ha, _, hfirst, hsecond⟩ := centeredTripleDiskBounds _ _ _ d U
    (R ^ 2) huPositive hsumRot hsecondRot hsmall₂ hsmall₃ hsmall₄
  have halgebra : 0 < J ∧
      2 * J * (1 - 3 * |P.im| / Real.sqrt (2 * U)) < 9 * P.re ^ 2 ∧
      2 * J * (1 + 3 * |P.im| / Real.sqrt (2 * U)) < 27 * P.re ^ 2 ∧
      3 / 4 < ‖P‖ ^ 2 ∧ 3 / 2 - 4 * U / 3 < (‖P‖ - Real.sqrt 3 / 2) ^ 2 ∧
      0 ≤ 4 * J ^ 2 - 81 * P.re ^ 2 * (3 - 2 * U) ∧
      (4 * J ^ 2 - 81 * P.re ^ 2 * (3 - 2 * U) = 0 ↔ lam = 1) :=
    normalizedAlgebraicConditions lam q hnorm hlam huPositive huSmall hunit hphase
  obtain ⟨hJpos, hweight₂, hweight₃, hmean, hgap, hdiscriminant, hequality⟩ := halgebra
  have hweighted := weightedEllipseRadiusBound P d a U R J ha huPositive hR hsmall
    horiginRot rfl hJpos hweight₂ hweight₃ hmean hgap hfirst hsecond
  have hA : 0 < P.re ^ 2 := by
    have hnonneg : 0 ≤ 2 * J * (1 + 3 * |P.im| / Real.sqrt (2 * U)) := by positivity
    linarith only [hweight₃, hnonneg]
  have hid := weightedDiscriminantIdentity (P.re ^ 2) U J hA.ne'
  have hquotient : 0 ≤ (4 * J ^ 2 - 81 * P.re ^ 2 * (3 - 2 * U)) / (324 * P.re ^ 2) := by
    positivity
  have hbase : 3 / 4 ≤ U / 2 + J ^ 2 / (81 * P.re ^ 2) := by
    linarith only [hid, hquotient]
  have hradius : R ^ 2 = 3 / 4 := by
    nlinarith only [hweighted, hbase, hsmall,
      sq_nonneg (|d.re| - J / (9 * P.re ^ 2) * |P.re|),
      sq_nonneg (|d.im| - Real.sqrt (2 * U) / 6)]
  -- Equality forces the nonnegative discriminant term to vanish.
  have hquotientZero : (4 * J ^ 2 - 81 * P.re ^ 2 * (3 - 2 * U)) / (324 * P.re ^ 2) = 0 := by
    nlinarith only [hid, hweighted, hquotient, hsmall,
      sq_nonneg (|d.re| - J / (9 * P.re ^ 2) * |P.re|),
      sq_nonneg (|d.im| - Real.sqrt (2 * U) / 6)]
  have hdenom : 324 * P.re ^ 2 ≠ 0 := by positivity
  have hzero : 4 * J ^ 2 - 81 * P.re ^ 2 * (3 - 2 * U) = 0 :=
    (div_eq_zero_iff.mp hquotientZero).resolve_right hdenom
  exact ⟨hradius, hequality.mp hzero⟩

/-- A triple whose negative real second moment equals its sum of squared
moduli has zero real coordinate at every point. -/
private lemma realPartsVanishOfSecondMoment (z₁ z₂ z₃ : ℂ) (m : ℝ)
    (hmoment : z₁ ^ 2 + z₂ ^ 2 + z₃ ^ 2 = -(m : ℂ))
    (hnorm : ‖z₁‖ ^ 2 + ‖z₂‖ ^ 2 + ‖z₃‖ ^ 2 = m) :
    z₁.re = 0 ∧ z₂.re = 0 ∧ z₃.re = 0 := by
  -- The two identities force the sum of the squared real coordinates to vanish.
  have hre := congrArg re hmoment
  simp only [add_re, pow_two, mul_re, neg_re, ofReal_re] at hre
  simp only [Complex.sq_norm, normSq_apply] at hnorm
  have hreal : z₁.re ^ 2 + z₂.re ^ 2 + z₃.re ^ 2 = 0 := by nlinarith only [hre, hnorm]
  refine ⟨?_, ?_, ?_⟩
  · nlinarith only [hreal, sq_nonneg z₁.re, sq_nonneg z₂.re, sq_nonneg z₃.re]
  · nlinarith only [hreal, sq_nonneg z₁.re, sq_nonneg z₂.re, sq_nonneg z₃.re]
  · nlinarith only [hreal, sq_nonneg z₁.re, sq_nonneg z₂.re, sq_nonneg z₃.re]

/-- In the sharp normalized disk, the centered triple is purely imaginary,
all three points lie on the boundary, and the center has imaginary square `1 / 18`. -/
private lemma sharpCenteredDiskData (z₁ z₂ z₃ d : ℂ)
    (hsum : z₁ + z₂ + z₃ = 0)
    (hsecond : z₁ ^ 2 + z₂ ^ 2 + z₃ ^ 2 = -((4 / 3 : ℝ) : ℂ))
    (horigin : ‖(4 / 3 : ℂ) - d‖ ≤ Real.sqrt 3 / 2)
    (h₁ : ‖z₁ - d‖ ≤ Real.sqrt 3 / 2) (h₂ : ‖z₂ - d‖ ≤ Real.sqrt 3 / 2)
    (h₃ : ‖z₃ - d‖ ≤ Real.sqrt 3 / 2) :
    z₁.re = 0 ∧ z₂.re = 0 ∧ z₃.re = 0 ∧ d.im ^ 2 = 1 / 18 ∧ ‖d‖ ^ 2 = 11 / 36 ∧
      ‖z₁ - d‖ ^ 2 = 3 / 4 ∧ ‖z₂ - d‖ ^ 2 = 3 / 4 ∧ ‖z₃ - d‖ ^ 2 = 3 / 4 := by
  -- Apply the quantitative weighted estimate with the explicit sharp normalized mean.
  have hthree : (0 : ℝ) ≤ 3 := by norm_num
  have htwo : (0 : ℝ) ≤ 2 := by norm_num
  have hsqrt₃ := Real.sq_sqrt hthree
  have hsqrt₂ := Real.sq_sqrt htwo
  have hRnonneg : 0 ≤ Real.sqrt 3 / 2 := by positivity
  have hRsquare : (Real.sqrt 3 / 2) ^ 2 = 3 / 4 := by nlinarith only [hsqrt₃]
  have hs₁ : ‖z₁ - d‖ ^ 2 ≤ 3 / 4 := by
    rw [← hRsquare]
    exact (sq_le_sq₀ (norm_nonneg _) hRnonneg).mpr h₁
  have hs₂ : ‖z₂ - d‖ ^ 2 ≤ 3 / 4 := by
    rw [← hRsquare]
    exact (sq_le_sq₀ (norm_nonneg _) hRnonneg).mpr h₂
  have hs₃ : ‖z₃ - d‖ ^ 2 ≤ 3 / 4 := by
    rw [← hRsquare]
    exact (sq_le_sq₀ (norm_nonneg _) hRnonneg).mpr h₃
  have hU : (0 : ℝ) < 1 := by norm_num
  have hsecond' : z₁ ^ 2 + z₂ ^ 2 + z₃ ^ 2 = -((4 * 1 / 3 : ℝ) : ℂ) := by
    simpa only [mul_one] using hsecond
  obtain ⟨a, ha, hmoment, hfirst, hlast⟩ :=
    centeredTripleDiskBounds z₁ z₂ z₃ d 1 (3 / 4) hU hsum hsecond' hs₁ hs₂ hs₃
  have hJ : (6 : ℝ) = 9 / 2 * ‖(4 / 3 : ℂ)‖ ^ 2 - 2 * 1 -
      3 / 2 * Real.sqrt (2 * 1) * |(4 / 3 : ℂ).im| := by norm_num
  have hJpos : (0 : ℝ) < 6 := by norm_num
  have hweight₂ : 2 * (6 : ℝ) * (1 - 3 * |(4 / 3 : ℂ).im| / Real.sqrt (2 * 1)) <
      9 * (4 / 3 : ℂ).re ^ 2 := by norm_num
  have hweight₃ : 2 * (6 : ℝ) * (1 + 3 * |(4 / 3 : ℂ).im| / Real.sqrt (2 * 1)) <
      27 * (4 / 3 : ℂ).re ^ 2 := by norm_num
  have hmean : (3 / 4 : ℝ) < ‖(4 / 3 : ℂ)‖ ^ 2 := by norm_num
  have hgap : 3 / 2 - 4 * (1 : ℝ) / 3 < (‖(4 / 3 : ℂ)‖ - Real.sqrt 3 / 2) ^ 2 := by
    norm_num
    nlinarith only [hsqrt₃, Real.sqrt_nonneg (3 : ℝ)]
  have hfirst' : a + 2 * 1 / 9 + ‖d‖ ^ 2 +
      Real.sqrt (‖d‖ ^ 2 * a + 8 * 1 * d.im ^ 2 / 9) ≤ (Real.sqrt 3 / 2) ^ 2 := by
    simpa only [hRsquare] using hfirst
  have hlast' : a + 2 * 1 / 3 + ‖d‖ ^ 2 -
      Real.sqrt (‖d‖ ^ 2 * a + 8 * 1 * d.im ^ 2 / 9) ≤ (Real.sqrt 3 / 2) ^ 2 := by
    simpa only [hRsquare] using hlast
  have hweighted := weightedEllipseRadiusBound (4 / 3) d a 1 (Real.sqrt 3 / 2) 6
    ha hU hRnonneg hRsquare.le horigin hJ hJpos hweight₂ hweight₃ hmean hgap hfirst' hlast'
  norm_num only [div_ofNat_re, div_ofNat_im, re_ofNat, im_ofNat, abs_zero,
    mul_one, zero_div, zero_pow, mul_zero, sub_zero] at hweighted
  rw [hRsquare] at hweighted
  have hx : |d.re| = 1 / 2 := by
    nlinarith only [hweighted, sq_nonneg (|d.re| - 1 / 2), sq_nonneg (|d.im| - Real.sqrt 2 / 6)]
  have hy : |d.im| = Real.sqrt 2 / 6 := by
    nlinarith only [hweighted, sq_nonneg (|d.re| - 1 / 2), sq_nonneg (|d.im| - Real.sqrt 2 / 6)]
  have hxSquare := congrArg (fun x : ℝ ↦ x ^ 2) hx
  have hySquare := congrArg (fun x : ℝ ↦ x ^ 2) hy
  have hδ : d.im ^ 2 = 1 / 18 := by
    rw [sq_abs, div_pow, hsqrt₂] at hySquare
    norm_num at hySquare
    exact hySquare
  have hd : ‖d‖ ^ 2 = 11 / 36 := by
    rw [Complex.sq_norm, normSq_apply]
    rw [sq_abs] at hxSquare
    nlinarith only [hxSquare, hδ]
  -- The first ellipse bound forces the minor semiaxis to vanish.
  let K := Real.sqrt (‖d‖ ^ 2 * a + 8 * 1 * d.im ^ 2 / 9)
  have hKarg : 0 ≤ ‖d‖ ^ 2 * a + 8 * 1 * d.im ^ 2 / 9 := by positivity
  have hKsquare : K ^ 2 = ‖d‖ ^ 2 * a + 8 * 1 * d.im ^ 2 / 9 := Real.sq_sqrt hKarg
  have hKnonneg : 0 ≤ K := Real.sqrt_nonneg _
  have hK : 2 / 9 ≤ K := by nlinarith only [hKsquare, ha, hd, hδ, hKnonneg]
  have hfirstK : a + 2 * 1 / 9 + ‖d‖ ^ 2 + K ≤ 3 / 4 := hfirst
  have haZero : a = 0 := by nlinarith only [hfirstK, hK, hd, ha]
  have hmoment' : ‖z₁‖ ^ 2 + ‖z₂‖ ^ 2 + ‖z₃‖ ^ 2 = 4 / 3 := by
    simpa only [haZero, mul_zero, zero_add, mul_one] using hmoment
  obtain ⟨hx₁, hx₂, hx₃⟩ := realPartsVanishOfSecondMoment z₁ z₂ z₃ (4 / 3) hsecond hmoment'
  have hvariance := centeredTripleVariance z₁ z₂ z₃ d hsum
  have he₁ : ‖z₁ - d‖ ^ 2 = 3 / 4 := by linarith only [hvariance, hmoment', hd, hs₁, hs₂, hs₃]
  have he₂ : ‖z₂ - d‖ ^ 2 = 3 / 4 := by linarith only [hvariance, hmoment', hd, hs₁, hs₂, hs₃]
  have he₃ : ‖z₃ - d‖ ^ 2 = 3 / 4 := by linarith only [hvariance, hmoment', hd, hs₁, hs₂, hs₃]
  exact ⟨hx₁, hx₂, hx₃, hδ, hd, he₁, he₂, he₃⟩

/-- A centered purely imaginary boundary triple in the sharp disk has an
explicit product after translating it back by `4 / 3`. -/
private lemma sharpImaginaryTripleProduct (z₁ z₂ z₃ d : ℂ)
    (hsum : z₁ + z₂ + z₃ = 0) (hx₁ : z₁.re = 0) (hx₂ : z₂.re = 0) (hx₃ : z₃.re = 0)
    (hd : ‖d‖ ^ 2 = 11 / 36)
    (he₁ : ‖z₁ - d‖ ^ 2 = 3 / 4) (he₂ : ‖z₂ - d‖ ^ 2 = 3 / 4)
    (he₃ : ‖z₃ - d‖ ^ 2 = 3 / 4) :
    (4 / 3 - z₁) * (4 / 3 - z₂) * (4 / 3 - z₃) =
      (88 : ℂ) / 27 + (8 * d.im / 9 : ℝ) * I := by
  -- The boundary equations give the same quadratic for all three imaginary coordinates.
  have him := congrArg im hsum
  simp only [add_im, zero_im] at him
  simp only [Complex.sq_norm, normSq_apply, sub_re, sub_im, hx₁, hx₂, hx₃] at hd he₁ he₂ he₃
  have hq₁ : z₁.im ^ 2 - 2 * d.im * z₁.im = 4 / 9 := by nlinarith only [hd, he₁]
  have hq₂ : z₂.im ^ 2 - 2 * d.im * z₂.im = 4 / 9 := by nlinarith only [hd, he₂]
  have hq₃ : z₃.im ^ 2 - 2 * d.im * z₃.im = 4 / 9 := by nlinarith only [hd, he₃]
  have hsquares : z₁.im ^ 2 + z₂.im ^ 2 + z₃.im ^ 2 = 4 / 3 := by
    linear_combination hq₁ + hq₂ + hq₃ + 2 * d.im * him
  have hcubes : z₁.im ^ 3 + z₂.im ^ 3 + z₃.im ^ 3 = 8 * d.im / 3 := by
    linear_combination z₁.im * hq₁ + z₂.im * hq₂ + z₃.im * hq₃ +
      2 * d.im * hsquares + (4 / 9 : ℝ) * him
  have hproduct : z₁.im * z₂.im * z₃.im = 8 * d.im / 9 := by
    linear_combination hcubes / 3 -
      (z₁.im ^ 2 + z₂.im ^ 2 + z₃.im ^ 2 - z₁.im * z₂.im -
        z₁.im * z₃.im - z₂.im * z₃.im) * him / 3
  have hpairs : z₁.im * z₂.im + z₁.im * z₃.im + z₂.im * z₃.im = -2 / 3 := by
    linear_combination (z₁.im + z₂.im + z₃.im) * him / 2 - hsquares / 2
  -- The real part uses the second symmetric sum; the imaginary part uses the product.
  apply Complex.ext
  · simp only [mul_re, mul_im, sub_re, sub_im, div_ofNat_re, div_ofNat_im,
      re_ofNat, im_ofNat, add_re, ofReal_re, ofReal_im, I_re, I_im, hx₁, hx₂, hx₃]
    linear_combination -4 * hpairs / 3
  · simp only [mul_re, mul_im, sub_re, sub_im, div_ofNat_re, div_ofNat_im,
      re_ofNat, im_ofNat, add_im, ofReal_re, ofReal_im, I_re, I_im, hx₁, hx₂, hx₃]
    linear_combination hproduct - 16 * him / 9

/-- At `lam = 1`, a sharp containing disk forces one of the two explicitly
signed third symmetric sums. -/
private lemma sharpDiskProductsAtOne (w₂ w₃ w₄ c : ℂ)
    (hsum : w₂ + w₃ + w₄ = 4) (hpair : w₂ * w₃ + w₂ * w₄ + w₃ * w₄ = 6)
    (hc : ‖c‖ ≤ Real.sqrt 3 / 2) (h₂ : ‖w₂ - c‖ ≤ Real.sqrt 3 / 2)
    (h₃ : ‖w₃ - c‖ ≤ Real.sqrt 3 / 2) (h₄ : ‖w₄ - c‖ ≤ Real.sqrt 3 / 2) :
    w₂ * w₃ * w₄ = (88 + 4 * (Real.sqrt 2 : ℂ) * I) / 27 ∨
      w₂ * w₃ * w₄ = (88 - 4 * (Real.sqrt 2 : ℂ) * I) / 27 := by
  -- Center at the arithmetic mean, without any rotation when `lam = 1`.
  let p : ℂ := 4 / 3
  let z₁ := p - w₂
  let z₂ := p - w₃
  let z₃ := p - w₄
  let d := p - c
  have hmean : w₂ + w₃ + w₄ = 3 * p := by
    dsimp only [p]
    linear_combination hsum
  obtain ⟨hzero, hmoment⟩ := centeredTripleMoments p w₂ w₃ w₄ hmean
  have hsecond : z₁ ^ 2 + z₂ ^ 2 + z₃ ^ 2 = -((4 / 3 : ℝ) : ℂ) := by
    dsimp only [z₁, z₂, z₃]
    rw [hmoment, hpair]
    norm_num [p]
  have hdist (w : ℂ) : ‖(p - w) - d‖ = ‖w - c‖ := by
    have hid : (p - w) - d = -(w - c) := by
      dsimp only [d]
      ring
    rw [hid, norm_neg]
  have horigin : ‖(4 / 3 : ℂ) - d‖ ≤ Real.sqrt 3 / 2 := by
    dsimp only [d, p]
    simpa only [sub_sub_cancel] using hc
  have hd₂ : ‖z₁ - d‖ ≤ Real.sqrt 3 / 2 := (hdist w₂).trans_le h₂
  have hd₃ : ‖z₂ - d‖ ≤ Real.sqrt 3 / 2 := (hdist w₃).trans_le h₃
  have hd₄ : ‖z₃ - d‖ ≤ Real.sqrt 3 / 2 := (hdist w₄).trans_le h₄
  obtain ⟨hx₁, hx₂, hx₃, hδ, hd, he₁, he₂, he₃⟩ :=
    sharpCenteredDiskData z₁ z₂ z₃ d hzero hsecond horigin hd₂ hd₃ hd₄
  have hproduct : w₂ * w₃ * w₄ = (88 : ℂ) / 27 + (8 * d.im / 9 : ℝ) * I := by
    have h := sharpImaginaryTripleProduct z₁ z₂ z₃ d hzero hx₁ hx₂ hx₃ hd he₁ he₂ he₃
    simpa only [z₁, z₂, z₃, p, sub_sub_cancel] using h
  have htwo : (0 : ℝ) ≤ 2 := by norm_num
  have hsqrt := Real.sq_sqrt htwo
  have hδSquare : d.im ^ 2 = (Real.sqrt 2 / 6) ^ 2 := by nlinarith only [hδ, hsqrt]
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp hδSquare with hplus | hminus
  · left
    rw [hproduct, hplus]
    push_cast
    ring
  · right
    rw [hproduct, hminus]
    push_cast
    ring

/-- For `t² = 2`, the sharp cubic has a double root at `(4 + t * I) / 3`. -/
private lemma sharpCubicFactorization (t : ℝ) (ht : t ^ 2 = 2) (z : ℂ) :
    (z - (4 + (t : ℂ) * I) / 3) ^ 2 * (z - (4 - 2 * (t : ℂ) * I) / 3) =
      z ^ 3 - 4 * z ^ 2 + 6 * z - (88 + 4 * (t : ℂ) * I) / 27 := by
  -- Compute coordinates so that the only irrational relation needed is `t² = 2`.
  apply Complex.ext
  · simp [pow_succ, mul_re, mul_im]
    linear_combination (z.re / 3 - 4 / 9) * ht
  · simp [pow_succ, mul_re, mul_im]
    linear_combination (z.im / 3 - 2 * t / 27) * ht

/-- A triple with the sharp symmetric sums has every entry among the two
explicit roots, with no distinctness requirement. -/
private lemma sharpCubicRoots (t : ℝ) (ht : t ^ 2 = 2) (a b c z : ℂ)
    (hsum : a + b + c = 4) (hpair : a * b + a * c + b * c = 6)
    (hprod : a * b * c = (88 + 4 * (t : ℂ) * I) / 27)
    (hz : z = a ∨ z = b ∨ z = c) :
    z = (4 + (t : ℂ) * I) / 3 ∨ z = (4 - 2 * (t : ℂ) * I) / 3 := by
  -- Compare the monic cubics and then use the explicit double-root factorization.
  have hzero := cubicVanishesAtEntry a b c z hz
  rw [hsum, hpair, hprod, ← sharpCubicFactorization t ht z] at hzero
  rcases mul_eq_zero.mp hzero with hdouble | hsingle
  · exact Or.inl (sub_eq_zero.mp (eq_zero_of_pow_eq_zero hdouble))
  · exact Or.inr (sub_eq_zero.mp hsingle)

/-- The origin and the two sharp roots lie on the circle centered at
`(5 - t * I) / 6` with squared radius `3 / 4` when `t² = 2`. -/
private lemma sharpDiskSquaredDistances (t : ℝ) (ht : t ^ 2 = 2) :
    ‖(5 - (t : ℂ) * I) / 6‖ ^ 2 = 3 / 4 ∧
    ‖(4 + (t : ℂ) * I) / 3 - (5 - (t : ℂ) * I) / 6‖ ^ 2 = 3 / 4 ∧
    ‖(4 - 2 * (t : ℂ) * I) / 3 - (5 - (t : ℂ) * I) / 6‖ ^ 2 = 3 / 4 := by
  -- All three coordinate calculations use the same quadratic relation on `t`.
  simp only [Complex.sq_norm, normSq_apply, div_ofNat_re, div_ofNat_im,
    sub_re, sub_im, mul_re, mul_im, ofReal_re, ofReal_im, I_re, I_im,
    re_ofNat, im_ofNat]
  norm_num
  constructor
  · nlinarith
  · constructor
    · nlinarith
    · nlinarith

/-- A nonnegative number with square `3 / 4` equals `Real.sqrt 3 / 2`. -/
private lemma eqSharpRadiusOfSquare (x : ℝ) (hx : 0 ≤ x) (hsq : x ^ 2 = 3 / 4) :
    x = Real.sqrt 3 / 2 := by
  -- Nonnegativity selects the positive square root.
  have hthree : (0 : ℝ) ≤ 3 := by norm_num
  have hsqrt := Real.sq_sqrt hthree
  have hnonneg := Real.sqrt_nonneg (3 : ℝ)
  nlinarith

/-- The sharp symmetric sums give an explicit containing disk of radius
`Real.sqrt 3 / 2`, for either sign of the imaginary parameter. -/
private lemma sharpSymmetricSumsContainingDisk (t : ℝ) (ht : t ^ 2 = 2) (a b c : ℂ)
    (hsum : a + b + c = 4) (hpair : a * b + a * c + b * c = 6)
    (hprod : a * b * c = (88 + 4 * (t : ℂ) * I) / 27) :
    ∃ d : ℂ, ∀ z ∈ ({0, a, b, c} : Set ℂ), ‖z - d‖ ≤ Real.sqrt 3 / 2 := by
  -- Every entry is one of the explicit roots, so one circle contains the whole set.
  obtain ⟨hzero, hfirst, hsecond⟩ := sharpDiskSquaredDistances t ht
  have hd := eqSharpRadiusOfSquare _ (norm_nonneg _) hzero
  have ha := eqSharpRadiusOfSquare _ (norm_nonneg _) hfirst
  have hb := eqSharpRadiusOfSquare _ (norm_nonneg _) hsecond
  refine ⟨(5 - (t : ℂ) * I) / 6, ?_⟩
  intro z hz
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hz
  rcases hz with rfl | hentry
  · simpa only [zero_sub, norm_neg, hd] using le_refl (Real.sqrt 3 / 2)
  · rcases sharpCubicRoots t ht a b c z hsum hpair hprod hentry with rfl | rfl
    · exact ha.le
    · exact hb.le

/-- **Theorem 1.4 (§4.5), bound.**
The norm bound on `λ` and the two symmetric-sum identities force the enclosing
radius of `{0, w2, w3, w4}` to be at least `Real.sqrt 3 / 2`.
The points may repeat. -/
theorem enclosingRadius_ge_sqrt_three_div_two (lam w2 w3 w4 : ℂ)
    (hnorm : 1 ≤ ‖lam‖) (hsum : w2 + w3 + w4 = 2 * (1 + lam))
    (hpair : w2 * w3 + w2 * w4 + w3 * w4 = 6 * lam) :
    Real.sqrt 3 / 2 ≤ Metric.enclosingRadius {0, w2, w3, w4} := by
  -- Remark 4.3. At a minimizing center, containment of 0 gives the bound on ‖c‖,
  -- and containment of w₂, w₃, w₄ gives the three bounds on ‖wⱼ - c‖.
  let Z : Set ℂ := {0, w2, w3, w4}
  have hfinite : Z.Finite := (((Set.finite_singleton w4).insert w3).insert w2).insert 0
  have hzero : (0 : ℂ) ∈ Z := Set.mem_insert _ _
  have hnonempty : Z.Nonempty := ⟨0, hzero⟩
  have hR := Metric.enclosingRadius_nonneg Z hfinite hnonempty
  obtain ⟨c, hc⟩ := Metric.enclosingRadius_exists_center Z hfinite hnonempty
  have hdist (z : ℂ) (hz : z ∈ Z) : ‖z - c‖ ≤ Metric.enclosingRadius Z := by
    rw [← hc]
    exact le_csSup (hfinite.image _).bddAbove (Set.mem_image_of_mem _ hz)
  have hd₀ : ‖c‖ ≤ Metric.enclosingRadius Z := by
    simpa only [zero_sub, norm_neg] using hdist 0 hzero
  have hmem₂ : w2 ∈ Z := by simp [Z]
  have hmem₃ : w3 ∈ Z := by simp [Z]
  have hmem₄ : w4 ∈ Z := by simp [Z]
  have hd₂ : ‖w2 - c‖ ≤ Metric.enclosingRadius Z := hdist w2 hmem₂
  have hd₃ : ‖w3 - c‖ ≤ Metric.enclosingRadius Z := hdist w3 hmem₃
  have hd₄ : ‖w4 - c‖ ≤ Metric.enclosingRadius Z := hdist w4 hmem₄
  have hthree : (0 : ℝ) ≤ 3 := by norm_num
  have hsqrt := Real.sq_sqrt hthree
  have hsqrtNonneg := Real.sqrt_nonneg (3 : ℝ)
  by_cases hsmall : (Metric.enclosingRadius Z) ^ 2 ≤ 3 / 4
  · -- Center and rotate before applying the ellipse and weighted-square estimates.
    have hbound := (smallDiskRigidity lam w2 w3 w4 c (Metric.enclosingRadius Z)
      hnorm hsum hpair hsmall hd₀ hd₂ hd₃ hd₄).1
    nlinarith only [hbound, hR, hsqrt, hsqrtNonneg]
  · -- Outside the small-radius case the desired comparison is immediate.
    nlinarith only [hsmall, hR, hsqrt, hsqrtNonneg]

/-- **Theorem 1.4 (§4.5), equality.**
Under the norm bound and symmetric-sum identities, the enclosing radius equals
`Real.sqrt 3 / 2` exactly when `λ = 1` and the triple product is
`(88 + 4 * (Real.sqrt 2 : ℂ) * Complex.I) / 27` or
`(88 - 4 * (Real.sqrt 2 : ℂ) * Complex.I) / 27`. The points may repeat. -/
theorem enclosingRadius_eq_sqrt_three_div_two_iff (lam w2 w3 w4 : ℂ)
    (hnorm : 1 ≤ ‖lam‖) (hsum : w2 + w3 + w4 = 2 * (1 + lam))
    (hpair : w2 * w3 + w2 * w4 + w3 * w4 = 6 * lam) :
    Metric.enclosingRadius {0, w2, w3, w4} = Real.sqrt 3 / 2 ↔
      lam = 1 ∧
        (w2 * w3 * w4 = (88 + 4 * (Real.sqrt 2 : ℂ) * Complex.I) / 27 ∨
         w2 * w3 * w4 = (88 - 4 * (Real.sqrt 2 : ℂ) * Complex.I) / 27) := by
  have hfinite : ({0, w2, w3, w4} : Set ℂ).Finite := by simp
  have hnonempty : ({0, w2, w3, w4} : Set ℂ).Nonempty := Set.insert_nonempty _ _
  constructor
  · intro hradius
    -- An attaining sharp disk supplies the equality cases of the same estimates.
    obtain ⟨c, hc⟩ := Metric.enclosingRadius_exists_center _ hfinite hnonempty
    have hdist (z : ℂ) (hz : z ∈ ({0, w2, w3, w4} : Set ℂ)) :
        ‖z - c‖ ≤ Real.sqrt 3 / 2 := by
      rw [← hradius, ← hc]
      exact le_csSup (hfinite.image _).bddAbove (Set.mem_image_of_mem _ hz)
    have hmem₀ : (0 : ℂ) ∈ ({0, w2, w3, w4} : Set ℂ) := by simp
    have hmem₂ : w2 ∈ ({0, w2, w3, w4} : Set ℂ) := by simp
    have hmem₃ : w3 ∈ ({0, w2, w3, w4} : Set ℂ) := by simp
    have hmem₄ : w4 ∈ ({0, w2, w3, w4} : Set ℂ) := by simp
    have hd₀ : ‖c‖ ≤ Real.sqrt 3 / 2 := by
      simpa only [zero_sub, norm_neg] using hdist 0 hmem₀
    have hd₂ := hdist w2 hmem₂
    have hd₃ := hdist w3 hmem₃
    have hd₄ := hdist w4 hmem₄
    have hthree : (0 : ℝ) ≤ 3 := by norm_num
    have hsqrt := Real.sq_sqrt hthree
    have hsmall : (Real.sqrt 3 / 2) ^ 2 ≤ 3 / 4 := by nlinarith only [hsqrt]
    have hlam := (smallDiskRigidity lam w2 w3 w4 c (Real.sqrt 3 / 2)
      hnorm hsum hpair hsmall hd₀ hd₂ hd₃ hd₄).2
    refine ⟨hlam, ?_⟩
    -- At `lam = 1`, the boundary triple determines its signed third symmetric sum.
    have hsumOne : w2 + w3 + w4 = 4 := by
      rw [hlam] at hsum
      linear_combination hsum
    have hpairOne : w2 * w3 + w2 * w4 + w3 * w4 = 6 := by
      simpa only [hlam, mul_one] using hpair
    exact sharpDiskProductsAtOne w2 w3 w4 c hsumOne hpairOne hd₀ hd₂ hd₃ hd₄
  · rintro ⟨rfl, hpositive | hnegative⟩
    all_goals
      have hsumOne : w2 + w3 + w4 = 4 := by linear_combination hsum
      have hpairOne : w2 * w3 + w2 * w4 + w3 * w4 = 6 := by simpa using hpair
      have htwo : (0 : ℝ) ≤ 2 := by norm_num
      have hsqrt := Real.sq_sqrt htwo
      refine le_antisymm ?_
        (enclosingRadius_ge_sqrt_three_div_two 1 w2 w3 w4 hnorm hsum hpair)
      apply (Metric.enclosingRadius_le_iff _ hfinite hnonempty _).mpr
    · obtain ⟨c, hc⟩ := sharpSymmetricSumsContainingDisk (Real.sqrt 2) hsqrt
        w2 w3 w4 hsumOne hpairOne hpositive
      refine ⟨c, ?_⟩
      intro z hz
      simpa only [Metric.mem_closedBall, dist_eq_norm] using hc z hz
    · have hnegativeSquare : (-Real.sqrt 2) ^ 2 = 2 := by nlinarith only [hsqrt]
      have hnegativeProduct : w2 * w3 * w4 = (88 + 4 * ((-Real.sqrt 2 : ℝ) : ℂ) * I) / 27 := by
        simpa only [ofReal_neg, mul_neg, neg_mul, sub_eq_add_neg] using hnegative
      obtain ⟨c, hc⟩ := sharpSymmetricSumsContainingDisk (-Real.sqrt 2) hnegativeSquare
        w2 w3 w4 hsumOne hpairOne hnegativeProduct
      refine ⟨c, ?_⟩
      intro z hz
      simpa only [Metric.mem_closedBall, dist_eq_norm] using hc z hz

end Complex
