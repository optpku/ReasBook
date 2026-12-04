/-
Authors: Chengliang Tan
Released under Apache 2.0 license as described in the file LICENSE.
Formalization tool: Quokka.
-/
module

public import HigherDerivativeSendov_2026.ReasLib.Topology.MetricSpace.Excess
public import HigherDerivativeSendov_2026.ReasLib.Analysis.Complex.FourPointRadius
public import Mathlib.Algebra.Polynomial.Derivative
public import Mathlib.Algebra.Polynomial.Roots
public import Mathlib.Analysis.Complex.Exponential
public import Mathlib.Analysis.Real.Sqrt
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Analysis.SpecialFunctions.Complex.Arg
import Mathlib.Tactic

@[expose] public section

namespace Polynomial

/-- A complex polynomial of positive degree has a nonempty root set. -/
private lemma rootSetNonemptyOfNatDegreePos (f : ℂ[X]) (h : 0 < f.natDegree) :
    (f.rootSet ℂ).Nonempty := by
  -- Algebraic closedness provides a root, which also belongs to the distinct root set.
  have hf : f ≠ 0 := ne_zero_of_natDegree_gt h
  have hd : f.degree ≠ 0 := by
    intro hz
    have hn : f.natDegree = 0 := natDegree_eq_of_degree_eq_some hz
    omega
  obtain ⟨a, ha⟩ := IsAlgClosed.exists_root f hd
  exact ⟨a, (mem_rootSet_of_ne hf).mpr ha⟩

/-- A quartic factors into four linear factors with any prescribed root first. -/
private lemma quarticFactorizationAtRoot (f : ℂ[X]) (hdegree : f.natDegree = 4)
    {a : ℂ} (ha : a ∈ f.rootSet ℂ) :
    ∃ c r s t : ℂ, c ≠ 0 ∧
      f = C c * (X - C a) * (X - C r) * (X - C s) * (X - C t) := by
  classical
  -- Erasing one occurrence retains all other multiplicities, including repetitions of a.
  have hf := ne_zero_of_mem_rootSet ha
  have har : a ∈ f.roots := (mem_roots hf).mpr ((mem_rootSet_of_ne hf).mp ha)
  have hcard : (f.roots.erase a).card = 3 := by
    rw [Multiset.card_erase_of_mem har, ← (IsAlgClosed.splits f).natDegree_eq_card_roots,
      hdegree]
    norm_num
  obtain ⟨r, s, t, hrest⟩ := Multiset.card_eq_three.mp hcard
  have hlist : f.roots = a ::ₘ {r, s, t} := by
    rw [← hrest, Multiset.cons_erase har]
  refine ⟨f.leadingCoeff, r, s, t, leadingCoeff_ne_zero.mpr hf, ?_⟩
  simpa [hlist, mul_assoc] using (IsAlgClosed.splits f).eq_prod_roots

/-- The distinct roots of a nonzero scalar times four linear factors form their set. -/
private lemma rootSetFourFactors (c a r s t : ℂ) (hc : c ≠ 0) :
    (C c * (X - C a) * (X - C r) * (X - C s) * (X - C t)).rootSet ℂ =
      {a, r, s, t} := by
  -- Evaluation turns the product into a disjunction of four equalities.
  have hn : C c * (X - C a) * (X - C r) * (X - C s) * (X - C t) ≠ 0 :=
    mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (C_ne_zero.mpr hc)
      (X_sub_C_ne_zero a)) (X_sub_C_ne_zero r)) (X_sub_C_ne_zero s)) (X_sub_C_ne_zero t)
  ext z
  simp [mem_rootSet_of_ne hn, hc, sub_eq_zero, or_assoc]

/-- Evaluating the second derivative of a quartic in affine root coordinates gives
its two elementary symmetric sums. -/
private lemma affineQuarticSecondDerivative (c a d r s t x : ℂ) :
    (derivative (derivative
      (C c * (X - C a) * (X - C (a + d * r)) * (X - C (a + d * s)) *
        (X - C (a + d * t))))).eval (a + d * x) =
      2 * c * d ^ 2 * (6 * x ^ 2 - 3 * (r + s + t) * x + (r * s + r * t + s * t)) := by
  -- Differentiate the product before collecting the affine-coordinate coefficients.
  simp only [derivative_mul, derivative_sub, derivative_X, derivative_C,
    derivative_add, derivative_one, derivative_zero, eval_add, eval_sub, eval_mul,
    eval_C, eval_X, eval_one, eval_zero]
  ring

/-- Normalizing at a root and its nearest distinct second-derivative root yields
the symmetric-sum constraints for a four-point configuration. -/
private lemma quarticNearestDerivativeRootData (f : ℂ[X]) (hdegree : f.natDegree = 4)
    (a ζ : ℂ) (ha : a ∈ f.rootSet ℂ)
    (hζ : ζ ∈ (derivative (derivative f)).rootSet ℂ) (hne : ζ ≠ a)
    (hnear : ∀ η ∈ (derivative (derivative f)).rootSet ℂ, ‖ζ - a‖ ≤ ‖η - a‖) :
    ∃ c lam r s t : ℂ, c ≠ 0 ∧ 1 ≤ ‖lam‖ ∧
      r + s + t = 2 * (1 + lam) ∧ r * s + r * t + s * t = 6 * lam ∧
      f = C c * (X - C a) * (X - C (a + (ζ - a) * r)) * (X - C (a + (ζ - a) * s)) *
        (X - C (a + (ζ - a) * t)) := by
  -- Start with multiplicity-preserving linear factors and normalize their displacements.
  obtain ⟨c, u, v, w, hc, hf⟩ := quarticFactorizationAtRoot f hdegree ha
  let d := ζ - a
  have hd : d ≠ 0 := sub_ne_zero.mpr hne
  let r := (u - a) / d
  let s := (v - a) / d
  let t := (w - a) / d
  have hu : a + d * r = u := by
    dsimp [r]
    field_simp
    ring
  have hv : a + d * s = v := by
    dsimp [s]
    field_simp
    ring
  have hw : a + d * t = w := by
    dsimp [t]
    field_simp
    ring
  have hfactor : f = C c * (X - C a) * (X - C (a + d * r)) * (X - C (a + d * s)) *
      (X - C (a + d * t)) := by
    rw [hu, hv, hw]
    exact hf
  have hsecond : derivative (derivative f) ≠ 0 := ne_zero_of_mem_rootSet hζ
  have hζeval : (derivative (derivative f)).eval ζ = 0 :=
    (mem_rootSet_of_ne hsecond).mp hζ
  have hζcoord : a + d * 1 = ζ := by
    dsimp [d]
    ring
  have hzero : 6 - 3 * (r + s + t) + (r * s + r * t + s * t) = 0 := by
    rw [hfactor, ← hζcoord, affineQuarticSecondDerivative] at hζeval
    have hscalar : 2 * c * d ^ 2 ≠ 0 := mul_ne_zero (mul_ne_zero two_ne_zero hc) (pow_ne_zero 2 hd)
    have hz := (mul_eq_zero.mp hζeval).resolve_left hscalar
    simpa only [one_pow, mul_one] using hz
  -- Vieta's relations identify the other derivative root without choosing an ordering.
  let lam := (r + s + t) / 2 - 1
  have hsum : r + s + t = 2 * (1 + lam) := by
    dsimp [lam]
    ring
  have hpair : r * s + r * t + s * t = 6 * lam := by
    dsimp [lam]
    linear_combination hzero
  have hη : a + d * lam ∈ (derivative (derivative f)).rootSet ℂ := by
    apply (mem_rootSet_of_ne hsecond).mpr
    have heval := affineQuarticSecondDerivative c a d r s t lam
    rw [hsum, hpair] at heval
    have hcalc : 2 * c * d ^ 2 * (6 * lam ^ 2 - 3 * (2 * (1 + lam)) * lam + 6 * lam) = 0 := by
      ring
    simpa only [coe_aeval_eq_eval, hfactor] using heval.trans hcalc
  have hnorm : 1 ≤ ‖lam‖ := by
    have hbound := hnear _ hη
    have hdist : a + d * lam - a = d * lam := by ring
    rw [hdist, norm_mul] at hbound
    have hdpos : 0 < ‖d‖ := norm_pos_iff.mpr hd
    nlinarith only [hbound, hdpos]
  exact ⟨c, lam, r, s, t, hc, hnorm, hsum, hpair, hfactor⟩

/-- The unit disk containing four affine points bounds the radius of their
normalized four-point configuration. -/
private lemma normalizedEnclosingRadiusLe (a d r s t : ℂ) (hd : d ≠ 0)
    (h₀ : ‖a‖ ≤ 1) (h₁ : ‖a + d * r‖ ≤ 1) (h₂ : ‖a + d * s‖ ≤ 1)
    (h₃ : ‖a + d * t‖ ≤ 1) :
    Metric.enclosingRadius {0, r, s, t} ≤ 1 / ‖d‖ := by
  -- The transformed disk has center -a/d and radius 1/‖d‖.
  have hfinite : ({0, r, s, t} : Set ℂ).Finite := by simp
  have hnonempty : ({0, r, s, t} : Set ℂ).Nonempty := Set.insert_nonempty _ _
  apply (Metric.enclosingRadius_le_iff _ hfinite hnonempty _).mpr
  refine ⟨-a / d, ?_⟩
  have hpoint (z : ℂ) (hz : ‖a + d * z‖ ≤ 1) : z ∈ Metric.closedBall (-a / d) (1 / ‖d‖) := by
    have hcoord : z - (-a / d) = (a + d * z) / d := by
      field_simp
      ring
    rw [Metric.mem_closedBall, dist_eq_norm, hcoord, norm_div]
    exact div_le_div_of_nonneg_right hz (norm_nonneg d)
  intro z hz
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hz
  rcases hz with hz | hz | hz | hz
  · subst z
    have hzero : ‖a + d * 0‖ ≤ 1 := by simpa only [mul_zero, add_zero] using h₀
    exact hpoint 0 hzero
  · subst z
    exact hpoint r h₁
  · subst z
    exact hpoint s h₂
  · subst z
    exact hpoint t h₃

/-- **Theorem B (§2.2), bound.**
For a complex quartic with all zeros in the closed unit disk, the directed distance
from its distinct zeros to those of its second ordinary derivative is at most
`2 / Real.sqrt 3`. -/
theorem rootExcess_le_two_div_sqrt_three (f : ℂ[X]) (hdegree : f.natDegree = 4)
    (hroots : f.rootSet ℂ ⊆ Metric.closedBall (0 : ℂ) 1) :
    Metric.excess (f.rootSet ℂ) ((derivative (derivative f)).rootSet ℂ) ≤
      2 / Real.sqrt 3 := by
  -- Compact finite root sets turn the directed bound into a pointwise nearest-root bound.
  have hfpos : 0 < f.natDegree := by omega
  have hsecondDegree : (derivative (derivative f)).natDegree = 2 := by
    rw [natDegree_derivative, natDegree_derivative, hdegree]
  have hsecondPos : 0 < (derivative (derivative f)).natDegree := by omega
  have hnonempty := rootSetNonemptyOfNatDegreePos f hfpos
  have hnonemptySecond := rootSetNonemptyOfNatDegreePos _ hsecondPos
  have hcompact := (f.rootSet_finite ℂ).isCompact
  have hcompactSecond := ((derivative (derivative f)).rootSet_finite ℂ).isCompact
  apply (Metric.excess_le_iff _ _ hcompact hnonempty hcompactSecond hnonemptySecond _).mpr
  intro a ha
  obtain ⟨ζ, hζ, hdist⟩ := hcompactSecond.exists_infDist_eq_dist hnonemptySecond a
  refine ⟨ζ, hζ, ?_⟩
  have hsqrtpos : 0 < Real.sqrt 3 := Real.sqrt_pos.mpr (zero_lt_three)
  by_cases heq : ζ = a
  · subst ζ
    simpa only [dist_self] using (le_of_lt (div_pos zero_lt_two hsqrtpos))
  · have hnear (η : ℂ) (hη : η ∈ (derivative (derivative f)).rootSet ℂ) :
        ‖ζ - a‖ ≤ ‖η - a‖ := by
      have hb : Metric.infDist a ((derivative (derivative f)).rootSet ℂ) ≤ dist a η :=
        Metric.infDist_le_dist_of_mem hη
      simpa only [hdist, dist_eq_norm, norm_sub_rev] using hb
    obtain ⟨c, lam, r, s, t, hc, hnorm, hsum, hpair, hfactor⟩ :=
      quarticNearestDerivativeRootData f hdegree a ζ ha hζ heq hnear
    have hset : f.rootSet ℂ = {a, a + (ζ - a) * r, a + (ζ - a) * s, a + (ζ - a) * t} := by
      rw [hfactor, rootSetFourFactors _ _ _ _ _ hc]
    have hunit (z : ℂ) (hz : z ∈ ({a, a + (ζ - a) * r, a + (ζ - a) * s, a + (ζ - a) * t} : Set ℂ)) :
        ‖z‖ ≤ 1 := by
      rw [← hset] at hz
      simpa only [Metric.mem_closedBall, dist_zero_right] using hroots hz
    have h₀ : ‖a‖ ≤ 1 := hunit a (Set.mem_insert _ _)
    have h₁ : ‖a + (ζ - a) * r‖ ≤ 1 := by
      apply hunit
      simp
    have h₂ : ‖a + (ζ - a) * s‖ ≤ 1 := by
      apply hunit
      simp
    have h₃ : ‖a + (ζ - a) * t‖ ≤ 1 := by
      apply hunit
      simp
    -- Compare the normalized containing disk with the sharp four-point radius.
    have hd : ζ - a ≠ 0 := sub_ne_zero.mpr heq
    have hbound := (Complex.enclosingRadius_ge_sqrt_three_div_two lam r s t hnorm hsum hpair).trans
      (normalizedEnclosingRadiusLe a (ζ - a) r s t hd h₀ h₁ h₂ h₃)
    have hproduct : Real.sqrt 3 / 2 * ‖ζ - a‖ ≤ 1 :=
      (le_div_iff₀ (norm_pos_iff.mpr hd)).mp hbound
    rw [dist_comm, dist_eq_norm]
    apply (le_div_iff₀ hsqrtpos).mpr
    nlinarith only [hproduct]

/-- The three elementary symmetric functions determine the monic cubic. -/
private lemma cubicSymmetricFactorization (r s t : ℂ) :
    (X - C r) * (X - C s) * (X - C t) =
      (X : ℂ[X]) ^ 3 - C (r + s + t) * X ^ 2 + C (r * s + r * t + s * t) * X - C (r * s * t) := by
  -- Expand coefficient maps once, then use the commutative polynomial ring.
  simp only [map_add, map_mul]
  ring

/-- The sharp cubic with signed radical parameter has one double linear factor. -/
private lemma sharpCubicFactorization (t : ℝ) (ht : t ^ 2 = 2) :
    (X - C ((4 + (t : ℂ) * Complex.I) / 3)) ^ 2 * (X - C ((4 - 2 * (t : ℂ) * Complex.I) / 3)) =
      (X : ℂ[X]) ^ 3 - C 4 * X ^ 2 + C 6 * X - C ((88 + 4 * (t : ℂ) * Complex.I) / 27) := by
  -- Evaluation reduces polynomial equality to the scalar quadratic relation t² = 2.
  apply Polynomial.funext
  intro z
  simp only [eval_mul, eval_pow, eval_sub, eval_add, eval_C, eval_X]
  apply Complex.ext
  · simp [pow_succ, Complex.mul_re, Complex.mul_im]
    linear_combination (z.re / 3 - 4 / 9) * ht
  · simp [pow_succ, Complex.mul_re, Complex.mul_im]
    linear_combination (z.im / 3 - 2 * t / 27) * ht

/-- A quartic with the sharp normalized symmetric functions has explicit linear factors. -/
private lemma sharpNormalizedQuarticFactorization (t : ℝ) (ht : t ^ 2 = 2)
    (r s v : ℂ) (hsum : r + s + v = 4) (hpair : r * s + r * v + s * v = 6)
    (hprod : r * s * v = (88 + 4 * (t : ℂ) * Complex.I) / 27) :
    X * (X - C r) * (X - C s) * (X - C v) =
      (X : ℂ[X]) * (X - C ((4 + (t : ℂ) * Complex.I) / 3)) ^ 2 *
        (X - C ((4 - 2 * (t : ℂ) * Complex.I) / 3)) := by
  -- Both factorizations describe the same monic cubic after removing X.
  have hcubic := cubicSymmetricFactorization r s v
  rw [hsum, hpair, hprod, ← sharpCubicFactorization t ht] at hcubic
  calc
    X * (X - C r) * (X - C s) * (X - C v) = X * ((X - C r) * (X - C s) * (X - C v)) := by ring
    _ = X * ((X - C ((4 + (t : ℂ) * Complex.I) / 3)) ^ 2 *
        (X - C ((4 - 2 * (t : ℂ) * Complex.I) / 3))) := congrArg (fun p : ℂ[X] ↦ X * p) hcubic
    _ = _ := by ring

/-- The weighted squared norms of the three translated extremal points have
variance exactly `‖b‖²`. -/
private lemma translatedExtremalVariance (b u : ℂ) (t : ℝ) (ht : t ^ 2 = 2) :
    (1 / 4 : ℝ) * ‖b + u‖ ^ 2 +
      (3 / 8 : ℝ) * ‖b + u * (-1 / 3 + (2 * (t : ℂ) / 3) * Complex.I)‖ ^ 2 +
      (3 / 8 : ℝ) * ‖b + u * (-1 / 3 - (2 * (t : ℂ) / 3) * Complex.I)‖ ^ 2 = ‖b‖ ^ 2 + ‖u‖ ^ 2 := by
  -- The three weights have sum one and their weighted vector mean vanishes.
  simp only [Complex.sq_norm, Complex.normSq_apply, Complex.add_re, Complex.add_im,
    Complex.sub_re, Complex.sub_im, Complex.mul_re, Complex.mul_im,
    Complex.div_ofNat_re, Complex.div_ofNat_im, Complex.ofReal_re, Complex.ofReal_im,
    Complex.I_re, Complex.I_im, Complex.neg_re, Complex.neg_im,
    Complex.one_re, Complex.one_im]
  norm_num
  linear_combination ((u.re ^ 2 + u.im ^ 2) / 3) * ht

/-- Three translated extremal unit vectors can all lie in the unit disk only
when their translation is zero. -/
private lemma translatedExtremalRootsCenterZero (b u : ℂ) (t : ℝ)
    (hu : ‖u‖ = 1) (ht : t ^ 2 = 2) (h₀ : ‖b + u‖ ≤ 1)
    (h₁ : ‖b + u * (-1 / 3 + (2 * (t : ℂ) / 3) * Complex.I)‖ ≤ 1)
    (h₂ : ‖b + u * (-1 / 3 - (2 * (t : ℂ) / 3) * Complex.I)‖ ≤ 1) : b = 0 := by
  -- Each squared norm is at most one, so the variance identity forces ‖b‖² = 0.
  have hv := translatedExtremalVariance b u t ht
  rw [hu] at hv
  have hs₀ := sq_le_sq₀ (norm_nonneg (b + u)) zero_le_one |>.mpr h₀
  have hs₁ := (sq_le_sq₀
    (norm_nonneg (b + u * (-1 / 3 + (2 * (t : ℂ) / 3) * Complex.I))) zero_le_one).mpr h₁
  have hs₂ := (sq_le_sq₀
    (norm_nonneg (b + u * (-1 / 3 - (2 * (t : ℂ) / 3) * Complex.I))) zero_le_one).mpr h₂
  have hz : ‖b‖ = 0 := by nlinarith only [hv, hs₀, hs₁, hs₂, sq_nonneg ‖b‖]
  exact norm_eq_zero.mp hz

/-- Affine evaluation of four linear factors equals the normalized evaluation
multiplied by the fourth power of the scale. -/
private lemma affineFourFactorsEval (c a d r s t z : ℂ) (hd : d ≠ 0) :
    (C c * (X - C a) * (X - C (a + d * r)) * (X - C (a + d * s)) * (X - C (a + d * t))).eval z =
      c * d ^ 4 * (X * (X - C r) * (X - C s) * (X - C t) : ℂ[X]).eval ((z - a) / d) := by
  -- Cancel the nonzero scale separately from the polynomial comparison.
  simp only [eval_mul, eval_sub, eval_X, eval_C]
  field_simp
  ring

/-- Equal normalized quartic factorizations remain equal after an affine change
of variable and multiplication by a scalar. -/
private lemma affineFourFactorsCongr (c a d r s t v w x : ℂ) (hd : d ≠ 0)
    (h : X * (X - C r) * (X - C s) * (X - C t) = (X : ℂ[X]) * (X - C v) * (X - C w) * (X - C x)) :
    C c * (X - C a) * (X - C (a + d * r)) * (X - C (a + d * s)) * (X - C (a + d * t)) =
      C c * (X - C a) * (X - C (a + d * v)) * (X - C (a + d * w)) * (X - C (a + d * x)) := by
  -- Use the same evaluation normal form on both sides.
  apply Polynomial.funext
  intro z
  rw [affineFourFactorsEval _ _ _ _ _ _ _ hd, h,
    ← affineFourFactorsEval _ _ _ _ _ _ _ hd]

/-- The quadratic factor of an extremal quartic splits into two explicit linear factors. -/
private lemma extremalQuadraticFactorization (u : ℂ) (t : ℝ) (ht : t ^ 2 = 2) :
    (X - C (u * (-1 / 3 + (2 * (t : ℂ) / 3) * Complex.I))) *
      (X - C (u * (-1 / 3 - (2 * (t : ℂ) / 3) * Complex.I))) =
        (X : ℂ[X]) ^ 2 + C ((2 : ℂ) / 3 * u) * X + C (u ^ 2) := by
  -- The two roots have sum -2u/3 and product u².
  have hq : ((t : ℂ) * Complex.I) ^ 2 = -2 := by
    rw [mul_pow, Complex.I_sq, ← Complex.ofReal_pow, ht]
    norm_num
  apply Polynomial.funext
  intro z
  simp only [eval_mul, eval_sub, eval_X, eval_C, eval_add, eval_pow]
  linear_combination -(4 * u ^ 2 / 9) * hq

/-- The affine parameters recovered from a sharp normalized quartic identify
its three distinct translated extremal roots. -/
private lemma sharpAffineRootIdentities (a d : ℂ) (t : ℝ) (ht : t ^ 2 = 2) :
    let b := a + d * (5 - (t : ℂ) * Complex.I) / 6
    let u := d * (1 + (t : ℂ) * Complex.I) / 2
    b + u = a + d * ((4 + (t : ℂ) * Complex.I) / 3) ∧
    b + u * (-1 / 3 + (2 * (t : ℂ) / 3) * Complex.I) = a ∧
    b + u * (-1 / 3 - (2 * (t : ℂ) / 3) * Complex.I) =
      a + d * ((4 - 2 * (t : ℂ) * Complex.I) / 3) := by
  -- These identities reverse the source normalization without choosing root orderings.
  have hq : ((t : ℂ) * Complex.I) ^ 2 = -2 := by
    rw [mul_pow, Complex.I_sq, ← Complex.ofReal_pow, ht]
    norm_num
  dsimp
  constructor
  · ring
  · constructor
    · linear_combination (d / 3) * hq
    · linear_combination -(d / 3) * hq

/-- At sharp scale, the recovered extremal rotation parameter has norm one. -/
private lemma sharpAffineUnitNorm (d : ℂ) (t : ℝ) (ht : t ^ 2 = 2)
    (hd : ‖d‖ = 2 / Real.sqrt 3) : ‖d * (1 + (t : ℂ) * Complex.I) / 2‖ = 1 := by
  -- Squared norms separate the radical scale from the signed radical parameter.
  have hsq : ‖1 + (t : ℂ) * Complex.I‖ ^ 2 = 3 := by
    simp only [Complex.sq_norm, Complex.normSq_apply, Complex.add_re, Complex.add_im,
      Complex.mul_re, Complex.mul_im, Complex.one_re, Complex.one_im,
      Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im]
    nlinarith only [ht]
  have hthree : (Real.sqrt 3) ^ 2 = 3 := Real.sq_sqrt (zero_le_three)
  have hd2 : ‖d‖ ^ 2 = 4 / 3 := by
    rw [hd, div_pow, hthree]
    norm_num
  have hnormsq : ‖d * (1 + (t : ℂ) * Complex.I) / 2‖ ^ 2 = 1 := by
    rw [norm_div, norm_mul, div_pow, mul_pow, hd2, hsq]
    norm_num
  nlinarith only [hnormsq, norm_nonneg (d * (1 + (t : ℂ) * Complex.I) / 2)]

/-- A sharp normalized quartic whose roots lie in the unit disk has the
untranslated unit-parameter extremal form. -/
private lemma sharpAffineQuarticUnitForm (f : ℂ[X]) (c a d : ℂ) (hc : c ≠ 0)
    (hdist : ‖d‖ = 2 / Real.sqrt 3)
    (hroots : f.rootSet ℂ ⊆ Metric.closedBall (0 : ℂ) 1)
    (t : ℝ) (ht : t ^ 2 = 2)
    (hf : f = C c * (X - C a) * (X - C (a + d * ((4 + (t : ℂ) * Complex.I) / 3))) *
      (X - C (a + d * ((4 + (t : ℂ) * Complex.I) / 3))) *
      (X - C (a + d * ((4 - 2 * (t : ℂ) * Complex.I) / 3)))) :
    ∃ u : ℂ, ‖u‖ = 1 ∧
      f = C c * (X - C u) ^ 2 * (X ^ 2 + C ((2 : ℂ) / 3 * u) * X + C (u ^ 2)) := by
  -- Recover the translated circle and use the weighted variance to remove its center.
  let b := a + d * (5 - (t : ℂ) * Complex.I) / 6
  let u := d * (1 + (t : ℂ) * Complex.I) / 2
  have hu := sharpAffineUnitNorm d t ht hdist
  have heqs : b + u = a + d * ((4 + (t : ℂ) * Complex.I) / 3) ∧
      b + u * (-1 / 3 + (2 * (t : ℂ) / 3) * Complex.I) = a ∧
      b + u * (-1 / 3 - (2 * (t : ℂ) / 3) * Complex.I) =
        a + d * ((4 - 2 * (t : ℂ) * Complex.I) / 3) :=
    sharpAffineRootIdentities a d t ht
  obtain ⟨heq₀, heq₁, heq₂⟩ := heqs
  have hset : f.rootSet ℂ =
      {a, b + u, b + u, b + u * (-1 / 3 - (2 * (t : ℂ) / 3) * Complex.I)} := by
    rw [hf, rootSetFourFactors _ _ _ _ _ hc, heq₀, heq₂]
  have hnorm (z : ℂ)
      (hz : z ∈ ({a, b + u, b + u, b + u * (-1 / 3 - (2 * (t : ℂ) / 3) * Complex.I)} : Set ℂ)) :
      ‖z‖ ≤ 1 := by
    rw [← hset] at hz
    simpa only [Metric.mem_closedBall, dist_zero_right] using hroots hz
  have h₀ : ‖b + u‖ ≤ 1 := by
    apply hnorm
    simp
  have h₁ : ‖b + u * (-1 / 3 + (2 * (t : ℂ) / 3) * Complex.I)‖ ≤ 1 := by
    rw [heq₁]
    exact hnorm a (Set.mem_insert _ _)
  have h₂ : ‖b + u * (-1 / 3 - (2 * (t : ℂ) / 3) * Complex.I)‖ ≤ 1 := by
    apply hnorm
    simp
  have hb : b = 0 := translatedExtremalRootsCenterZero b u t hu ht h₀ h₁ h₂
  have ha : a = u * (-1 / 3 + (2 * (t : ℂ) / 3) * Complex.I) := by
    simpa only [hb, zero_add] using heq₁.symm
  have hA : a + d * ((4 + (t : ℂ) * Complex.I) / 3) = u := by
    simpa only [hb, zero_add] using heq₀.symm
  have hB : a + d * ((4 - 2 * (t : ℂ) * Complex.I) / 3) =
      u * (-1 / 3 - (2 * (t : ℂ) / 3) * Complex.I) := by
    simpa only [hb, zero_add] using heq₂.symm
  refine ⟨u, hu, ?_⟩
  rw [hf, hA, hB, ha, ← extremalQuadraticFactorization u t ht]
  ring

/-- A quartic with a root at the sharp distance from every second-derivative
root belongs to the unit-parameter extremal family. -/
private lemma sharpQuarticUnitForm (f : ℂ[X]) (hdegree : f.natDegree = 4)
    (hroots : f.rootSet ℂ ⊆ Metric.closedBall (0 : ℂ) 1)
    (a : ℂ) (ha : a ∈ f.rootSet ℂ)
    (hlower : ∀ ζ ∈ (derivative (derivative f)).rootSet ℂ, 2 / Real.sqrt 3 ≤ dist a ζ) :
    ∃ c u : ℂ, c ≠ 0 ∧ ‖u‖ = 1 ∧
      f = C c * (X - C u) ^ 2 * (X ^ 2 + C ((2 : ℂ) / 3 * u) * X + C (u ^ 2)) := by
  -- Choose a nearest derivative root, using the same compactness as in the bound proof.
  have hdegreeSecond : (derivative (derivative f)).natDegree = 2 := by
    rw [natDegree_derivative, natDegree_derivative, hdegree]
  have hposSecond : 0 < (derivative (derivative f)).natDegree := by omega
  have hnonemptySecond := rootSetNonemptyOfNatDegreePos _ hposSecond
  have hcompactSecond := ((derivative (derivative f)).rootSet_finite ℂ).isCompact
  obtain ⟨ζ, hζ, hdist⟩ := hcompactSecond.exists_infDist_eq_dist hnonemptySecond a
  have hnear (η : ℂ) (hη : η ∈ (derivative (derivative f)).rootSet ℂ) :
      ‖ζ - a‖ ≤ ‖η - a‖ := by
    have hb : Metric.infDist a ((derivative (derivative f)).rootSet ℂ) ≤ dist a η :=
      Metric.infDist_le_dist_of_mem hη
    simpa only [hdist, dist_eq_norm, norm_sub_rev] using hb
  have hsqrtpos : 0 < Real.sqrt 3 := Real.sqrt_pos.mpr zero_lt_three
  have hpositive : 0 < 2 / Real.sqrt 3 := div_pos zero_lt_two hsqrtpos
  have hnlow : 2 / Real.sqrt 3 ≤ ‖ζ - a‖ := by
    simpa only [dist_eq_norm, norm_sub_rev] using hlower ζ hζ
  have hd : ζ - a ≠ 0 := norm_pos_iff.mp (hpositive.trans_le hnlow)
  have hne : ζ ≠ a := sub_ne_zero.mp hd
  obtain ⟨c, lam, r, s, v, hc, hnorm, hsum, hpair, hfactor⟩ :=
    quarticNearestDerivativeRootData f hdegree a ζ ha hζ hne hnear
  have hset : f.rootSet ℂ = {a, a + (ζ - a) * r, a + (ζ - a) * s, a + (ζ - a) * v} := by
    rw [hfactor, rootSetFourFactors _ _ _ _ _ hc]
  have hunit (z : ℂ) (hz : z ∈ ({a, a + (ζ - a) * r, a + (ζ - a) * s, a + (ζ - a) * v} : Set ℂ)) :
      ‖z‖ ≤ 1 := by
    rw [← hset] at hz
    simpa only [Metric.mem_closedBall, dist_zero_right] using hroots hz
  have h₀ : ‖a‖ ≤ 1 := hunit a (Set.mem_insert _ _)
  have h₁ : ‖a + (ζ - a) * r‖ ≤ 1 := by
    apply hunit
    simp
  have h₂ : ‖a + (ζ - a) * s‖ ≤ 1 := by
    apply hunit
    simp
  have h₃ : ‖a + (ζ - a) * v‖ ≤ 1 := by
    apply hunit
    simp
  -- Squeeze the normalized radius and the nearest-root distance simultaneously.
  have hradius := normalizedEnclosingRadiusLe a (ζ - a) r s v hd h₀ h₁ h₂ h₃
  have hgeom := Complex.enclosingRadius_ge_sqrt_three_div_two lam r s v hnorm hsum hpair
  have hproduct := (le_div_iff₀ (norm_pos_iff.mpr hd)).mp (hgeom.trans hradius)
  have hnupper : ‖ζ - a‖ ≤ 2 / Real.sqrt 3 := by
    apply (le_div_iff₀ hsqrtpos).mpr
    nlinarith only [hproduct]
  have hnormeq : ‖ζ - a‖ = 2 / Real.sqrt 3 := le_antisymm hnupper hnlow
  have hrecip : 1 / (2 / Real.sqrt 3) = Real.sqrt 3 / 2 := by
    rw [one_div_div]
  rw [hnormeq, hrecip] at hradius
  have hradiuseq := le_antisymm hradius hgeom
  obtain ⟨hlam, hprod⟩ :=
    (Complex.enclosingRadius_eq_sqrt_three_div_two_iff lam r s v hnorm hsum hpair).mp hradiuseq
  have hsumSharp : r + s + v = 4 := by
    rw [hlam] at hsum
    linear_combination hsum
  have hpairSharp : r * s + r * v + s * v = 6 := by simpa only [hlam, mul_one] using hpair
  -- A signed radical handles the conjugate equality cases uniformly.
  have hsign : ∃ t : ℝ, t ^ 2 = 2 ∧ r * s * v = (88 + 4 * (t : ℂ) * Complex.I) / 27 := by
    rcases hprod with hplus | hminus
    · exact ⟨Real.sqrt 2, Real.sq_sqrt zero_le_two, hplus⟩
    · have ht : (-Real.sqrt 2) ^ 2 = 2 := by
        rw [neg_sq, Real.sq_sqrt zero_le_two]
      refine ⟨-Real.sqrt 2, ht, ?_⟩
      rw [hminus]
      push_cast
      ring
  obtain ⟨t, ht, hprodSharp⟩ := hsign
  have hnormalized := sharpNormalizedQuarticFactorization t ht r s v hsumSharp hpairSharp hprodSharp
  have hnormalized' : X * (X - C r) * (X - C s) * (X - C v) =
      (X : ℂ[X]) * (X - C ((4 + (t : ℂ) * Complex.I) / 3)) *
        (X - C ((4 + (t : ℂ) * Complex.I) / 3)) *
        (X - C ((4 - 2 * (t : ℂ) * Complex.I) / 3)) := by
    simpa only [pow_two, mul_assoc] using hnormalized
  have hfSharp := hfactor.trans (affineFourFactorsCongr c a (ζ - a) r s v _ _ _ hd hnormalized')
  obtain ⟨u, hu, hform⟩ := sharpAffineQuarticUnitForm f c a (ζ - a) hc hnormeq hroots t ht hfSharp
  exact ⟨c, u, hc, hu, hform⟩

/-- The second derivative of an extremal quartic factors as `C (12 * c) * (X - C (u / 3))²`. -/
private lemma extremalQuarticSecondDerivative (c u : ℂ) :
    derivative (derivative (C c * (X - C u) ^ 2 * (X ^ 2 + C ((2 : ℂ) / 3 * u) * X + C (u ^ 2)))) =
      C (12 * c) * (X - C (u / 3)) ^ 2 := by
  -- Differentiate before evaluation, leaving only a scalar quadratic identity.
  apply Polynomial.funext
  intro z
  simp [derivative_mul, derivative_pow, derivative_sub, derivative_add]
  ring

/-- A quadratic root of the extremal family is at the sharp distance from u/3. -/
private lemma extremalQuadraticRootDistance (u : ℂ) (hu : ‖u‖ = 1) :
    dist (u * (-1 / 3 + (2 * (Real.sqrt 2 : ℂ) / 3) * Complex.I)) (u / 3) = 2 / Real.sqrt 3 := by
  -- Square the distance; its unit rotation factor does not change the norm.
  have hcoord : u * (-1 / 3 + (2 * (Real.sqrt 2 : ℂ) / 3) * Complex.I) - u / 3 =
      u * (-2 / 3 + (2 * (Real.sqrt 2 : ℂ) / 3) * Complex.I) := by ring
  have hsq : ‖(-2 / 3 + (2 * (Real.sqrt 2 : ℂ) / 3) * Complex.I)‖ ^ 2 = 4 / 3 := by
    simp only [Complex.sq_norm, Complex.normSq_apply, Complex.add_re, Complex.add_im,
      Complex.mul_re, Complex.mul_im, Complex.div_ofNat_re, Complex.div_ofNat_im,
      Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im,
      Complex.neg_re, Complex.neg_im, Complex.re_ofNat, Complex.im_ofNat]
    norm_num
    nlinarith only [Real.sq_sqrt zero_le_two]
  have hsharp : (2 / Real.sqrt 3) ^ 2 = (4 / 3 : ℝ) := by
    rw [div_pow, Real.sq_sqrt zero_le_three]
    norm_num
  rw [dist_eq_norm, hcoord, norm_mul, hu, one_mul]
  have hpos : 0 ≤ 2 / Real.sqrt 3 :=
    le_of_lt (div_pos zero_lt_two (Real.sqrt_pos.mpr zero_lt_three))
  nlinarith only [hsq, hsharp, hpos,
    norm_nonneg (-2 / 3 + (2 * (Real.sqrt 2 : ℂ) / 3) * Complex.I)]

/-- The directed root distance of an extremal quartic is at least the sharp constant. -/
private lemma extremalQuarticRootExcessGe (c u : ℂ) (hc : c ≠ 0) (hu : ‖u‖ = 1) :
    2 / Real.sqrt 3 ≤ Metric.excess
      ((C c * (X - C u) ^ 2 * (X ^ 2 + C ((2 : ℂ) / 3 * u) * X + C (u ^ 2))).rootSet ℂ)
      ((derivative (derivative
        (C c * (X - C u) ^ 2 * (X ^ 2 + C ((2 : ℂ) / 3 * u) * X + C (u ^ 2))))).rootSet ℂ) := by
  -- An explicit quadratic root supplies a value below the supremum defining excess.
  let p := C c * (X - C u) ^ 2 * (X ^ 2 + C ((2 : ℂ) / 3 * u) * X + C (u ^ 2))
  let z := u * (-1 / 3 + (2 * (Real.sqrt 2 : ℂ) / 3) * Complex.I)
  have hrad : (Real.sqrt 2) ^ 2 = 2 := Real.sq_sqrt zero_le_two
  have hfactor : p = C c * (X - C u) * (X - C u) *
      (X - C z) * (X - C (u * (-1 / 3 - (2 * (Real.sqrt 2 : ℂ) / 3) * Complex.I))) := by
    dsimp [p, z]
    rw [← extremalQuadraticFactorization u (Real.sqrt 2) hrad]
    ring
  have hset : p.rootSet ℂ = {u, u, z, u * (-1 / 3 - (2 * (Real.sqrt 2 : ℂ) / 3) * Complex.I)} := by
    rw [hfactor, rootSetFourFactors _ _ _ _ _ hc]
  have hz : z ∈ p.rootSet ℂ := by
    rw [hset]
    simp
  have hsecond : (derivative (derivative p)).rootSet ℂ = {u / 3} := by
    have htwelve : (12 : ℂ) ≠ 0 := by norm_num
    have hcoeff : (12 : ℂ) * c ≠ 0 := mul_ne_zero htwelve hc
    have hpne : C ((12 : ℂ) * c) * (X - C (u / 3)) ^ 2 ≠ 0 :=
      mul_ne_zero (C_ne_zero.mpr hcoeff) (pow_ne_zero 2 (X_sub_C_ne_zero (u / 3)))
    dsimp [p]
    rw [extremalQuarticSecondDerivative]
    ext w
    rw [mem_rootSet_of_ne hpne, coe_aeval_eq_eval]
    simp [hcoeff, sub_eq_zero]
  have hdist : Metric.infDist z ((derivative (derivative p)).rootSet ℂ) = 2 / Real.sqrt 3 := by
    rw [hsecond, Metric.infDist_singleton]
    exact extremalQuadraticRootDistance u hu
  rw [← hdist]
  exact le_csSup ((p.rootSet_finite ℂ).image _).bddAbove (Set.mem_image_of_mem _ hz)

/-- Doubling the imaginary phase squares its complex exponential. -/
private lemma expDoublePhase (θ : ℝ) :
    Complex.exp (2 * Complex.I * (θ : ℂ)) = (Complex.exp (Complex.I * (θ : ℂ))) ^ 2 := by
  -- Normalize the exponent to a sum and use the exponential addition law.
  have hexp : 2 * Complex.I * (θ : ℂ) = Complex.I * (θ : ℂ) + Complex.I * (θ : ℂ) := by ring
  rw [hexp, Complex.exp_add, pow_two]

/-- **Theorem B (§2.2), equality.**
A complex quartic with all zeros in the closed unit disk attains directed distance
`2 / Real.sqrt 3` to the zeros of its second ordinary derivative exactly when it is a
nonzero scalar multiple of a rotation of `(X - 1) ^ 2 * (X ^ 2 + C (2 / 3) * X + 1)`. -/
theorem rootExcess_eq_two_div_sqrt_three_iff (f : ℂ[X]) (hdegree : f.natDegree = 4)
    (hroots : f.rootSet ℂ ⊆ Metric.closedBall (0 : ℂ) 1) :
    Metric.excess (f.rootSet ℂ) ((derivative (derivative f)).rootSet ℂ) =
      2 / Real.sqrt 3 ↔
    ∃ (c : ℂ) (θ : ℝ), c ≠ 0 ∧
      f = C c * (X - C (Complex.exp (Complex.I * (θ : ℂ)))) ^ 2 *
        (X ^ 2 + C (((2 : ℂ) / 3) * Complex.exp (Complex.I * (θ : ℂ))) * X +
          C (Complex.exp (2 * Complex.I * (θ : ℂ)))) := by
  constructor
  · intro hequality
    -- Compactness supplies a root realizing the maximum nearest-root distance.
    have hpos : 0 < f.natDegree := by omega
    have hnonempty := rootSetNonemptyOfNatDegreePos f hpos
    obtain ⟨a, ha, hmax⟩ := Metric.excess_exists_max _ _ (f.rootSet_finite ℂ).isCompact hnonempty
    have hlower (ζ : ℂ) (hζ : ζ ∈ (derivative (derivative f)).rootSet ℂ) :
        2 / Real.sqrt 3 ≤ dist a ζ := by
      rw [← hequality, hmax]
      exact Metric.infDist_le_dist_of_mem hζ
    obtain ⟨c, u, hc, hu, hform⟩ := sharpQuarticUnitForm f hdegree hroots a ha hlower
    -- Convert the unit parameter to an angle only after establishing polynomial rigidity.
    have hexp : Complex.exp (Complex.I * (u.arg : ℂ)) = u := by
      have hpolar := Complex.norm_mul_exp_arg_mul_I u
      rw [hu, Complex.ofReal_one, one_mul] at hpolar
      simpa only [mul_comm] using hpolar
    refine ⟨c, u.arg, hc, ?_⟩
    simpa only [expDoublePhase, hexp] using hform
  · rintro ⟨c, θ, hc, hform⟩
    -- The general bound and the explicit quadratic-root witness give equality.
    apply le_antisymm (rootExcess_le_two_div_sqrt_three f hdegree hroots)
    have hu : ‖Complex.exp (Complex.I * (θ : ℂ))‖ = 1 := by
      rw [Complex.norm_exp]
      simp
    rw [hform, expDoublePhase]
    exact extremalQuarticRootExcessGe c _ hc hu

end Polynomial
