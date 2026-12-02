/-
Authors: Chengliang Tan
Released under Apache 2.0 license as described in the file LICENSE.
Formalization tool: Quokka.
-/
module

public import HigherDerivativeSendov_2026.ReasLib.Topology.MetricSpace.Excess
public import Mathlib.Algebra.Polynomial.Derivative
public import Mathlib.Algebra.Polynomial.Roots
public import Mathlib.Analysis.Complex.Norm
public import Mathlib.Analysis.Complex.Polynomial.Basic
public import Mathlib.Algebra.Order.BigOperators.Group.Multiset

@[expose] public section

noncomputable section

namespace Polynomial

/-- The explicit extremal family `(X - 1) * (X + 1) ^ s`. -/
def sharpnessPolynomial (s : ℕ) : ℂ[X] :=
  (X - 1) * (X + 1) ^ s

/-- Evaluation of the explicit sharpness polynomial. -/
theorem sharpnessPolynomial_eval (s : ℕ) (z : ℂ) :
    (sharpnessPolynomial s).eval z = (z - 1) * (z + 1) ^ s := by
  -- Evaluation respects both linear factors and powers.
  simp [sharpnessPolynomial]

/-- The sharpness polynomial is nonzero for every natural exponent. -/
theorem sharpnessPolynomial_ne_zero (s : ℕ) :
    sharpnessPolynomial s ≠ 0 := by
  -- Neither linear factor vanishes as a polynomial.
  exact mul_ne_zero (X_sub_C_ne_zero (1 : ℂ))
    (pow_ne_zero s (X_add_C_ne_zero (1 : ℂ)))

/-- The distinct roots of the sharpness polynomial are `1` and `-1` for positive `s`. -/
theorem sharpnessPolynomial_rootSet (s : ℕ) (hs : 0 < s) :
    (sharpnessPolynomial s).rootSet ℂ = {1, -1} := by
  -- For positive exponent the product vanishes exactly at its two endpoints.
  ext z
  simp only [mem_rootSet_of_ne (sharpnessPolynomial_ne_zero s), coe_aeval_eq_eval,
    sharpnessPolynomial_eval, mul_eq_zero, pow_eq_zero_iff hs.ne', sub_eq_zero,
    add_eq_zero_iff_eq_neg, Set.mem_insert_iff, Set.mem_singleton_iff]

/-- The polynomial `(X - 1) * (X + 1) ^ s` has degree `s + 1` for positive `s`. -/
theorem sharpnessPolynomial_natDegree (s : ℕ) (hs : 0 < s) :
    (sharpnessPolynomial s).natDegree = s + 1 := by
  -- The degrees of the nonzero linear factors add, counting multiplicity.
  have hdegree := natDegree_mul (X_sub_C_ne_zero (1 : ℂ))
    (pow_ne_zero s (X_add_C_ne_zero (1 : ℂ)))
  rw [natDegree_pow, natDegree_X_sub_C, natDegree_X_add_C, Nat.mul_one,
    Nat.add_comm] at hdegree
  simpa only [C_1, sharpnessPolynomial] using hdegree

/-- All roots of `(X - 1) * (X + 1) ^ s` lie in the closed unit disk for positive `s`. -/
theorem sharpnessPolynomial_rootSet_subset (s : ℕ) (hs : 0 < s) :
    (sharpnessPolynomial s).rootSet ℂ ⊆ Metric.closedBall (0 : ℂ) 1 := by
  -- Both endpoints have norm one.
  rw [sharpnessPolynomial_rootSet s hs]
  intro z hz
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hz
  rcases hz with rfl | rfl
  · simp [Metric.mem_closedBall, Complex.norm_def]
  · simp [Metric.mem_closedBall, Complex.norm_def]

/-- A linear factor times a shifted power is a difference of two shifted powers. -/
private lemma linearFactorMulShiftedPower (a b : ℂ) (s : ℕ) :
    (X - C a) * (X + C b) ^ s =
      (X + C b) ^ (s + 1) - C (a + b) * (X + C b) ^ s := by
  -- Separate the highest shifted power before differentiating.
  rw [pow_succ, C_add]
  ring

/-- The `s`-fold ordinary derivative of `(X - 1) * (X + 1) ^ s` is
`s! * ((s + 1) * X + s - 1)` for positive `s`. -/
theorem sharpnessPolynomial_iterate_derivative (s : ℕ) (hs : 0 < s) :
    derivative^[s] (sharpnessPolynomial s) =
      C (Nat.factorial s : ℂ) * (C ((s : ℂ) + 1) * X + C ((s : ℂ) - 1)) := by
  -- The two shifted powers differentiate to an affine term and a constant.
  have hfactorial : (s + 1).descFactorial s = (s + 1) * s.factorial := by
    simpa [Nat.descFactorial_self] using Nat.succ_descFactorial s s
  unfold sharpnessPolynomial
  rw [← C_1, linearFactorMulShiftedPower, iterate_derivative_sub,
    iterate_derivative_C_mul, iterate_derivative_X_add_pow,
    iterate_derivative_X_add_pow]
  simp only [hfactorial, Nat.descFactorial_self, Nat.add_sub_cancel_left,
    Nat.sub_self, pow_one, pow_zero, nsmul_eq_mul, Nat.cast_mul, Nat.cast_add,
    Nat.cast_one, C_add, C_sub, C_1, C_eq_natCast]
  ring

/-- A nonzero scalar multiple of an affine polynomial has its unique affine root. -/
private lemma scaledAffineRootSet (k a b : ℂ) (hk : k ≠ 0) (ha : a ≠ 0) :
    (C k * (C a * X + C b)).rootSet ℂ = {-b / a} := by
  -- The linear coefficient proves nonvanishing, so root membership is evaluation.
  have hpoly : C k * (C a * X + C b) ≠ 0 := by
    intro hzero
    have hcoeff := congrArg (fun p : ℂ[X] ↦ p.coeff 1) hzero
    simp only [coeff_C_mul, coeff_add, coeff_X, coeff_C, if_pos, one_ne_zero,
      if_false, mul_one, add_zero, coeff_zero] at hcoeff
    exact mul_ne_zero hk ha hcoeff
  ext z
  simp only [mem_rootSet_of_ne hpoly, coe_aeval_eq_eval, eval_mul, eval_C,
    eval_add, eval_X, mul_eq_zero, hk, false_or, Set.mem_singleton_iff]
  rw [eq_div_iff ha]
  rw [mul_comm z a, add_eq_zero_iff_eq_neg]

/-- The iterated derivative has the unique root `(1 - s) / (s + 1)`. -/
theorem sharpnessPolynomial_derivative_rootSet (s : ℕ) (hs : 0 < s) :
    (derivative^[s] (sharpnessPolynomial s)).rootSet ℂ =
      {((1 : ℂ) - (s : ℂ)) / ((s : ℂ) + 1)} := by
  -- The factorial and the slope are nonzero, leaving exactly one root.
  have hfactorial : (s.factorial : ℂ) ≠ 0 := by
    exact_mod_cast Nat.factorial_ne_zero s
  have hslope : (s : ℂ) + 1 ≠ 0 := by
    exact_mod_cast Nat.succ_ne_zero s
  rw [sharpnessPolynomial_iterate_derivative s hs,
    scaledAffineRootSet _ _ _ hfactorial hslope, neg_sub]

/-- For a real point in `[-1, 0]`, the farther endpoint of `{-1, 1}` is `1`. -/
private lemma maxEndpointDistOfReal (t : ℝ) (hleft : -1 ≤ t) (hright : t ≤ 0) :
    max (dist (1 : ℂ) (t : ℂ)) (dist (-1 : ℂ) (t : ℂ)) = 1 - t := by
  -- Reduce complex distances to real absolute values, then compare endpoints.
  have hpos : 0 ≤ 1 - t := by linarith
  have hneg : -1 - t ≤ 0 := by linarith
  have hmax : -(-1 - t) ≤ 1 - t := by linarith
  rw [dist_eq_norm, dist_eq_norm, ← Complex.ofReal_one, ← Complex.ofReal_neg,
    ← Complex.ofReal_sub, ← Complex.ofReal_sub, Complex.norm_real, Complex.norm_real,
    Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg hpos, abs_of_nonpos hneg]
  exact max_eq_left hmax

/-- The directed distance from the roots of `(X - 1) * (X + 1) ^ s` to the roots
of its `s`-fold ordinary derivative is `2 * s / (s + 1)` for positive `s`. -/
theorem sharpnessPolynomial_excess (s : ℕ) (hs : 0 < s) :
    Metric.excess ((sharpnessPolynomial s).rootSet ℂ)
      ((derivative^[s] (sharpnessPolynomial s)).rootSet ℂ) =
        2 * (s : ℝ) / ((s : ℝ) + 1) := by
  -- The sole derivative root lies on the real segment from -1 to 0.
  have hsreal : 1 ≤ (s : ℝ) := by exact_mod_cast hs
  have hdenom : 0 < (s : ℝ) + 1 := by positivity
  have hleft : -1 ≤ (1 - (s : ℝ)) / ((s : ℝ) + 1) := by
    rw [le_div_iff₀ hdenom]
    linarith
  have hright : (1 - (s : ℝ)) / ((s : ℝ) + 1) ≤ 0 := by
    exact div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hsreal) hdenom.le
  have hroot : ((1 : ℂ) - (s : ℂ)) / ((s : ℂ) + 1) =
      (((1 - (s : ℝ)) / ((s : ℝ) + 1) : ℝ) : ℂ) := by
    simp only [Complex.ofReal_div, Complex.ofReal_sub, Complex.ofReal_add,
      Complex.ofReal_one, Complex.ofReal_natCast]
  rw [sharpnessPolynomial_rootSet s hs, sharpnessPolynomial_derivative_rootSet s hs,
    Metric.excess_pair_singleton, hroot, maxEndpointDistOfReal _ hleft hright]
  -- The distance from 1 is precisely the advertised rational constant.
  field_simp
  ring

/-- At derivative order `1`, the derivative of the example has root set `{0}`. -/
theorem sharpnessPolynomial_derivative_rootSet_one :
    (derivative (sharpnessPolynomial 1)).rootSet ℂ = {0} := by
  -- Specialize the unique-root formula to the ordinary derivative.
  simpa using sharpnessPolynomial_derivative_rootSet 1 Nat.zero_lt_one

/-- At derivative order `1`, the explicit example attains directed distance `1`. -/
theorem sharpnessPolynomial_excess_one :
    Metric.excess ((sharpnessPolynomial 1).rootSet ℂ)
      ((derivative (sharpnessPolynomial 1)).rootSet ℂ) = 1 := by
  -- The same family also realizes equality at derivative order one.
  have hexcess := sharpnessPolynomial_excess 1 Nat.zero_lt_one
  norm_num at hexcess
  exact hexcess

/-- Any bound on directed distance from polynomial roots in the closed unit disk
to roots of the `s`-fold ordinary derivative, uniform over all degrees greater than the positive
order `s`, is at least `2 * s / (s + 1)`. -/
theorem sharpnessConstant_le (s : ℕ) (hs : 0 < s) (c : ℝ)
    (hbound : ∀ p : ℂ[X], s < p.natDegree →
      p.rootSet ℂ ⊆ Metric.closedBall (0 : ℂ) 1 →
      Metric.excess (p.rootSet ℂ) ((derivative^[s] p).rootSet ℂ) ≤ c) :
    2 * (s : ℝ) / ((s : ℝ) + 1) ≤ c := by
  -- Insert the extremal family into the proposed degree-uniform bound.
  have hdegree : s < (sharpnessPolynomial s).natDegree := by
    rw [sharpnessPolynomial_natDegree s hs]
    exact Nat.lt_succ_self s
  simpa only [sharpnessPolynomial_excess s hs] using
    hbound (sharpnessPolynomial s) hdegree (sharpnessPolynomial_rootSet_subset s hs)

/-- The final nonconstant derivative vanishes at the multiplicity-weighted root mean. -/
private lemma iterateDerivativeRootSetMean (s : ℕ) (p : ℂ[X])
    (hdegree : p.natDegree = s + 1) :
    (derivative^[s] p).rootSet ℂ = {p.roots.sum / ((s : ℂ) + 1)} := by
  -- Only the two highest coefficients survive, and Vieta identifies their ratio.
  have hpos : 0 < p.natDegree := by omega
  have hp : p ≠ 0 := ne_zero_of_natDegree_gt hpos
  have hnext : p.coeff s = -p.leadingCoeff * p.roots.sum := by
    have h := (IsAlgClosed.splits p).nextCoeff_eq_neg_sum_roots_mul_leadingCoeff
    simpa only [nextCoeff_of_natDegree_pos hpos, hdegree, Nat.add_sub_cancel] using h
  have hfactorial : (s + 1).descFactorial s = (s + 1) * s.factorial := by
    simpa [Nat.descFactorial_self] using Nat.succ_descFactorial s s
  have hsmall : (derivative^[s] p).natDegree ≤ 1 := by
    simpa only [hdegree, Nat.add_sub_cancel_left] using natDegree_iterate_derivative p s
  have hlead : p.coeff (s + 1) = p.leadingCoeff := by
    rw [← hdegree, coeff_natDegree]
  have haffine : derivative^[s] p =
      C ((s.factorial : ℂ) * p.leadingCoeff) *
        (C ((s : ℂ) + 1) * X + C (-p.roots.sum)) := by
    rw [eq_X_add_C_of_natDegree_le_one hsmall, coeff_iterate_derivative,
      coeff_iterate_derivative]
    simp only [Nat.add_comm 1 s, Nat.zero_add, hfactorial, Nat.descFactorial_self,
      nsmul_eq_mul, Nat.cast_mul, Nat.cast_add, Nat.cast_one, hnext,
      hlead, C_mul, C_neg, C_add, C_1]
    ring
  have hfac : (s.factorial : ℂ) ≠ 0 := by
    exact_mod_cast Nat.factorial_ne_zero s
  have hslope : (s : ℂ) + 1 ≠ 0 := by
    exact_mod_cast Nat.succ_ne_zero s
  rw [haffine, scaledAffineRootSet _ _ _ (mul_ne_zero hfac (leadingCoeff_ne_zero.mpr hp))
    hslope, neg_neg]

/-- Two points of the closed unit disk are at distance two exactly at antipodal endpoints. -/
private lemma unitDiskDistance_eq_two_iff (a b : ℂ) (ha : ‖a‖ ≤ 1) (hb : ‖b‖ ≤ 1) :
    ‖a - b‖ = 2 ↔ ‖a‖ = 1 ∧ b = -a := by
  -- Saturation of the diameter bound forces unit norms and a zero antipodal sum.
  constructor
  · intro h
    have htriangle := norm_sub_le a b
    have hna : ‖a‖ = 1 := by linarith
    have hnb : ‖b‖ = 1 := by linarith
    have hsq : Complex.normSq (a - b) = 4 := by
      rw [← Complex.sq_norm, h]
      norm_num
    have hsum : Complex.normSq (a + b) = 0 := by
      rw [Complex.normSq_sub, ← Complex.sq_norm, ← Complex.sq_norm, hna, hnb] at hsq
      rw [Complex.normSq_add, ← Complex.sq_norm, ← Complex.sq_norm, hna, hnb]
      linarith
    exact ⟨hna, eq_neg_of_add_eq_zero_right (Complex.normSq_eq_zero.mp hsum)⟩
  · rintro ⟨hna, rfl⟩
    rw [sub_neg_eq_add, ← two_mul, norm_mul, Complex.norm_two, hna, mul_one]

/-- A maximal displacement sum in the unit disk forces all summands to the antipode. -/
private lemma normDisplacementSum_eq_twiceCard_iff (a : ℂ) (L : Multiset ℂ)
    (hcard : 0 < L.card) (ha : ‖a‖ ≤ 1) (hL : ∀ b ∈ L, ‖b‖ ≤ 1) :
    ‖(L.map (fun b ↦ a - b)).sum‖ = 2 * (L.card : ℝ) ↔
      ‖a‖ = 1 ∧ L = Multiset.replicate L.card (-a) := by
  -- Equality in the aggregate bound makes each individual diameter bound an equality.
  have hbound (b : ℂ) (hb : b ∈ L) : ‖a - b‖ ≤ (2 : ℝ) := by
    calc
      ‖a - b‖ ≤ ‖a‖ + ‖b‖ := norm_sub_le a b
      _ ≤ 1 + 1 := add_le_add ha (hL b hb)
      _ = 2 := one_add_one_eq_two
  constructor
  · intro heq
    have hnorm := norm_multiset_sum_le (L.map (fun b ↦ a - b))
    simp only [Multiset.map_map, Function.comp_def] at hnorm
    have heach (b : ℂ) (hb : b ∈ L) : ‖a - b‖ = (2 : ℝ) := by
      by_contra hne
      have hlt : (L.map (fun b ↦ ‖a - b‖)).sum < (L.map (fun _ ↦ (2 : ℝ))).sum :=
        Multiset.sum_lt_sum hbound ⟨b, hb, lt_of_le_of_ne (hbound b hb) hne⟩
      simp only [Multiset.map_const', Multiset.sum_replicate, nsmul_eq_mul] at hlt
      rw [heq] at hnorm
      linarith
    obtain ⟨b, hb⟩ := Multiset.card_pos_iff_exists_mem.mp hcard
    refine ⟨((unitDiskDistance_eq_two_iff a b ha (hL b hb)).mp (heach b hb)).1, ?_⟩
    exact Multiset.eq_replicate_card.mpr
      (fun b hb ↦ ((unitDiskDistance_eq_two_iff a b ha (hL b hb)).mp (heach b hb)).2)
  · rintro ⟨hna, hrep⟩
    rw [hrep]
    simp only [Multiset.map_replicate, Multiset.sum_replicate, nsmul_eq_mul,
      norm_mul, Complex.norm_natCast,
      Multiset.card_replicate]
    have hneg : ‖-a‖ ≤ 1 := by simpa only [norm_neg] using ha
    rw [(unitDiskDistance_eq_two_iff a (-a) ha hneg).mpr ⟨hna, rfl⟩]
    ring

/-- Nonzero scalar multiples of the unit antipodal family attain the sharp excess. -/
private lemma antipodalPolynomialExcess (s : ℕ) (c a : ℂ) (hs : 0 < s)
    (hc : c ≠ 0) (ha : ‖a‖ = 1) :
    Metric.excess ((C c * (X - C a) * (X + C a) ^ s).rootSet ℂ)
      ((derivative^[s] (C c * (X - C a) * (X + C a) ^ s)).rootSet ℂ) =
        2 * (s : ℝ) / ((s : ℝ) + 1) := by
  -- Differentiate the shifted powers to locate the unique derivative root.
  have hp : C c * (X - C a) * (X + C a) ^ s ≠ 0 :=
    mul_ne_zero (mul_ne_zero (C_ne_zero.mpr hc) (X_sub_C_ne_zero a))
      (pow_ne_zero s (X_add_C_ne_zero a))
  have hset : (C c * (X - C a) * (X + C a) ^ s).rootSet ℂ = {a, -a} := by
    ext z
    simp only [mem_rootSet_of_ne hp, coe_aeval_eq_eval, eval_mul, eval_C, eval_sub,
      eval_X, eval_pow, eval_add, mul_eq_zero, hc, false_or,
      pow_eq_zero_iff hs.ne', sub_eq_zero, add_eq_zero_iff_eq_neg,
      Set.mem_insert_iff, Set.mem_singleton_iff]
  have hfactorial : (s + 1).descFactorial s = (s + 1) * s.factorial := by
    simpa [Nat.descFactorial_self] using Nat.succ_descFactorial s s
  have hderiv : derivative^[s] (C c * (X - C a) * (X + C a) ^ s) =
      C (c * (s.factorial : ℂ)) *
        (C ((s : ℂ) + 1) * X + C (((s : ℂ) - 1) * a)) := by
    rw [mul_assoc, iterate_derivative_C_mul, linearFactorMulShiftedPower,
      iterate_derivative_sub, iterate_derivative_C_mul,
      iterate_derivative_X_add_pow, iterate_derivative_X_add_pow]
    simp only [hfactorial, Nat.descFactorial_self, Nat.add_sub_cancel_left,
      Nat.sub_self, pow_one, pow_zero, nsmul_eq_mul, Nat.cast_mul, Nat.cast_add,
      Nat.cast_one, C_add, C_sub, C_mul, C_1, C_eq_natCast]
    ring
  have hfac : (s.factorial : ℂ) ≠ 0 := by
    exact_mod_cast Nat.factorial_ne_zero s
  have hslope : (s : ℂ) + 1 ≠ 0 := by
    exact_mod_cast Nat.succ_ne_zero s
  let t : ℝ := (1 - (s : ℝ)) / ((s : ℝ) + 1)
  have hroot : -(((s : ℂ) - 1) * a) / ((s : ℂ) + 1) = (t : ℂ) * a := by
    dsimp only [t]
    push_cast
    ring
  have hd (z : ℂ) : dist (z * a) ((t : ℂ) * a) = dist z (t : ℂ) := by
    rw [dist_eq_norm, ← sub_mul, norm_mul, ha, mul_one, dist_eq_norm]
  have hda : dist a ((t : ℂ) * a) = dist (1 : ℂ) (t : ℂ) := by
    simpa only [one_mul] using hd 1
  have hdna : dist (-a) ((t : ℂ) * a) = dist (-1 : ℂ) (t : ℂ) := by
    simpa only [neg_one_mul] using hd (-1)
  have hsreal : 1 ≤ (s : ℝ) := by exact_mod_cast hs
  have hdenom : 0 < (s : ℝ) + 1 := by positivity
  have hleft : -1 ≤ t := by
    dsimp only [t]
    rw [le_div_iff₀ hdenom]
    linarith
  have hright : t ≤ 0 :=
    div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hsreal) hdenom.le
  -- Unit multiplication preserves distances, reducing the maximum to the real endpoints.
  rw [hset, hderiv, scaledAffineRootSet _ _ _ (mul_ne_zero hc hfac) hslope,
    hroot, Metric.excess_pair_singleton, hda, hdna,
    maxEndpointDistOfReal t hleft hright]
  dsimp only [t]
  field_simp
  ring

-- Local instance justification (statement compatibility): the algebraic-closedness import
-- adds a normed-field instance; retain the original additive-group metric in this statement.
attribute [instance 2000] SeminormedAddCommGroup.toPseudoMetricSpace
  NormedAddCommGroup.toSeminormedAddCommGroup Complex.instNormedAddCommGroup in
/-- For a complex polynomial of degree `s + 1` with positive `s` and all roots in the
closed unit disk, the directed distance to the roots of its `s`-fold ordinary derivative
equals `2 * s / (s + 1)` exactly for nonzero scalar multiples of
`(X - C a) * (X + C a) ^ s` with `‖a‖ = 1`. -/
theorem rootExcess_eq_iff (s : ℕ) (p : ℂ[X]) (hs : 0 < s)
    (hdegree : p.natDegree = s + 1)
    (hroots : p.rootSet ℂ ⊆ Metric.closedBall (0 : ℂ) 1) :
    Metric.excess (p.rootSet ℂ) ((derivative^[s] p).rootSet ℂ) =
      2 * (s : ℝ) / ((s : ℝ) + 1) ↔
    ∃ c a : ℂ, c ≠ 0 ∧ ‖a‖ = 1 ∧
      p = C c * (X - C a) * (X + C a) ^ s := by
  classical
  -- The last derivative has one root, the mean of all roots counted with multiplicity.
  have hpos : 0 < p.natDegree := by omega
  have hp : p ≠ 0 := ne_zero_of_natDegree_gt hpos
  have hcard : p.roots.card = s + 1 := by
    rw [(IsAlgClosed.splits p).natDegree_eq_card_roots.symm, hdegree]
  have hmem (a : ℂ) : a ∈ p.rootSet ℂ ↔ a ∈ p.roots := by
    rw [mem_rootSet_of_ne hp, coe_aeval_eq_eval, mem_roots hp, IsRoot]
  constructor
  · intro heq
    have hrootpos : 0 < p.roots.card := by omega
    obtain ⟨b, hb⟩ := Multiset.card_pos_iff_exists_mem.mp hrootpos
    have hnonempty : (p.rootSet ℂ).Nonempty := ⟨b, (hmem b).mpr hb⟩
    obtain ⟨a, ha, hmax⟩ := Metric.excess_exists_max _
      ((derivative^[s] p).rootSet ℂ) (p.rootSet_finite ℂ).isCompact hnonempty
    rw [heq, iterateDerivativeRootSetMean s p hdegree, Metric.infDist_singleton,
      dist_eq_norm] at hmax
    have haroot := (hmem a).mp ha
    let L := p.roots.erase a
    have hcons : a ::ₘ L = p.roots := Multiset.cons_erase haroot
    have hLcard : L.card = s := by
      have h := congrArg Multiset.card hcons
      simp only [Multiset.card_cons, hcard] at h
      omega
    have hanorm : ‖a‖ ≤ 1 := by
      simpa only [Metric.mem_closedBall, dist_zero_right] using hroots ha
    have hLnorm (b : ℂ) (hb : b ∈ L) : ‖b‖ ≤ 1 := by
      have hbroot := Multiset.mem_of_mem_erase hb
      simpa only [Metric.mem_closedBall, dist_zero_right] using
        hroots ((hmem b).mpr hbroot)
    have hslope : (s : ℂ) + 1 ≠ 0 := by
      exact_mod_cast Nat.succ_ne_zero s
    have hsum : (L.map (fun b ↦ a - b)).sum =
        ((s : ℂ) + 1) * (a - p.roots.sum / ((s : ℂ) + 1)) := by
      have hrootsum := congrArg Multiset.sum hcons
      simp only [Multiset.sum_cons] at hrootsum
      rw [Multiset.sum_map_sub]
      simp only [Multiset.map_const', Multiset.sum_replicate, hLcard, nsmul_eq_mul,
        Multiset.map_id']
      rw [← hrootsum]
      field_simp
      ring
    have hnorm : ‖(L.map (fun b ↦ a - b)).sum‖ = 2 * (L.card : ℝ) := by
      rw [hsum, norm_mul, ← hmax, hLcard]
      have hcast : ‖(s : ℂ) + 1‖ = (s : ℝ) + 1 := by
        norm_cast
      rw [hcast]
      field_simp
    have hLpos : 0 < L.card := by omega
    obtain ⟨hunit, hrep⟩ :=
      (normDisplacementSum_eq_twiceCard_iff a L hLpos hanorm hLnorm).mp hnorm
    -- The extremal multiset reconstructs the entire polynomial, including its leading coefficient.
    refine ⟨p.leadingCoeff, a, leadingCoeff_ne_zero.mpr hp, hunit, ?_⟩
    calc
      p = C p.leadingCoeff * (p.roots.map (X - C ·)).prod :=
        (IsAlgClosed.splits p).eq_prod_roots
      _ = C p.leadingCoeff * (X - C a) * (X + C a) ^ s := by
        rw [← hcons, hrep, hLcard]
        simp only [Multiset.map_cons, Multiset.map_replicate, Multiset.prod_cons,
          Multiset.prod_replicate, C_neg, sub_neg_eq_add, mul_assoc]
  · rintro ⟨c, a, hc, ha, rfl⟩
    exact antipodalPolynomialExcess s c a hs hc ha

end Polynomial
