/-
Authors: Chengliang Tan
Released under Apache 2.0 license as described in the file LICENSE.
Formalization tool: Quokka.
-/
module

public import Mathlib.Algebra.Polynomial.Derivative
public import Mathlib.Algebra.Polynomial.Roots
public import Mathlib.Analysis.Complex.Norm
public import Mathlib.Analysis.Complex.Polynomial.GaussLucas
public import Mathlib.Analysis.SpecialFunctions.Complex.Arg
public import Mathlib.Analysis.Complex.RealDeriv
public import Mathlib.Analysis.Complex.ExponentialBounds
public import Mathlib.Analysis.Calculus.ParametricIntervalIntegral
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
public import Mathlib.Analysis.MeanInequalities
public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
public import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
public import Mathlib.Data.Multiset.Fintype
public import Mathlib.Tactic

@[expose] public section

namespace Polynomial

/-- The differential combination associated with a distinguished point and a natural weight. -/
private noncomputable def weightedDerivative (s : ℕ) (g : ℂ[X]) (a : ℂ) : ℂ[X] :=
  (X - C a) * derivative g + C (s : ℂ) * g

/-- Evaluation of the weighted differential combination is pointwise differentiation. -/
private lemma weightedDerivative_eval (s : ℕ) (g : ℂ[X]) (a z : ℂ) :
    (weightedDerivative s g a).eval z = (z - a) * g.derivative.eval z + s * g.eval z := by
  -- Evaluate the two polynomial summands separately.
  simp only [weightedDerivative, eval_add, eval_mul, eval_sub, eval_X, eval_C]

/-- The coefficient at the original degree is multiplied by the sum of degree and weight. -/
private lemma weightedDerivative_topCoeff (s : ℕ) (g : ℂ[X]) (a : ℂ)
    (hg : 0 < g.natDegree) :
    (weightedDerivative s g a).coeff g.natDegree =
      (g.natDegree + s : ℂ) * g.leadingCoeff := by
  -- The translated derivative contributes degree times the original leading coefficient.
  obtain ⟨n, hn⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hg)
  have hlt : g.natDegree < n + 1 + 1 := by omega
  have hzero : g.coeff (n + 1 + 1) = 0 := coeff_eq_zero_of_natDegree_lt hlt
  have hlead : g.coeff (n + 1) = g.leadingCoeff := by
    simpa only [hn] using (coeff_natDegree : g.coeff g.natDegree = g.leadingCoeff)
  simp only [weightedDerivative, sub_mul, coeff_add, coeff_sub, hn, coeff_X_mul,
    coeff_C_mul, coeff_derivative, hzero, zero_mul, mul_zero, sub_zero]
  rw [hlead]
  push_cast
  ring

/-- A positive-degree polynomial and its weighted differential combination have the same degree. -/
private lemma weightedDerivative_natDegree (s : ℕ) (g : ℂ[X]) (a : ℂ)
    (hg : 0 < g.natDegree) : (weightedDerivative s g a).natDegree = g.natDegree := by
  -- An upper degree bound and a nonvanishing top coefficient determine the degree.
  have hupper : (weightedDerivative s g a).natDegree ≤ g.natDegree := by
    refine natDegree_add_le_of_degree_le ?_ (natDegree_C_mul_le _ _)
    refine natDegree_mul_le.trans ?_
    rw [natDegree_X_sub_C]
    have hd := natDegree_derivative_le g
    omega
  have hsum : (g.natDegree + s : ℂ) ≠ 0 := by
    have hpos : 0 < g.natDegree + s := by omega
    exact_mod_cast (Nat.ne_of_gt hpos)
  have hgzero : g ≠ 0 := ne_zero_of_natDegree_gt hg
  refine natDegree_eq_of_le_of_coeff_ne_zero hupper ?_
  rw [weightedDerivative_topCoeff s g a hg]
  exact mul_ne_zero hsum (leadingCoeff_ne_zero.mpr hgzero)

/-- Weighted differentiation multiplies the leading coefficient by degree plus weight. -/
private lemma weightedDerivative_leadingCoeff (s : ℕ) (g : ℂ[X]) (a : ℂ)
    (hg : 0 < g.natDegree) :
    (weightedDerivative s g a).leadingCoeff = (g.natDegree + s : ℂ) * g.leadingCoeff := by
  -- The degree formula identifies the leading coefficient with the computed top coefficient.
  rw [leadingCoeff, weightedDerivative_natDegree s g a hg]
  exact weightedDerivative_topCoeff s g a hg

/-- Multiplying by a power of the distinguished linear factor converts weighted differentiation
into ordinary differentiation. -/
private lemma derivative_weightedPower (s : ℕ) (g : ℂ[X]) (a : ℂ) (hs : 0 < s) :
    derivative ((X - C a) ^ s * g) =
      (X - C a) ^ (s - 1) * weightedDerivative s g a := by
  -- Factor the product rule using the positive power of the linear factor.
  have hpow : (X - C a : ℂ[X]) ^ s = (X - C a) ^ (s - 1) * (X - C a) := by
    rw [← pow_succ, Nat.sub_add_cancel hs]
  rw [derivative_mul, derivative_X_sub_C_pow, weightedDerivative, hpow]
  ring

/-- Every zero of a weighted differential combination remains in the closed unit disk. -/
private lemma weightedDerivative_roots_subset (s : ℕ) (g : ℂ[X]) (a : ℂ)
    (hs : 0 < s) (hg : 0 < g.natDegree)
    (hroots : g.rootSet ℂ ⊆ Metric.closedBall (0 : ℂ) 1) (ha : ‖a‖ ≤ 1) :
    (weightedDerivative s g a).rootSet ℂ ⊆ Metric.closedBall (0 : ℂ) 1 := by
  -- Apply Gauss–Lucas to the polynomial with the distinguished zero repeated s times.
  let p := (X - C a) ^ s * g
  have hgzero : g ≠ 0 := ne_zero_of_natDegree_gt hg
  have hpdegree : 0 < p.degree := by
    rw [← natDegree_pos_iff_degree_pos, natDegree_mul
      (pow_ne_zero _ (X_sub_C_ne_zero a)) hgzero, natDegree_pow, natDegree_X_sub_C]
    omega
  have hproots : p.rootSet ℂ ⊆ Metric.closedBall (0 : ℂ) 1 := by
    intro z hz
    have heval := (mem_rootSet.mp hz).2
    simp only [p, coe_aeval_eq_eval, eval_mul, eval_pow, eval_sub, eval_X, eval_C,
      mul_eq_zero, pow_eq_zero_iff hs.ne', sub_eq_zero] at heval
    rcases heval with rfl | hz
    · simpa only [Metric.mem_closedBall, dist_zero_right] using ha
    · exact hroots (mem_rootSet.mpr ⟨hgzero, hz⟩)
  intro z hz
  have hzroot : (weightedDerivative s g a).eval z = 0 := by
    simpa only [coe_aeval_eq_eval] using (mem_rootSet.mp hz).2
  have hpderivzero : p.derivative ≠ 0 := derivative_ne_zero.mpr
    (Nat.ne_of_gt (natDegree_pos_iff_degree_pos.mpr hpdegree))
  have hzderiv : z ∈ p.derivative.rootSet ℂ := by
    refine mem_rootSet.mpr ⟨hpderivzero, ?_⟩
    rw [coe_aeval_eq_eval, derivative_weightedPower s g a hs, eval_mul,
      hzroot, mul_zero]
  exact (convexHull_min hproots (convex_closedBall (0 : ℂ) 1))
    (rootSet_derivative_subset_convexHull_rootSet hpdegree hzderiv)

/-- Weighted differentiation commutes with a change of scale in the variable and in the value. -/
private lemma weightedDerivative_covariant (s : ℕ) (g : ℂ[X]) (b c u w : ℂ) :
    (weightedDerivative s (C c * g.comp (C u * X)) b).eval w =
      c * (weightedDerivative s g (u * b)).eval (u * w) := by
  -- The chain-rule factor cancels against the rescaled distinguished linear factor.
  simp only [weightedDerivative_eval, derivative_C_mul, derivative_comp, derivative_X,
    mul_one, eval_mul, eval_C, eval_comp, eval_X]
  ring

/-- A unit rotation and a nonzero scalar normalize a polynomial to be monic and its
distinguished point to be nonnegative real, preserving the weighted root problem. -/
private lemma normalizedWeightedDerivative (s : ℕ) (g : ℂ[X]) (a : ℂ)
    (hg : 0 < g.natDegree) (hroots : g.rootSet ℂ ⊆ Metric.closedBall (0 : ℂ) 1) :
    ∃ u c : ℂ, ∃ h : ℂ[X], ‖u‖ = 1 ∧ c ≠ 0 ∧ a = u * (‖a‖ : ℂ) ∧
      h.Monic ∧ h.natDegree = g.natDegree ∧
      h.rootSet ℂ ⊆ Metric.closedBall (0 : ℂ) 1 ∧
      ∀ w : ℂ, (weightedDerivative s h (‖a‖ : ℂ)).eval w =
        c * (weightedDerivative s g a).eval (u * w) := by
  -- Rotate first, then divide by the resulting leading coefficient.
  let u := Complex.exp (Complex.arg a * Complex.I)
  let p := g.comp (C u * X)
  let c := p.leadingCoeff⁻¹
  let h := C c * p
  have hu : ‖u‖ = 1 := Complex.norm_exp_ofReal_mul_I _
  have huzero : u ≠ 0 := Complex.exp_ne_zero _
  have hau : a = u * (‖a‖ : ℂ) := by
    rw [mul_comm]
    exact (Complex.norm_mul_exp_arg_mul_I a).symm
  have hpdegree : p.natDegree = g.natDegree := by
    rw [natDegree_comp, natDegree_C_mul huzero, natDegree_X, mul_one]
  have hpzero : p ≠ 0 := ne_zero_of_natDegree_gt (hpdegree.symm ▸ hg)
  have hc : c ≠ 0 := inv_ne_zero (leadingCoeff_ne_zero.mpr hpzero)
  have hmonic : h.Monic := by
    rw [Monic, leadingCoeff_mul, leadingCoeff_C, inv_mul_cancel₀
      (leadingCoeff_ne_zero.mpr hpzero)]
  have hhdegree : h.natDegree = g.natDegree := by
    rw [natDegree_C_mul hc, hpdegree]
  have hhroots : h.rootSet ℂ ⊆ Metric.closedBall (0 : ℂ) 1 := by
    intro w hw
    have heval : c * g.eval (u * w) = 0 := by
      simpa only [h, p, coe_aeval_eq_eval, eval_mul, eval_C, eval_comp, eval_X]
        using (mem_rootSet.mp hw).2
    have hgw : g.eval (u * w) = 0 := (mul_eq_zero.mp heval).resolve_left hc
    have hnorm := hroots (mem_rootSet.mpr ⟨ne_zero_of_natDegree_gt hg, hgw⟩)
    simpa only [Metric.mem_closedBall, dist_zero_right, norm_mul, hu, one_mul] using hnorm
  refine ⟨u, c, h, hu, hc, hau, hmonic, hhdegree, hhroots, ?_⟩
  intro w
  simpa only [← hau] using weightedDerivative_covariant s g (‖a‖ : ℂ) c u w

/-- The weighted differential combination is the derivative along an affine polynomial path. -/
private lemma derivative_weightedPath (s : ℕ) (g : ℂ[X]) (a u : ℂ) (hs : 0 < s) :
    derivative (X ^ s * g.comp (C a + C u * X)) =
      X ^ (s - 1) * (weightedDerivative s g a).comp (C a + C u * X) := by
  -- Multiplication by the path parameter to the power s supplies the weight s.
  have hpow : (X : ℂ[X]) ^ s = X ^ (s - 1) * X := by
    rw [← pow_succ, Nat.sub_add_cancel hs]
  simp only [derivative_mul, derivative_X_pow, derivative_comp, derivative_add,
    derivative_C, derivative_X, mul_one, zero_add,
    weightedDerivative, add_comp, mul_comp, sub_comp, X_comp, C_comp]
  rw [hpow]
  ring

/-- Integrating with weight `t ^ (s - 1)` recovers the polynomial at any affine endpoint. -/
private lemma weightedDerivative_integral (s : ℕ) (g : ℂ[X]) (a u : ℂ) (hs : 0 < s) :
    (∫ t : ℝ in 0..1, (t : ℂ) ^ (s - 1) *
      (weightedDerivative s g a).eval (a + u * t)) = g.eval (a + u) := by
  -- The polynomial primitive vanishes at zero and equals g(a+u) at one.
  let p : ℂ[X] := X ^ s * g.comp (C a + C u * X)
  have hd (t : ℝ) : HasDerivAt (fun t : ℝ ↦ p.eval (t : ℂ))
      ((t : ℂ) ^ (s - 1) * (weightedDerivative s g a).eval (a + u * t)) t := by
    simpa only [p, derivative_weightedPath s g a u hs, eval_mul, eval_pow, eval_X,
      eval_comp, eval_add, eval_C] using (p.hasDerivAt (t : ℂ)).comp_ofReal
  have hi : IntervalIntegrable (fun t : ℝ ↦ (t : ℂ) ^ (s - 1) *
      (weightedDerivative s g a).eval (a + u * t)) MeasureTheory.volume 0 1 := by
    apply Continuous.intervalIntegrable
    fun_prop
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ ↦ hd t) hi
  simpa only [p, eval_mul, eval_pow, eval_X, eval_comp, eval_add, eval_C,
    Complex.ofReal_one, Complex.ofReal_zero, one_pow, zero_pow hs.ne', mul_one,
    mul_zero, add_zero, one_mul, zero_mul, sub_zero] using hftc

/-- After division by the value at the distinguished point, the weighted integral has
total mass one and yields the normalized original polynomial. -/
private lemma weightedDerivative_normalizedIntegral (s : ℕ) (g : ℂ[X]) (a v : ℂ)
    (hs : 0 < s) (hga : g.eval a ≠ 0) :
    g.eval (a + v) / g.eval a = (s : ℂ) *
      ∫ t : ℝ in 0..1, (t : ℂ) ^ (s - 1) *
        ((weightedDerivative s g a).eval (a + v * t) /
          (weightedDerivative s g a).eval a) := by
  -- At the distinguished point the weighted combination is exactly s times g(a).
  have hsC : (s : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hs.ne'
  simp_rw [← mul_div_assoc]
  rw [intervalIntegral.integral_div, weightedDerivative_integral s g a v hs]
  rw [weightedDerivative_eval]
  simp only [sub_self, zero_mul, zero_add]
  field_simp

/-- Translating and dividing by a nonzero polynomial value gives a product over reciprocal
root differences, with multiplicities retained. -/
private lemma evalRatio_eq_rootProduct (p : ℂ[X]) (a v : ℂ) (ha : p.eval a ≠ 0) :
    p.eval (a + v) / p.eval a =
      (p.roots.map (fun z ↦ 1 + v * (a - z)⁻¹)).prod := by
  -- Divide the two factorization formulas, then normalize each linear factor.
  have hp : p ≠ 0 := by
    intro hp
    simp only [hp, eval_zero] at ha
    exact ha rfl
  have hfactor (z : ℂ) (hz : z ∈ p.roots) :
      (a + v - z) / (a - z) = 1 + v * (a - z)⁻¹ := by
    have haz : a - z ≠ 0 := by
      intro heq
      have haroot : p.IsRoot a := by
        rw [sub_eq_zero.mp heq]
        exact (mem_roots hp).mp hz
      exact ha haroot
    field_simp
    ring
  rw [(IsAlgClosed.splits p).eval_eq_prod_roots (a + v),
    (IsAlgClosed.splits p).eval_eq_prod_roots a,
    mul_div_mul_left _ _ (leadingCoeff_ne_zero.mpr hp), ← Multiset.prod_map_div]
  exact congrArg Multiset.prod (Multiset.map_congr rfl hfactor)

/-- The reciprocal of a root difference satisfies the quadratic half-plane constraint
imposed by a root in the closed unit disk. -/
private lemma reciprocalRoot_halfPlane (a : ℝ) (z : ℂ) (hz : ‖z‖ ≤ 1)
    (haz : (a : ℂ) - z ≠ 0) :
    1 - (1 - a ^ 2) * ‖((a : ℂ) - z)⁻¹‖ ^ 2 ≤
      2 * a * (((a : ℂ) - z)⁻¹).re := by
  -- Multiplication by the reciprocal transports the unit-disk inequality to a quadratic one.
  let q := ((a : ℂ) - z)⁻¹
  have hmul : (a : ℂ) * q - 1 = z * q := by
    dsimp only [q]
    field_simp
    ring
  have hnorm : ‖(a : ℂ) * q - 1‖ ≤ ‖q‖ := by
    rw [hmul, norm_mul]
    exact mul_le_of_le_one_left (norm_nonneg _) hz
  have hsq : ‖(a : ℂ) * q - 1‖ ^ 2 ≤ ‖q‖ ^ 2 :=
    pow_le_pow_left₀ (norm_nonneg _) hnorm 2
  rw [Complex.sq_norm, Complex.normSq_sub, Complex.normSq_mul] at hsq
  simp only [Complex.normSq_ofReal, map_one, mul_one,
    Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero] at hsq
  rw [Complex.normSq_eq_norm_sq] at hsq
  nlinarith

/-- At a point of the unit circle, every reciprocal root difference has real part at least half. -/
private lemma reciprocalRoot_boundary (z : ℂ) (hz : ‖z‖ ≤ 1) (hz1 : 1 - z ≠ 0) :
    (1 / (1 - z)).re ≥ (1 / 2 : ℝ) := by
  -- The quadratic term disappears when the distinguished real point equals one.
  have h := reciprocalRoot_halfPlane 1 z hz hz1
  norm_num [one_div] at h ⊢
  linarith

/-- Reciprocals of differences exceeding the weighted radius have the corresponding
strict reciprocal bound. -/
private lemma reciprocalRoot_norm_lt (s : ℕ) (hs : 0 < s) (a z : ℂ)
    (hfar : 2 * (s : ℝ) / ((s : ℝ) + 1) < ‖a - z‖) :
    ‖(a - z)⁻¹‖ < ((s : ℝ) + 1) / (2 * (s : ℝ)) := by
  -- Invert the positive distance inequality and simplify the reciprocal radius.
  have hsR : (0 : ℝ) < s := Nat.cast_pos.mpr hs
  have hden : (0 : ℝ) < (s : ℝ) + 1 := by positivity
  have hnum : (0 : ℝ) < 2 * (s : ℝ) := by positivity
  have hR : 0 < 2 * (s : ℝ) / ((s : ℝ) + 1) := div_pos hnum hden
  have hinv := one_div_lt_one_div_of_lt hR hfar
  simpa only [norm_inv, one_div, inv_div] using hinv

/-- Real parts commute with summing a finite multiset of complex numbers. -/
private lemma re_multiset_sum (m : Multiset ℂ) :
    m.sum.re = (m.map Complex.re).sum := by
  -- Use the additive homomorphism of real parts to avoid projection coercions.
  exact map_multiset_sum Complex.reAddGroupHom m

/-- At the unit boundary, the real logarithmic derivative is at least half the degree. -/
private lemma logDerivative_boundary_lower (g : ℂ[X])
    (hroots : g.rootSet ℂ ⊆ Metric.closedBall (0 : ℂ) 1) (hg1 : g.eval 1 ≠ 0) :
    (g.natDegree : ℝ) / 2 ≤ (g.derivative.eval 1 / g.eval 1).re := by
  -- Factorization expresses the logarithmic derivative as a sum of reciprocal root differences.
  have hgzero : g ≠ 0 := by
    intro h
    apply hg1
    rw [h, eval_zero]
  have hbound (z : ℂ) (hz : z ∈ g.roots) : (1 / 2 : ℝ) ≤ (1 / (1 - z)).re := by
    have hzroot := (mem_roots hgzero).mp hz
    have hznorm : ‖z‖ ≤ 1 := by
      simpa only [Metric.mem_closedBall, dist_zero_right] using
        hroots (mem_rootSet.mpr ⟨hgzero, hzroot⟩)
    have hz1 : 1 - z ≠ 0 := by
      intro heq
      exact hg1 ((sub_eq_zero.mp heq).symm ▸ hzroot)
    exact reciprocalRoot_boundary z hznorm hz1
  rw [(IsAlgClosed.splits g).eval_derivative_div_eval_of_ne_zero hg1,
    re_multiset_sum, Multiset.map_map]
  have hsum := Multiset.sum_map_le_sum_map (s := g.roots)
    (fun _ ↦ (1 / 2 : ℝ)) (fun z ↦ (1 / (1 - z)).re) hbound
  simpa only [Multiset.map_const', Multiset.sum_replicate, nsmul_eq_mul,
    ← (IsAlgClosed.splits g).natDegree_eq_card_roots, mul_one_div,
    Function.comp_apply] using hsum

/-- An upper bound on all reciprocal root differences bounds the real logarithmic derivative. -/
private lemma logDerivative_re_upper (p : ℂ[X]) (a : ℂ) (b : ℝ)
    (hp : 0 < p.natDegree) (ha : p.eval a ≠ 0)
    (hbound : ∀ z ∈ p.roots, (1 / (a - z)).re < b) :
    (p.derivative.eval a / p.eval a).re < (p.natDegree : ℝ) * b := by
  -- Sum the strict pointwise inequalities over the nonempty multiset of roots.
  rw [(IsAlgClosed.splits p).eval_derivative_div_eval_of_ne_zero ha,
    re_multiset_sum, Multiset.map_map]
  have hnonempty := (IsAlgClosed.splits p).roots_ne_zero hp.ne'
  have hsum := Multiset.sum_lt_sum_of_nonempty hnonempty hbound
  simpa only [Multiset.map_const', Multiset.sum_replicate, nsmul_eq_mul,
    ← (IsAlgClosed.splits p).natDegree_eq_card_roots, Function.comp_apply] using hsum

/-- Differentiating the weighted combination at the distinguished point raises the weight by one. -/
private lemma weightedDerivative_derivative_eval (s : ℕ) (g : ℂ[X]) (a : ℂ) :
    (weightedDerivative s g a).derivative.eval a = (s + 1 : ℂ) * g.derivative.eval a := by
  -- The differentiated linear factor contributes one additional copy of g'.
  simp only [weightedDerivative, derivative_add, derivative_mul, derivative_X_sub_C,
    derivative_C, zero_mul, zero_add, eval_add, eval_mul, eval_sub,
    eval_X, eval_C, sub_self, add_zero, one_mul]
  ring

/-- A weighted differential combination has a nearby root at the boundary point one. -/
private lemma weightedDerivative_boundaryRoot (s : ℕ) (g : ℂ[X])
    (hs : 0 < s) (hg : 0 < g.natDegree)
    (hroots : g.rootSet ℂ ⊆ Metric.closedBall (0 : ℂ) 1) :
    ∃ z : ℂ, (weightedDerivative s g 1).IsRoot z ∧
      ‖1 - z‖ ≤ 2 * (s : ℝ) / ((s : ℝ) + 1) := by
  -- A zero of g at one already solves the problem.
  have hsR : (0 : ℝ) < s := Nat.cast_pos.mpr hs
  have hR : 0 ≤ 2 * (s : ℝ) / ((s : ℝ) + 1) := by positivity
  by_cases hg1 : g.eval 1 = 0
  · refine ⟨1, ?_, ?_⟩
    · simp only [IsRoot, weightedDerivative_eval, sub_self, zero_mul, hg1, mul_zero, add_zero]
    · simpa only [sub_self, norm_zero] using hR
  -- Otherwise compare the lower and upper logarithmic derivative bounds.
  by_contra! hfar
  let p := weightedDerivative s g 1
  have hpdegree : p.natDegree = g.natDegree := weightedDerivative_natDegree s g 1 hg
  have hppos : 0 < p.natDegree := hpdegree.symm ▸ hg
  have hpzero : p ≠ 0 := ne_zero_of_natDegree_gt hppos
  have hp1 : p.eval 1 ≠ 0 := by
    rw [weightedDerivative_eval]
    simpa only [sub_self, zero_mul, zero_add] using
      mul_ne_zero (Nat.cast_ne_zero.mpr hs.ne') hg1
  have hbound (z : ℂ) (hz : z ∈ p.roots) :
      (1 / (1 - z)).re < ((s : ℝ) + 1) / (2 * (s : ℝ)) := by
    have hzroot := (mem_roots hpzero).mp hz
    have hnorm := reciprocalRoot_norm_lt s hs 1 z (hfar z hzroot)
    simpa only [one_div] using (Complex.re_le_norm ((1 - z)⁻¹)).trans_lt hnorm
  have hupper := logDerivative_re_upper p 1 (((s : ℝ) + 1) / (2 * (s : ℝ)))
    hppos hp1 hbound
  have hlower := logDerivative_boundary_lower g hroots hg1
  have hratio : p.derivative.eval 1 / p.eval 1 =
      ((((s : ℝ) + 1) / (s : ℝ) : ℝ) : ℂ) *
        (g.derivative.eval 1 / g.eval 1) := by
    rw [weightedDerivative_derivative_eval, weightedDerivative_eval]
    simp only [sub_self, zero_mul, zero_add, Complex.ofReal_div, Complex.ofReal_add,
      Complex.ofReal_natCast, Complex.ofReal_one]
    ring
  rw [hratio, hpdegree, Complex.re_ofReal_mul] at hupper
  field_simp at hupper
  nlinarith

/-- A counterexample forces the distinguished real point into the strict interior and
prevents it from being a root of the original polynomial. -/
private lemma weightedCounterexampleBounds (s : ℕ) (g : ℂ[X]) (a : ℝ)
    (hs : 2 ≤ s) (hg : 0 < g.natDegree)
    (hroots : g.rootSet ℂ ⊆ Metric.closedBall (0 : ℂ) 1)
    (ha0 : 0 ≤ a) (ha1 : a ≤ 1)
    (hfar : ∀ z : ℂ, (weightedDerivative s g a).IsRoot z →
      2 * (s : ℝ) / ((s : ℝ) + 1) < ‖(a : ℂ) - z‖) :
    2 * (s : ℝ) / ((s : ℝ) + 1) - 1 < a ∧ a < 1 ∧ g.eval (a : ℂ) ≠ 0 := by
  -- A root exists, and its confinement to the disk excludes points near the center.
  have hspos : 0 < s := by omega
  have hWdegree : 0 < (weightedDerivative s g a).natDegree := by
    rw [weightedDerivative_natDegree s g a hg]
    exact hg
  obtain ⟨z, hz⟩ := Complex.exists_root (natDegree_pos_iff_degree_pos.mp hWdegree)
  have hanorm : ‖(a : ℂ)‖ ≤ 1 := by
    simpa only [Complex.norm_of_nonneg ha0] using ha1
  have hznorm : ‖z‖ ≤ 1 := by
    simpa only [Metric.mem_closedBall, dist_zero_right] using
      weightedDerivative_roots_subset s g a hspos hg hroots hanorm
        (mem_rootSet.mpr ⟨ne_zero_of_natDegree_gt hWdegree, hz⟩)
  have hdist := norm_sub_le (a : ℂ) z
  rw [Complex.norm_of_nonneg ha0] at hdist
  have hlower : 2 * (s : ℝ) / ((s : ℝ) + 1) - 1 < a := by
    have hstrict := hfar z hz
    linarith
  -- The logarithmic derivative argument excludes the remaining boundary endpoint.
  have hupper : a < 1 := by
    refine lt_of_le_of_ne ha1 ?_
    intro heq
    obtain ⟨w, hw, hd⟩ := weightedDerivative_boundaryRoot s g hspos hg hroots
    subst a
    exact (hfar w hw).not_ge hd
  have hnonzero : g.eval (a : ℂ) ≠ 0 := by
    intro hga
    have hroot : (weightedDerivative s g a).IsRoot (a : ℂ) := by
      simp only [IsRoot, weightedDerivative_eval, sub_self, zero_mul, hga, mul_zero, add_zero]
    have hstrict := hfar a hroot
    have hR : 0 ≤ 2 * (s : ℝ) / ((s : ℝ) + 1) := by positivity
    simp only [sub_self, norm_zero] at hstrict
    exact (not_lt_of_ge hR) hstrict
  exact ⟨hlower, hupper, hnonzero⟩

/-- The norm of a finite product is bounded by the mean square of its factors
raised to half their number. -/
private lemma normProduct_le_meanSquare {ι : Type*} [Fintype ι]
    (f : ι → ℂ) (hcard : 0 < Fintype.card ι) :
    ‖∏ i, f i‖ ≤
      ((∑ i, ‖f i‖ ^ 2) / (Fintype.card ι : ℝ)) ^ ((Fintype.card ι : ℝ) / 2) := by
  -- Apply AM–GM to squared norms and raise the result to half the cardinality.
  have hn : (0 : ℝ) < Fintype.card ι := Nat.cast_pos.mpr hcard
  have hweight : 0 < ∑ _ : ι, (1 : ℝ) := by
    simpa only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one] using hn
  have hw (i : ι) (_ : i ∈ Finset.univ) : (0 : ℝ) ≤ 1 := zero_le_one
  have hf (i : ι) (_ : i ∈ Finset.univ) : 0 ≤ ‖f i‖ ^ 2 := sq_nonneg _
  have ham := Real.geom_mean_le_arith_mean Finset.univ (fun _ : ι ↦ (1 : ℝ))
    (fun i ↦ ‖f i‖ ^ 2) hw hweight hf
  simp only [Real.rpow_one, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
    mul_one, one_mul, Finset.prod_pow, ← norm_prod] at ham
  have hexp : 0 ≤ (Fintype.card ι : ℝ) / 2 := by positivity
  have hraised := Real.rpow_le_rpow (Real.rpow_nonneg (sq_nonneg _) _) ham hexp
  rw [← Real.rpow_natCast_mul (norm_nonneg _) 2,
    ← Real.rpow_mul (norm_nonneg _)] at hraised
  have hcancel : (2 * (Fintype.card ι : ℝ)⁻¹) * ((Fintype.card ι : ℝ) / 2) = 1 := by
    field_simp
  simpa only [Nat.cast_ofNat, hcancel, Real.rpow_one] using hraised

/-- The ratio of polynomial values is a finite product indexed by roots with multiplicity. -/
private lemma evalRatio_eq_finiteRootProduct (p : ℂ[X]) (a v : ℂ)
    (ha : p.eval a ≠ 0) :
    p.eval (a + v) / p.eval a = ∏ z : p.roots, (1 + v * (a - (z : ℂ))⁻¹) := by
  classical
  -- The canonical multiset enumeration keeps repeated roots as separate factors.
  rw [evalRatio_eq_rootProduct p a v ha]
  exact congrArg Multiset.prod (p.roots.map_univ _).symm

/-- Averaging reciprocal half-plane constraints gives the lower and upper bounds
for their mean real part. -/
private lemma reciprocalMean_bounds {ι : Type*} [Fintype ι]
    (q : ι → ℂ) (a k : ℝ) (hcard : 0 < Fintype.card ι)
    (ha0 : 0 ≤ a) (ha1 : a ≤ 1)
    (hbound : ∀ i, ‖q i‖ ≤ k)
    (hhalf : ∀ i, 1 - (1 - a ^ 2) * ‖q i‖ ^ 2 ≤ 2 * a * (q i).re) :
    1 - (1 - a ^ 2) * k ^ 2 ≤
        2 * a * ((∑ i, (q i).re) / (Fintype.card ι : ℝ)) ∧
      (∑ i, (q i).re) / (Fintype.card ι : ℝ) ≤ k := by
  -- First replace every squared reciprocal norm by k², then average both inequalities.
  have hn : (0 : ℝ) < Fintype.card ι := Nat.cast_pos.mpr hcard
  have hdelta : 0 ≤ 1 - a ^ 2 := by nlinarith
  have hpoint (i : ι) : 1 - (1 - a ^ 2) * k ^ 2 ≤ 2 * a * (q i).re := by
    have hsq := pow_le_pow_left₀ (norm_nonneg (q i)) (hbound i) 2
    have hmul := mul_le_mul_of_nonneg_left hsq hdelta
    linarith [hhalf i]
  have hlower := Finset.sum_le_sum (s := Finset.univ) (fun i _ ↦ hpoint i)
  have hupper := Finset.sum_le_sum (s := Finset.univ)
    (fun i _ ↦ (Complex.re_le_norm (q i)).trans (hbound i))
  simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
    ← Finset.mul_sum] at hlower hupper
  constructor
  · rw [← mul_div_assoc, le_div_iff₀ hn]
    nlinarith
  · rw [div_le_iff₀ hn]
    simpa only [mul_comm k] using hupper

/-- The reciprocal mean bounds control the quadratic product majorant on the unit interval. -/
private lemma quadraticMajorant_bounds (a k x t : ℝ) (ha : 0 ≤ a) (hk : 0 ≤ k)
    (hk1 : k ≤ 1) (hx : x ≤ k) (hlower : 1 - (1 - a ^ 2) * k ^ 2 ≤ 2 * a * x)
    (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    0 ≤ 1 - 2 * a * x * t + a ^ 2 * k ^ 2 * t ^ 2 ∧
      1 - 2 * a * x * t + a ^ 2 * k ^ 2 * t ^ 2 ≤
        1 - (1 - k ^ 2) * t - a ^ 2 * k ^ 2 * t * (1 - t) ∧
      1 - (1 - k ^ 2) * t - a ^ 2 * k ^ 2 * t * (1 - t) ≤ 1 := by
  -- The lower bound is a square; the upper bound exposes two nonnegative losses.
  have hxmul := mul_le_mul_of_nonneg_left hx (mul_nonneg ha ht0)
  have hlmul := mul_le_mul_of_nonneg_right hlower ht0
  have hk2 : 0 ≤ 1 - k ^ 2 := by nlinarith
  have hlinear := mul_nonneg hk2 ht0
  have hquadratic : 0 ≤ a ^ 2 * k ^ 2 * t * (1 - t) := by positivity
  refine ⟨?_, ?_, ?_⟩
  · nlinarith [sq_nonneg (1 - a * k * t)]
  · nlinarith
  · linarith

/-- Norms commute with a finite multiset product of complex numbers. -/
private lemma norm_multiset_prod (m : Multiset ℂ) :
    ‖m.prod‖ = (m.map norm).prod := by
  -- Multiplicativity of the complex norm extends to finite products.
  exact map_multiset_prod (normHom : ℂ →*₀ ℝ) m

/-- The squared distance to a point of the real unit interval is bounded by its polar factor. -/
private lemma norm_sub_le_polarFactor (a : ℝ) (z : ℂ)
    (ha0 : 0 ≤ a) (ha1 : a ≤ 1) (hz : ‖z‖ ≤ 1) :
    ‖(a : ℂ) - z‖ ≤ ‖1 - (a : ℂ) * z‖ := by
  -- The difference of the squared norms is (1-a²)(1-‖z‖²).
  have hdelta : 0 ≤ 1 - a ^ 2 := by nlinarith
  have hzsq : 0 ≤ 1 - ‖z‖ ^ 2 := by nlinarith [norm_nonneg z]
  have hmul := mul_nonneg hdelta hzsq
  have hsq : ‖(a : ℂ) - z‖ ^ 2 ≤ ‖1 - (a : ℂ) * z‖ ^ 2 := by
    simp only [Complex.sq_norm, Complex.normSq_sub, Complex.normSq_mul,
      Complex.normSq_ofReal, map_one, Complex.mul_re, Complex.ofReal_re,
      Complex.ofReal_im, Complex.conj_re, Complex.conj_im, zero_mul,
      sub_zero, one_mul, mul_neg]
    rw [Complex.normSq_eq_norm_sq]
    nlinarith
  exact (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hsq

/-- Multiplying the reciprocal-point value by the degree power gives the polar root product. -/
private lemma scaledPolar_eval (g : ℂ[X]) (a : ℂ) (ha : a ≠ 0) :
    a ^ g.natDegree * g.eval a⁻¹ =
      g.leadingCoeff * (g.roots.map (fun z ↦ 1 - a * z)).prod := by
  -- Distribute a across every linear factor of the split polynomial.
  have hfactor (z : ℂ) : a * (a⁻¹ - z) = 1 - a * z := by
    rw [mul_sub, mul_inv_cancel₀ ha]
  rw [(IsAlgClosed.splits g).eval_eq_prod_roots,
    (IsAlgClosed.splits g).natDegree_eq_card_roots]
  calc
    a ^ g.roots.card * (g.leadingCoeff * (g.roots.map (a⁻¹ - ·)).prod) =
        g.leadingCoeff * ((g.roots.map (fun _ ↦ a)).prod *
          (g.roots.map (a⁻¹ - ·)).prod) := by
      rw [Multiset.map_const', Multiset.prod_replicate]
      ring
    _ = g.leadingCoeff * (g.roots.map (fun z ↦ a * (a⁻¹ - z))).prod := by
      rw [Multiset.prod_map_mul]
    _ = g.leadingCoeff * (g.roots.map (fun z ↦ 1 - a * z)).prod := by
      simp only [hfactor]

/-- For roots in the disk, the modulus at the real distinguished point is bounded
by the scaled modulus at its reciprocal. -/
private lemma norm_eval_le_scaledPolar (g : ℂ[X]) (a : ℝ)
    (ha0 : 0 < a) (ha1 : a ≤ 1)
    (hroots : g.rootSet ℂ ⊆ Metric.closedBall (0 : ℂ) 1) :
    ‖g.eval (a : ℂ)‖ ≤ ‖(a : ℂ) ^ g.natDegree * g.eval (a : ℂ)⁻¹‖ := by
  classical
  -- Compare the two root products factor by factor, retaining the leading coefficient.
  by_cases hgzero : g = 0
  · simp only [hgzero, eval_zero, mul_zero, norm_zero, le_refl]
  have haC : (a : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr ha0.ne'
  rw [scaledPolar_eval g a haC, (IsAlgClosed.splits g).eval_eq_prod_roots,
    norm_mul, norm_mul]
  refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
  have hprod : ‖(g.roots.map (fun z ↦ (a : ℂ) - z)).prod‖ ≤
      ‖(g.roots.map (fun z ↦ 1 - (a : ℂ) * z)).prod‖ := by
    rw [norm_multiset_prod, norm_multiset_prod, Multiset.map_map, Multiset.map_map]
    refine Multiset.prod_map_le_prod_map₀ _ _ (fun _ _ ↦ norm_nonneg _) ?_
    intro z hz
    have hzroot := (mem_roots hgzero).mp hz
    have hznorm : ‖z‖ ≤ 1 := by
      simpa only [Metric.mem_closedBall, dist_zero_right] using
        hroots (mem_rootSet.mpr ⟨hgzero, hzroot⟩)
    exact norm_sub_le_polarFactor a z ha0.le ha1 hznorm
  exact hprod

/-- The normalized original polynomial is the weighted integral of reciprocal-root factors
of its weighted differential combination. -/
private lemma weightedDerivative_productIntegral (s : ℕ) (g : ℂ[X]) (a v : ℂ)
    (hs : 0 < s) (hga : g.eval a ≠ 0) :
    g.eval (a + v) / g.eval a = (s : ℂ) *
      ∫ t : ℝ in 0..1, (t : ℂ) ^ (s - 1) *
        ∏ z : (weightedDerivative s g a).roots, (1 + (v * t) * (a - (z : ℂ))⁻¹) := by
  classical
  -- Replace the normalized weighted polynomial inside the integral by its root factors.
  have hWa : (weightedDerivative s g a).eval a ≠ 0 := by
    rw [weightedDerivative_eval]
    simpa only [sub_self, zero_mul, zero_add] using
      mul_ne_zero (Nat.cast_ne_zero.mpr hs.ne') hga
  rw [weightedDerivative_normalizedIntegral s g a v hs hga]
  simp_rw [evalRatio_eq_finiteRootProduct _ a _ hWa]

/-- Scaling the normalized polar identity gives an integral of factors `a + (1-a²)tq`. -/
private lemma weightedDerivative_polarIntegral (s : ℕ) (g : ℂ[X]) (a : ℝ)
    (hs : 0 < s) (hg : 0 < g.natDegree) (ha : 0 < a) (hga : g.eval (a : ℂ) ≠ 0) :
    (a : ℂ) ^ g.natDegree * (g.eval (a : ℂ)⁻¹ / g.eval (a : ℂ)) =
      (s : ℂ) * ∫ t : ℝ in 0..1, (t : ℂ) ^ (s - 1) *
        ∏ z : (weightedDerivative s g a).roots,
          ((a : ℂ) + ((1 - a ^ 2) * t : ℝ) * ((a : ℂ) - (z : ℂ))⁻¹) := by
  classical
  -- Use the affine endpoint a+(1-a²)/a=1/a and distribute a over every root factor.
  have haC : (a : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr ha.ne'
  have hend : (a : ℂ) + ((1 - a ^ 2) / a : ℝ) = (a : ℂ)⁻¹ := by
    push_cast
    field_simp
    ring
  have hcard : Fintype.card (weightedDerivative s g a).roots = g.natDegree := by
    rw [Multiset.card_coe, ← (IsAlgClosed.splits _).natDegree_eq_card_roots,
      weightedDerivative_natDegree s g a hg]
  have hfactor (t : ℝ) (z : (weightedDerivative s g a).roots) :
      (a : ℂ) * (1 + ((((1 - a ^ 2) / a : ℝ) : ℂ) * t) *
        ((a : ℂ) - (z : ℂ))⁻¹) =
      (a : ℂ) + ((1 - a ^ 2) * t : ℝ) * ((a : ℂ) - (z : ℂ))⁻¹ := by
    push_cast
    field_simp
  have hscaled (t : ℝ) :
      (a : ℂ) ^ g.natDegree * ((t : ℂ) ^ (s - 1) *
        ∏ z : (weightedDerivative s g a).roots,
          (1 + ((((1 - a ^ 2) / a : ℝ) : ℂ) * t) * ((a : ℂ) - (z : ℂ))⁻¹)) =
      (t : ℂ) ^ (s - 1) * ∏ z : (weightedDerivative s g a).roots,
        ((a : ℂ) + ((1 - a ^ 2) * t : ℝ) * ((a : ℂ) - (z : ℂ))⁻¹) := by
    rw [mul_left_comm ((a : ℂ) ^ g.natDegree) ((t : ℂ) ^ (s - 1))]
    congr 1
    rw [← hcard, ← Finset.card_univ, Finset.pow_card_mul_prod]
    simp only [hfactor]
  rw [← hend, weightedDerivative_productIntegral s g a _ hs hga,
    ← mul_assoc, mul_comm ((a : ℂ) ^ g.natDegree) (s : ℂ), mul_assoc,
    ← intervalIntegral.integral_const_mul]
  simp_rw [hscaled]

/-- The polar root product has a weighted integral norm at least the reciprocal weight. -/
private lemma weightedDerivative_polarNorm_lower (s : ℕ) (g : ℂ[X]) (a : ℝ)
    (hs : 0 < s) (hg : 0 < g.natDegree) (ha : 0 < a) (ha1 : a ≤ 1)
    (hga : g.eval (a : ℂ) ≠ 0)
    (hroots : g.rootSet ℂ ⊆ Metric.closedBall (0 : ℂ) 1) :
    1 ≤ (s : ℝ) * ∫ t : ℝ in 0..1, t ^ (s - 1) *
      ‖∏ z : (weightedDerivative s g a).roots,
        ((a : ℂ) + ((1 - a ^ 2) * t : ℝ) * ((a : ℂ) - (z : ℂ))⁻¹)‖ := by
  classical
  -- The polar factor comparison supplies the lower bound for the exact complex integral.
  have hnorm := norm_eval_le_scaledPolar g a ha ha1 hroots
  have hquot : 1 ≤ ‖(a : ℂ) ^ g.natDegree *
      (g.eval (a : ℂ)⁻¹ / g.eval (a : ℂ))‖ := by
    rw [← mul_div_assoc, norm_div]
    rw [le_div_iff₀ (norm_pos_iff.mpr hga), one_mul]
    exact hnorm
  rw [weightedDerivative_polarIntegral s g a hs hg ha hga, norm_mul,
    Complex.norm_natCast] at hquot
  have hnormIntegral := intervalIntegral.norm_integral_le_integral_norm
    (μ := MeasureTheory.volume)
    (f := fun t : ℝ ↦ (t : ℂ) ^ (s - 1) *
      ∏ z : (weightedDerivative s g a).roots,
        ((a : ℂ) + ((1 - a ^ 2) * t : ℝ) * ((a : ℂ) - (z : ℂ))⁻¹))
    (zero_le_one : (0 : ℝ) ≤ 1)
  have hcast (t : ℝ) (ht : t ∈ Set.uIcc (0 : ℝ) 1) :
      ‖(t : ℂ) ^ (s - 1) *
        ∏ z : (weightedDerivative s g a).roots,
          ((a : ℂ) + ((1 - a ^ 2) * t : ℝ) * ((a : ℂ) - (z : ℂ))⁻¹)‖ =
      t ^ (s - 1) * ‖∏ z : (weightedDerivative s g a).roots,
        ((a : ℂ) + ((1 - a ^ 2) * t : ℝ) * ((a : ℂ) - (z : ℂ))⁻¹)‖ := by
    rw [Set.uIcc_of_le zero_le_one] at ht
    rw [norm_mul, norm_pow, Complex.norm_of_nonneg ht.1]
  rw [intervalIntegral.integral_congr hcast] at hnormIntegral
  exact hquot.trans (mul_le_mul_of_nonneg_left hnormIntegral (Nat.cast_nonneg s))

/-- The squared norm of a real affine expression in a complex number is a quadratic. -/
private lemma norm_affine_sq (a b : ℝ) (q : ℂ) :
    ‖(a : ℂ) + b * q‖ ^ 2 = a ^ 2 + 2 * a * b * q.re + b ^ 2 * ‖q‖ ^ 2 := by
  -- Expand the real and imaginary coordinates once for all subsequent product estimates.
  simp only [Complex.sq_norm, Complex.normSq_apply, Complex.add_re, Complex.add_im,
    Complex.ofReal_re, Complex.ofReal_im, Complex.mul_re, Complex.mul_im,
    zero_mul, zero_add, sub_zero]
  ring

/-- A uniform norm bound controls a finite affine product by a quadratic in the mean real part. -/
private lemma normAffineProduct_le {ι : Type*} [Fintype ι] (q : ι → ℂ)
    (a b k : ℝ) (hcard : 0 < Fintype.card ι) (hbound : ∀ i, ‖q i‖ ≤ k) :
    ‖∏ i, ((a : ℂ) + b * q i)‖ ≤
      (a ^ 2 + 2 * a * b * ((∑ i, (q i).re) / (Fintype.card ι : ℝ)) + b ^ 2 * k ^ 2) ^
        ((Fintype.card ι : ℝ) / 2) := by
  -- AM–GM reduces the product to a mean of squared norms.
  have hn : (0 : ℝ) < Fintype.card ι := Nat.cast_pos.mpr hcard
  have hsq (i : ι) : ‖(a : ℂ) + b * q i‖ ^ 2 ≤
      a ^ 2 + 2 * a * b * (q i).re + b ^ 2 * k ^ 2 := by
    rw [norm_affine_sq]
    have hb := mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (norm_nonneg _) (hbound i) 2) (sq_nonneg b)
    linarith
  have hsum := Finset.sum_le_sum (s := Finset.univ) (fun i _ ↦ hsq i)
  simp only [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ,
    nsmul_eq_mul, ← Finset.mul_sum] at hsum
  have hmean : (∑ i, ‖(a : ℂ) + b * q i‖ ^ 2) / (Fintype.card ι : ℝ) ≤
      a ^ 2 + 2 * a * b * ((∑ i, (q i).re) / (Fintype.card ι : ℝ)) + b ^ 2 * k ^ 2 := by
    rw [div_le_iff₀ hn]
    field_simp
    nlinarith
  have hnonneg : 0 ≤ (∑ i, ‖(a : ℂ) + b * q i‖ ^ 2) / (Fintype.card ι : ℝ) := by
    positivity
  exact (normProduct_le_meanSquare _ hcard).trans
    (Real.rpow_le_rpow hnonneg hmean (half_pos hn).le)

/-- A polar lower bound holds with the quadratic mean-square majorant of the reciprocal roots. -/
private lemma weightedDerivative_polarMoment_lower (s : ℕ) (g : ℂ[X]) (a k : ℝ)
    (hs : 0 < s) (hg : 0 < g.natDegree) (ha : 0 < a) (ha1 : a ≤ 1)
    (hga : g.eval (a : ℂ) ≠ 0)
    (hroots : g.rootSet ℂ ⊆ Metric.closedBall (0 : ℂ) 1)
    (hbound : ∀ z : (weightedDerivative s g a).roots, ‖((a : ℂ) - (z : ℂ))⁻¹‖ ≤ k) :
    1 ≤ (s : ℝ) * ∫ t : ℝ in 0..1, t ^ (s - 1) *
      (a ^ 2 + 2 * a * (1 - a ^ 2) *
        ((∑ z : (weightedDerivative s g a).roots, (((a : ℂ) - (z : ℂ))⁻¹).re) /
          (g.natDegree : ℝ)) * t + (1 - a ^ 2) ^ 2 * k ^ 2 * t ^ 2) ^
        ((g.natDegree : ℝ) / 2) := by
  classical
  -- The exact polar integral is bounded above using AM–GM on its squared factors.
  have hcard : Fintype.card (weightedDerivative s g a).roots = g.natDegree := by
    rw [Multiset.card_coe, ← (IsAlgClosed.splits _).natDegree_eq_card_roots,
      weightedDerivative_natDegree s g a hg]
  have hcpos : 0 < Fintype.card (weightedDerivative s g a).roots := by
    rwa [hcard]
  have hexp : 0 ≤ (g.natDegree : ℝ) / 2 := by positivity
  have hpoint (t : ℝ) :
      ‖∏ z : (weightedDerivative s g a).roots,
        ((a : ℂ) + ((1 - a ^ 2) * t : ℝ) * ((a : ℂ) - (z : ℂ))⁻¹)‖ ≤
      (a ^ 2 + 2 * a * (1 - a ^ 2) *
        ((∑ z : (weightedDerivative s g a).roots, (((a : ℂ) - (z : ℂ))⁻¹).re) /
          (g.natDegree : ℝ)) * t + (1 - a ^ 2) ^ 2 * k ^ 2 * t ^ 2) ^
        ((g.natDegree : ℝ) / 2) := by
    have h := normAffineProduct_le (fun z : (weightedDerivative s g a).roots ↦
      ((a : ℂ) - (z : ℂ))⁻¹) a ((1 - a ^ 2) * t) k hcpos hbound
    rw [hcard] at h
    simpa only [Complex.ofReal_mul, mul_pow, mul_assoc, mul_left_comm, mul_comm] using h
  have hleft : IntervalIntegrable (fun t : ℝ ↦ t ^ (s - 1) *
      ‖∏ z : (weightedDerivative s g a).roots,
        ((a : ℂ) + ((1 - a ^ 2) * t : ℝ) * ((a : ℂ) - (z : ℂ))⁻¹)‖)
      MeasureTheory.volume 0 1 := by
    apply Continuous.intervalIntegrable
    fun_prop
  have hright : IntervalIntegrable (fun t : ℝ ↦ t ^ (s - 1) *
      (a ^ 2 + 2 * a * (1 - a ^ 2) *
        ((∑ z : (weightedDerivative s g a).roots, (((a : ℂ) - (z : ℂ))⁻¹).re) /
          (g.natDegree : ℝ)) * t + (1 - a ^ 2) ^ 2 * k ^ 2 * t ^ 2) ^
        ((g.natDegree : ℝ) / 2)) MeasureTheory.volume 0 1 := by
    apply Continuous.intervalIntegrable
    fun_prop
  have hintegral := intervalIntegral.integral_mono_on (zero_le_one : (0 : ℝ) ≤ 1)
    hleft hright (fun t ht ↦ mul_le_mul_of_nonneg_left (hpoint t) (pow_nonneg ht.1 _))
  exact (weightedDerivative_polarNorm_lower s g a hs hg ha ha1 hga hroots).trans
    (mul_le_mul_of_nonneg_left hintegral (Nat.cast_nonneg s))

/-- A monic polynomial with all roots in the disk has value of norm at most one at zero. -/
private lemma norm_eval_zero_le_one (g : ℂ[X]) (hmonic : g.Monic)
    (hroots : g.rootSet ℂ ⊆ Metric.closedBall (0 : ℂ) 1) : ‖g.eval 0‖ ≤ 1 := by
  -- Factor the constant value and bound the modulus of every root by one.
  rw [(IsAlgClosed.splits g).eval_eq_prod_roots, hmonic.leadingCoeff, one_mul,
    norm_multiset_prod, Multiset.map_map]
  have hbound (z : ℂ) (hz : z ∈ g.roots) : ‖(0 : ℂ) - z‖ ≤ 1 := by
    have hzroot := (mem_roots hmonic.ne_zero).mp hz
    simpa only [Metric.mem_closedBall, dist_zero_right, zero_sub, norm_neg] using
      hroots (mem_rootSet.mpr ⟨hmonic.ne_zero, hzroot⟩)
  have hprod := Multiset.prod_map_le_prod_map₀ (s := g.roots)
    (fun z : ℂ ↦ ‖(0 : ℂ) - z‖) (fun _ ↦ (1 : ℝ))
    (fun z _ ↦ norm_nonneg ((0 : ℂ) - z)) hbound
  simpa only [Multiset.map_const', Multiset.prod_replicate, one_pow,
    Function.comp_apply] using hprod

/-- An upper bound on reciprocal root differences bounds the reciprocal polynomial value. -/
private lemma norm_inv_eval_le (p : ℂ[X]) (a : ℂ) (k : ℝ)
    (hbound : ∀ z ∈ p.roots, ‖(a - z)⁻¹‖ ≤ k) :
    ‖(p.eval a)⁻¹‖ ≤ ‖p.leadingCoeff‖⁻¹ * k ^ p.natDegree := by
  -- Invert the factorization and multiply the uniform reciprocal bounds.
  rw [(IsAlgClosed.splits p).eval_eq_prod_roots, mul_inv, norm_mul, norm_inv,
    ← Multiset.prod_map_inv', norm_multiset_prod, Multiset.map_map, Multiset.map_map]
  have hprod := Multiset.prod_map_le_prod_map₀ (s := p.roots)
    (fun z : ℂ ↦ ‖(a - z)⁻¹‖) (fun _ ↦ k)
    (fun z _ ↦ norm_nonneg (a - z)⁻¹) hbound
  simp only [Multiset.map_const', Multiset.prod_replicate] at hprod
  rw [← (IsAlgClosed.splits p).natDegree_eq_card_roots] at hprod
  exact mul_le_mul_of_nonneg_left hprod (inv_nonneg.mpr (norm_nonneg _))

/-- The weighted origin moment is bounded by the reciprocal-root bound to the degree,
divided by degree plus weight. -/
private lemma weightedDerivative_originMoment_bound (s : ℕ) (g : ℂ[X]) (a : ℂ) (k : ℝ)
    (hs : 0 < s) (hg : 0 < g.natDegree) (hmonic : g.Monic)
    (hroots : g.rootSet ℂ ⊆ Metric.closedBall (0 : ℂ) 1)
    (hbound : ∀ z ∈ (weightedDerivative s g a).roots, ‖(a - z)⁻¹‖ ≤ k) :
    ‖∫ t : ℝ in 0..1, (t : ℂ) ^ (s - 1) *
      ((weightedDerivative s g a).eval (a - a * t) /
        (weightedDerivative s g a).eval a)‖ ≤ k ^ g.natDegree / (g.natDegree + s : ℝ) := by
  -- The exact weighted origin identity reduces the integral to g(0)/G(a).
  have harg (t : ℝ) : a - a * t = a + (-a) * t := by ring
  simp_rw [← mul_div_assoc, harg]
  rw [intervalIntegral.integral_div, weightedDerivative_integral s g a (-a) hs,
    add_neg_cancel, div_eq_mul_inv, norm_mul]
  have hnormg := norm_eval_zero_le_one g hmonic hroots
  have hinv := norm_inv_eval_le (weightedDerivative s g a) a k hbound
  rw [weightedDerivative_natDegree s g a hg,
    weightedDerivative_leadingCoeff s g a hg, hmonic.leadingCoeff, mul_one] at hinv
  have hsum : ‖(g.natDegree + s : ℂ)‖ = (g.natDegree + s : ℝ) := by
    rw [← Nat.cast_add, Complex.norm_natCast, Nat.cast_add]
  rw [hsum] at hinv
  calc
    ‖g.eval 0‖ * ‖((weightedDerivative s g a).eval a)⁻¹‖ ≤
        ‖((weightedDerivative s g a).eval a)⁻¹‖ :=
      mul_le_of_le_one_left (norm_nonneg _) hnormg
    _ ≤ (g.natDegree + s : ℝ)⁻¹ * k ^ g.natDegree := hinv
    _ = k ^ g.natDegree / (g.natDegree + s : ℝ) := by ring

/-- A finite affine product is bounded by the power of a uniform triangle-inequality bound. -/
private lemma normAffineProduct_le_power {ι : Type*} [Fintype ι]
    (q : ι → ℂ) (a b k : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) (hbound : ∀ i, ‖q i‖ ≤ k) :
    ‖∏ i, ((a : ℂ) + b * q i)‖ ≤ (a + b * k) ^ Fintype.card ι := by
  -- Bound each factor by a+b*k and multiply the nonnegative bounds.
  rw [norm_prod, ← Finset.card_univ, ← Finset.prod_const]
  refine Finset.prod_le_prod (fun _ _ ↦ norm_nonneg _) ?_
  intro i _
  calc
    ‖(a : ℂ) + b * q i‖ ≤ ‖(a : ℂ)‖ + ‖(b : ℂ) * q i‖ := norm_add_le _ _
    _ = a + b * ‖q i‖ := by
      rw [norm_mul, Complex.norm_of_nonneg ha, Complex.norm_of_nonneg hb]
    _ ≤ a + b * k := add_le_add_right (mul_le_mul_of_nonneg_left (hbound i) hb) a

/-- The weighted integral of an affine function is given by its first beta moment. -/
private lemma weightedAffine_integral (s : ℕ) (hs : 0 < s) (a b : ℝ) :
    (s : ℝ) * (∫ t : ℝ in 0..1, t ^ (s - 1) * (a + b * t)) =
      a + b * (s : ℝ) / ((s : ℝ) + 1) := by
  -- Expand the affine function and integrate its two monomials.
  have hsR : (s : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hs.ne'
  have hpred : ((s - 1 : ℕ) : ℝ) + 1 = s := by
    exact_mod_cast Nat.sub_add_cancel hs
  have hpow (t : ℝ) : t ^ (s - 1) * (a + b * t) = a * t ^ (s - 1) + b * t ^ s := by
    have hsucc : t ^ s = t ^ (s - 1) * t := by
      rw [← pow_succ, Nat.sub_add_cancel hs]
    rw [hsucc]
    ring
  have hfirst : IntervalIntegrable (fun t : ℝ ↦ a * t ^ (s - 1))
      MeasureTheory.volume 0 1 := by
    apply Continuous.intervalIntegrable
    fun_prop
  have hsecond : IntervalIntegrable (fun t : ℝ ↦ b * t ^ s)
      MeasureTheory.volume 0 1 := by
    apply Continuous.intervalIntegrable
    fun_prop
  simp_rw [hpow]
  rw [intervalIntegral.integral_add hfirst hsecond,
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
    integral_pow, integral_pow]
  simp only [one_pow, Nat.sub_add_cancel hs, zero_pow hs.ne',
    zero_pow (Nat.succ_ne_zero _), sub_zero, hpred]
  field_simp

/-- One reciprocal factor cannot attain the polar moment lower bound inside the unit interval. -/
private lemma weightedPolar_single_lt_one {ι : Type*} [Fintype ι]
    (s : ℕ) (q : ι → ℂ) (a : ℝ) (hs : 0 < s) (hn : Fintype.card ι = 1)
    (ha0 : 0 < a) (ha1 : a < 1)
    (hq : ∀ i, ‖q i‖ ≤ ((s : ℝ) + 1) / (2 * (s : ℝ))) :
    (s : ℝ) * (∫ t : ℝ in 0..1, t ^ (s - 1) *
      ‖∏ i, ((a : ℂ) + ((1 - a ^ 2) * t : ℝ) * q i)‖) < 1 := by
  -- The triangle bound leaves only an affine moment, equal to a+(1-a²)/2.
  have hsR : (0 : ℝ) < s := Nat.cast_pos.mpr hs
  have hdelta : 0 ≤ 1 - a ^ 2 := by nlinarith
  have hleft : IntervalIntegrable (fun t : ℝ ↦ t ^ (s - 1) *
      ‖∏ i, ((a : ℂ) + ((1 - a ^ 2) * t : ℝ) * q i)‖) MeasureTheory.volume 0 1 := by
    apply Continuous.intervalIntegrable
    fun_prop
  have hright : IntervalIntegrable (fun t : ℝ ↦ t ^ (s - 1) *
      (a + ((1 - a ^ 2) * ((s : ℝ) + 1) / (2 * (s : ℝ))) * t))
      MeasureTheory.volume 0 1 := by
    apply Continuous.intervalIntegrable
    fun_prop
  have hpoint (t : ℝ) (ht : t ∈ Set.Icc (0 : ℝ) 1) :
      t ^ (s - 1) * ‖∏ i, ((a : ℂ) + ((1 - a ^ 2) * t : ℝ) * q i)‖ ≤
        t ^ (s - 1) * (a + ((1 - a ^ 2) * ((s : ℝ) + 1) / (2 * (s : ℝ))) * t) := by
    have hb : 0 ≤ (1 - a ^ 2) * t := mul_nonneg hdelta ht.1
    have h := normAffineProduct_le_power q a ((1 - a ^ 2) * t)
      (((s : ℝ) + 1) / (2 * (s : ℝ))) ha0.le hb hq
    rw [hn, pow_one] at h
    apply mul_le_mul_of_nonneg_left _ (pow_nonneg ht.1 _)
    simpa only [div_eq_mul_inv, mul_assoc, mul_comm, mul_left_comm] using h
  have hintegral := intervalIntegral.integral_mono_on (zero_le_one : (0 : ℝ) ≤ 1)
    hleft hright hpoint
  have hscaled := mul_le_mul_of_nonneg_left hintegral hsR.le
  rw [weightedAffine_integral s hs] at hscaled
  have hvalue : a + ((1 - a ^ 2) * ((s : ℝ) + 1) / (2 * (s : ℝ))) *
      (s : ℝ) / ((s : ℝ) + 1) = a + (1 - a ^ 2) / 2 := by
    field_simp
  rw [hvalue] at hscaled
  have hgap : a + (1 - a ^ 2) / 2 < 1 := by
    nlinarith [sq_pos_of_pos (sub_pos.mpr ha1)]
  exact hscaled.trans_lt hgap

/-- The beta integral of a natural monomial is a reciprocal integer. -/
private lemma weightedMonomial_integral (s m : ℕ) (hs : 0 < s) :
    (∫ t : ℝ in 0..1, t ^ (s - 1) * t ^ m) = 1 / (s + m : ℝ) := by
  -- Combine the powers before using the monomial antiderivative.
  have hexp : s - 1 + m + 1 = s + m := by omega
  have hpos : 0 < s + m := by omega
  have hcast : ((s - 1 : ℕ) : ℝ) + (m : ℝ) + 1 = (s + m : ℝ) := by
    have hpred : ((s - 1 : ℕ) : ℝ) + 1 = s := by
      exact_mod_cast Nat.sub_add_cancel hs
    linarith
  simp_rw [← pow_add]
  rw [integral_pow]
  simp only [one_pow, hexp, zero_pow hpos.ne', sub_zero, Nat.cast_add]
  rw [hcast]

/-- The second beta moment of an affine function is an explicit quadratic. -/
private lemma weightedQuadratic_integral (s : ℕ) (hs : 0 < s) (a b : ℝ) :
    (s : ℝ) * (∫ t : ℝ in 0..1, t ^ (s - 1) * (a + b * t) ^ 2) =
      a ^ 2 + 2 * a * b * s / ((s : ℝ) + 1) + b ^ 2 * s / ((s : ℝ) + 2) := by
  -- Integrate the three terms separately; only the constant term needs cancellation.
  have hpoint (t : ℝ) : t ^ (s - 1) * (a + b * t) ^ 2 =
      a ^ 2 * (t ^ (s - 1) * t ^ 0) +
      2 * a * b * (t ^ (s - 1) * t ^ 1) +
      b ^ 2 * (t ^ (s - 1) * t ^ 2) := by ring
  have hi (c : ℝ) (m : ℕ) : IntervalIntegrable
      (fun t : ℝ ↦ c * (t ^ (s - 1) * t ^ m)) MeasureTheory.volume 0 1 := by
    apply Continuous.intervalIntegrable
    fun_prop
  simp_rw [hpoint]
  rw [intervalIntegral.integral_add ((hi _ _).add (hi _ _)) (hi _ _),
    intervalIntegral.integral_add (hi _ _) (hi _ _)]
  simp only [intervalIntegral.integral_const_mul, weightedMonomial_integral s _ hs,
    Nat.cast_zero, Nat.cast_one, Nat.cast_ofNat, add_zero]
  have hsR : (s : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hs.ne'
  field_simp

/-- Two reciprocal factors give a polar moment strictly smaller than one in the disk interior. -/
private lemma weightedPolar_pair_lt_one {ι : Type*} [Fintype ι]
    (s : ℕ) (q : ι → ℂ) (a : ℝ) (hs : 0 < s) (hn : Fintype.card ι = 2)
    (ha0 : 0 < a) (ha1 : a < 1)
    (hq : ∀ i, ‖q i‖ ≤ ((s : ℝ) + 1) / (2 * (s : ℝ))) :
    (s : ℝ) * (∫ t : ℝ in 0..1, t ^ (s - 1) *
      ‖∏ i, ((a : ℂ) + ((1 - a ^ 2) * t : ℝ) * q i)‖) < 1 := by
  -- The product triangle bound reduces the problem to its exact second beta moment.
  have hsR : (0 : ℝ) < s := Nat.cast_pos.mpr hs
  have hdelta : 0 ≤ 1 - a ^ 2 := by nlinarith
  have hleft : IntervalIntegrable (fun t : ℝ ↦ t ^ (s - 1) *
      ‖∏ i, ((a : ℂ) + ((1 - a ^ 2) * t : ℝ) * q i)‖)
      MeasureTheory.volume 0 1 := by
    apply Continuous.intervalIntegrable
    fun_prop
  have hright : IntervalIntegrable (fun t : ℝ ↦ t ^ (s - 1) *
      (a + ((1 - a ^ 2) * ((s : ℝ) + 1) / (2 * (s : ℝ))) * t) ^ 2)
      MeasureTheory.volume 0 1 := by
    apply Continuous.intervalIntegrable
    fun_prop
  have hpoint (t : ℝ) (ht : t ∈ Set.Icc (0 : ℝ) 1) :
      t ^ (s - 1) * ‖∏ i, ((a : ℂ) + ((1 - a ^ 2) * t : ℝ) * q i)‖ ≤
      t ^ (s - 1) *
        (a + ((1 - a ^ 2) * ((s : ℝ) + 1) / (2 * (s : ℝ))) * t) ^ 2 := by
    have hb : 0 ≤ (1 - a ^ 2) * t := mul_nonneg hdelta ht.1
    have h := normAffineProduct_le_power q a ((1 - a ^ 2) * t)
      (((s : ℝ) + 1) / (2 * (s : ℝ))) ha0.le hb hq
    rw [hn] at h
    apply mul_le_mul_of_nonneg_left _ (pow_nonneg ht.1 _)
    simpa only [div_eq_mul_inv, mul_assoc, mul_comm, mul_left_comm] using h
  have hscaled := mul_le_mul_of_nonneg_left
    (intervalIntegral.integral_mono_on (zero_le_one : (0 : ℝ) ≤ 1) hleft hright hpoint) hsR.le
  rw [weightedQuadratic_integral s hs] at hscaled
  have hvalue : a ^ 2 +
      2 * a * ((1 - a ^ 2) * ((s : ℝ) + 1) / (2 * (s : ℝ))) * s / ((s : ℝ) + 1) +
      ((1 - a ^ 2) * ((s : ℝ) + 1) / (2 * (s : ℝ))) ^ 2 * s / ((s : ℝ) + 2) ≤
      a ^ 2 + a * (1 - a ^ 2) + (1 - a ^ 2) ^ 2 / 3 := by
    have hden : 0 < 4 * (s : ℝ) * ((s : ℝ) + 2) := by positivity
    have hsone : (1 : ℝ) ≤ s := Nat.one_le_cast.mpr hs
    have hcoeff : 0 ≤ (s : ℝ) ^ 2 + 2 * s - 3 := by nlinarith
    have hprod := mul_nonneg (sq_nonneg (1 - a ^ 2)) hcoeff
    apply (le_of_mul_le_mul_right ?_ hden)
    field_simp
    nlinarith [hprod]
  have hgap : a ^ 2 + a * (1 - a ^ 2) + (1 - a ^ 2) ^ 2 / 3 < 1 := by
    have htwo : a < 2 := ha1.trans one_lt_two
    have hpositive := mul_pos (sq_pos_of_pos (sub_pos.mpr ha1))
      (mul_pos (add_pos ha0 zero_lt_one) (sub_pos.mpr htwo))
    nlinarith [hpositive]
  exact (hscaled.trans hvalue).trans_lt hgap

/-- The signed polynomial kernel for the beta Stein covariance identity. -/
private def betaCovarianceKernel (s : ℕ) (t : ℝ) : ℝ :=
  (((s : ℝ) + 1) * t - 1) * t ^ s * (1 - t)

/-- The beta covariance kernel has an explicit polynomial derivative. -/
private lemma hasDerivAt_betaCovarianceKernel (s : ℕ) (hs : 0 < s) (t : ℝ) :
    HasDerivAt (betaCovarianceKernel s)
      ((((s : ℝ) + 1) * ((s : ℝ) + 2) * t * (1 - t) - s) * t ^ (s - 1)) t := by
  -- Differentiate the three factors, then collect the common monomial.
  have hpow : t ^ s = t ^ (s - 1) * t := by
    rw [← pow_succ, Nat.sub_add_cancel hs]
  have hleft := ((hasDerivAt_id t).const_mul ((s : ℝ) + 1)).sub_const 1
  have hright := (hasDerivAt_id t).const_sub 1
  apply ((hleft.mul ((hasDerivAt_id t).pow s)).mul hright).congr_deriv
  simp only [Pi.pow_apply, Pi.mul_apply, id_eq, mul_one, hpow]
  ring

/-- The integral of the beta covariance kernel is nonnegative for positive weights. -/
private lemma integral_betaCovarianceKernel (s : ℕ) (hs : 0 < s) :
    (∫ t : ℝ in 0..1, betaCovarianceKernel s t) =
      ((s : ℝ) - 1) / (((s : ℝ) + 1) * ((s : ℝ) + 3)) := by
  -- Its three monomials have elementary integrals.
  have hpoint (t : ℝ) : betaCovarianceKernel s t =
      ((s : ℝ) + 2) * t ^ (s + 1) - t ^ s - ((s : ℝ) + 1) * t ^ (s + 2) := by
    unfold betaCovarianceKernel
    simp only [pow_succ]
    ring
  have hi (c : ℝ) (m : ℕ) : IntervalIntegrable (fun t : ℝ ↦ c * t ^ m)
      MeasureTheory.volume 0 1 := by
    apply Continuous.intervalIntegrable
    fun_prop
  have him : IntervalIntegrable (fun t : ℝ ↦ t ^ s) MeasureTheory.volume 0 1 := by
    apply Continuous.intervalIntegrable
    fun_prop
  simp_rw [hpoint]
  rw [intervalIntegral.integral_sub ((hi _ _).sub him) (hi _ _),
    intervalIntegral.integral_sub (hi _ _) him,
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
    integral_pow, integral_pow, integral_pow]
  simp only [one_pow, zero_pow (Nat.succ_ne_zero _), sub_zero,
    Nat.cast_add, Nat.cast_one, Nat.cast_ofNat]
  field_simp
  ring

/-- A nondecreasing derivative has nonnegative integral against the beta covariance kernel. -/
private lemma integral_betaCovarianceKernel_mul_nonneg (s : ℕ) (hs : 0 < s)
    (d : ℝ → ℝ) (hd : Continuous d) (hmono : MonotoneOn d (Set.Icc 0 1))
    (hd0 : 0 ≤ d (1 / ((s : ℝ) + 1))) :
    0 ≤ ∫ t : ℝ in 0..1, betaCovarianceKernel s t * d t := by
  -- Subtract the value at the sign-change point, making the integrand nonnegative.
  have hsR : (1 : ℝ) ≤ s := Nat.one_le_cast.mpr hs
  have hden : 0 < (s : ℝ) + 1 := by positivity
  have hc : 1 / ((s : ℝ) + 1) ∈ Set.Icc (0 : ℝ) 1 := by
    constructor
    · positivity
    · rw [div_le_iff₀ hden]
      linarith
  have hpoint (t : ℝ) (ht : t ∈ Set.Icc (0 : ℝ) 1) :
      0 ≤ betaCovarianceKernel s t * (d t - d (1 / ((s : ℝ) + 1))) := by
    by_cases htc : t ≤ 1 / ((s : ℝ) + 1)
    · have hlinear : ((s : ℝ) + 1) * t - 1 ≤ 0 := by
        have h := (le_div_iff₀ hden).mp htc
        nlinarith
      have hkernel : betaCovarianceKernel s t ≤ 0 :=
        mul_nonpos_of_nonpos_of_nonneg
          (mul_nonpos_of_nonpos_of_nonneg hlinear (pow_nonneg ht.1 _)) (sub_nonneg.mpr ht.2)
      exact mul_nonneg_of_nonpos_of_nonpos hkernel (sub_nonpos.mpr (hmono ht hc htc))
    · have hct : 1 / ((s : ℝ) + 1) ≤ t := le_of_not_ge htc
      have hlinear : 0 ≤ ((s : ℝ) + 1) * t - 1 := by
        have h := (div_le_iff₀ hden).mp hct
        nlinarith
      have hkernel : 0 ≤ betaCovarianceKernel s t :=
        mul_nonneg (mul_nonneg hlinear (pow_nonneg ht.1 _)) (sub_nonneg.mpr ht.2)
      exact mul_nonneg hkernel (sub_nonneg.mpr (hmono hc ht hct))
  have hnonneg := intervalIntegral.integral_nonneg (μ := MeasureTheory.volume)
    (zero_le_one : (0 : ℝ) ≤ 1) hpoint
  have hkc : Continuous (betaCovarianceKernel s) := by
    unfold betaCovarianceKernel
    fun_prop
  have hfirst : IntervalIntegrable (fun t ↦ betaCovarianceKernel s t * d t)
      MeasureTheory.volume 0 1 := (hkc.mul hd).intervalIntegrable 0 1
  have hsecond := (hkc.mul_const (d (1 / ((s : ℝ) + 1)))).intervalIntegrable
    (μ := MeasureTheory.volume) (a := 0) (b := 1)
  simp_rw [mul_sub] at hnonneg
  rw [intervalIntegral.integral_sub hfirst hsecond, intervalIntegral.integral_mul_const,
    integral_betaCovarianceKernel s hs] at hnonneg
  have hmass : 0 ≤ ((s : ℝ) - 1) / (((s : ℝ) + 1) * ((s : ℝ) + 3)) := by positivity
  exact le_trans (mul_nonneg hmass hd0) (sub_nonneg.mp hnonneg)

/-- The beta Stein kernel has nonpositive covariance with an increasing convex function. -/
private lemma betaSteinCovariance_le (s : ℕ) (hs : 0 < s) (h d : ℝ → ℝ)
    (hh : Continuous h) (hd : Continuous d) (hderiv : ∀ t, HasDerivAt h (d t) t)
    (hmono : MonotoneOn d (Set.Icc 0 1)) (hd0 : 0 ≤ d (1 / ((s : ℝ) + 1))) :
    (s : ℝ) * (∫ t : ℝ in 0..1,
      t ^ (s - 1) * (((s : ℝ) + 1) / (s : ℝ) ^ 2 * t * (1 - t)) * h t) ≤
      1 / ((s : ℝ) * ((s : ℝ) + 2)) *
        ((s : ℝ) * ∫ t : ℝ in 0..1, t ^ (s - 1) * h t) := by
  -- Integration by parts turns the covariance into the negative signed-kernel integral.
  have hsR : (0 : ℝ) < s := Nat.cast_pos.mpr hs
  have hk : Continuous (betaCovarianceKernel s) := by
    unfold betaCovarianceKernel
    fun_prop
  have hk' : Continuous (fun t : ℝ ↦
      ((((s : ℝ) + 1) * ((s : ℝ) + 2) * t * (1 - t) - s) * t ^ (s - 1))) := by
    fun_prop
  have hparts := intervalIntegral.integral_deriv_mul_eq_sub_of_hasDerivAt
    hh.continuousOn hk.continuousOn (fun t _ ↦ hderiv t)
    (fun t _ ↦ hasDerivAt_betaCovarianceKernel s hs t)
    (hd.intervalIntegrable (μ := MeasureTheory.volume) (a := 0) (b := 1))
    (hk'.intervalIntegrable (μ := MeasureTheory.volume) (a := 0) (b := 1))
  have hfirst : IntervalIntegrable (fun t ↦ d t * betaCovarianceKernel s t)
      MeasureTheory.volume 0 1 := (hd.mul hk).intervalIntegrable 0 1
  have hsecond : IntervalIntegrable (fun t ↦ h t *
      ((((s : ℝ) + 1) * ((s : ℝ) + 2) * t * (1 - t) - s) * t ^ (s - 1)))
      MeasureTheory.volume 0 1 := (hh.mul hk').intervalIntegrable 0 1
  rw [intervalIntegral.integral_add hfirst hsecond] at hparts
  have hend0 : betaCovarianceKernel s 0 = 0 := by
    simp only [betaCovarianceKernel, zero_pow hs.ne', mul_zero, zero_mul]
  have hend1 : betaCovarianceKernel s 1 = 0 := by
    simp only [betaCovarianceKernel, sub_self, mul_zero]
  rw [hend0, hend1, mul_zero, mul_zero, sub_zero] at hparts
  have hnonneg := integral_betaCovarianceKernel_mul_nonneg s hs d hd hmono hd0
  have hswap : (∫ t : ℝ in 0..1, d t * betaCovarianceKernel s t) =
      ∫ t : ℝ in 0..1, betaCovarianceKernel s t * d t := by
    apply intervalIntegral.integral_congr
    intro t _
    exact mul_comm _ _
  have hbound : (∫ t : ℝ in 0..1,
      h t * ((((s : ℝ) + 1) * ((s : ℝ) + 2) * t * (1 - t) - s) * t ^ (s - 1))) ≤ 0 := by
    rw [hswap] at hparts
    linarith
  have hpoint (t : ℝ) :
      h t * ((((s : ℝ) + 1) * ((s : ℝ) + 2) * t * (1 - t) - s) * t ^ (s - 1)) =
      (s : ℝ) ^ 2 * ((s : ℝ) + 2) *
        (t ^ (s - 1) * (((s : ℝ) + 1) / (s : ℝ) ^ 2 * t * (1 - t)) * h t) -
        s * (t ^ (s - 1) * h t) := by
    field_simp
  have hi : IntervalIntegrable (fun t : ℝ ↦ t ^ (s - 1) *
      (((s : ℝ) + 1) / (s : ℝ) ^ 2 * t * (1 - t)) * h t) MeasureTheory.volume 0 1 := by
    apply Continuous.intervalIntegrable
    fun_prop
  have hj : IntervalIntegrable (fun t : ℝ ↦ t ^ (s - 1) * h t)
      MeasureTheory.volume 0 1 := by
    apply Continuous.intervalIntegrable
    fun_prop
  simp_rw [hpoint] at hbound
  rw [intervalIntegral.integral_sub (hi.const_mul _) (hj.const_mul _),
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul] at hbound
  have hden : 0 < (s : ℝ) * ((s : ℝ) + 2) := by positivity
  rw [one_div, ← div_eq_inv_mul]
  apply (le_div_iff₀ hden).mpr
  nlinarith [hbound]

/-- The beta-weighted moment of an affine function of the centered beta variable. -/
private noncomputable def betaAffineMoment (s p : ℕ) (A B : ℝ) : ℝ :=
  (s : ℝ) * ∫ t : ℝ in 0..1,
    t ^ (s - 1) * (A + B * (((s : ℝ) + 1) / s * t - 1)) ^ p

/-- The centered beta variable satisfies its Stein integration identity. -/
private lemma betaSteinIdentity (s : ℕ) (hs : 0 < s) (h d : ℝ → ℝ)
    (hh : Continuous h) (hd : Continuous d) (hderiv : ∀ t, HasDerivAt h (d t) t) :
    (s : ℝ) * (∫ t : ℝ in 0..1,
      t ^ (s - 1) * (((s : ℝ) + 1) / s * t - 1) * h t) =
      ∫ t : ℝ in 0..1, t ^ s * (1 - t) * d t := by
  -- The density times the centered variable is the negative derivative of the Stein kernel.
  have hsR : (s : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hs.ne'
  have hpow (t : ℝ) : t ^ s = t ^ (s - 1) * t := by
    rw [← pow_succ, Nat.sub_add_cancel hs]
  have hk (t : ℝ) : HasDerivAt (fun t : ℝ ↦ t ^ s * (1 - t))
      (-(s : ℝ) * (t ^ (s - 1) * (((s : ℝ) + 1) / s * t - 1))) t := by
    apply (((hasDerivAt_id t).pow s).mul ((hasDerivAt_id t).const_sub 1)).congr_deriv
    simp only [Pi.pow_apply, id_eq, mul_one, hpow]
    field_simp
    ring
  have hkernel : Continuous (fun t : ℝ ↦ t ^ s * (1 - t)) := by fun_prop
  have hkd : Continuous (fun t : ℝ ↦
      -(s : ℝ) * (t ^ (s - 1) * (((s : ℝ) + 1) / s * t - 1))) := by fun_prop
  have hparts := intervalIntegral.integral_deriv_mul_eq_sub_of_hasDerivAt
    hkernel.continuousOn hh.continuousOn (fun t _ ↦ hk t) (fun t _ ↦ hderiv t)
    (hkd.intervalIntegrable (μ := MeasureTheory.volume) (a := 0) (b := 1))
    (hd.intervalIntegrable (μ := MeasureTheory.volume) (a := 0) (b := 1))
  have hi : IntervalIntegrable (fun t : ℝ ↦
      -(s : ℝ) * (t ^ (s - 1) * (((s : ℝ) + 1) / s * t - 1)) * h t)
      MeasureTheory.volume 0 1 := (hkd.mul hh).intervalIntegrable 0 1
  have hj : IntervalIntegrable (fun t : ℝ ↦ t ^ s * (1 - t) * d t)
      MeasureTheory.volume 0 1 := (hkernel.mul hd).intervalIntegrable 0 1
  rw [intervalIntegral.integral_add hi hj] at hparts
  simp only [one_pow, sub_self, mul_zero, zero_mul, zero_pow hs.ne', sub_zero] at hparts
  simp_rw [mul_assoc] at hparts
  rw [intervalIntegral.integral_const_mul] at hparts
  simp only [mul_assoc]
  linarith

/-- Nonnegative powers of an increasing affine function have nonpositive Stein covariance. -/
private lemma betaAffinePowerCovariance_le (s m : ℕ) (hs : 0 < s)
    (A B : ℝ) (hB : 0 ≤ B) (hAB : B ≤ A) :
    (s : ℝ) * (∫ t : ℝ in 0..1,
    t ^ (s - 1) * (((s : ℝ) + 1) / (s : ℝ) ^ 2 * t * (1 - t)) *
      (A + B * (((s : ℝ) + 1) / s * t - 1)) ^ m) ≤
      1 / ((s : ℝ) * ((s : ℝ) + 2)) *
        betaAffineMoment s m A B := by
  -- The derivative is nonnegative and increasing on the support.
  have hsR : (0 : ℝ) < s := Nat.cast_pos.mpr hs
  let c : ℝ := ((s : ℝ) + 1) / s
  have hc : 0 ≤ c := by positivity
  have hbase (t : ℝ) (ht : 0 ≤ t) : 0 ≤ A + B * (c * t - 1) := by
    nlinarith [mul_nonneg hB (mul_nonneg hc ht)]
  have hderiv (t : ℝ) : HasDerivAt (fun t : ℝ ↦ (A + B * (c * t - 1)) ^ m)
      ((m : ℝ) * (A + B * (c * t - 1)) ^ (m - 1) * (B * c)) t := by
    simpa only [Pi.pow_apply, id_eq, mul_one] using!
      (((((hasDerivAt_id t).const_mul c).sub_const 1).const_mul B).const_add A).pow m
  have hh : Continuous (fun t : ℝ ↦ (A + B * (c * t - 1)) ^ m) := by fun_prop
  have hd : Continuous (fun t : ℝ ↦
      (m : ℝ) * (A + B * (c * t - 1)) ^ (m - 1) * (B * c)) := by fun_prop
  apply betaSteinCovariance_le s hs _ _ hh hd hderiv
  · intro t ht u hu htu
    have hlinear : A + B * (c * t - 1) ≤ A + B * (c * u - 1) := by
      nlinarith [mul_nonneg (mul_nonneg hB hc) (sub_nonneg.mpr htu)]
    exact mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (hbase t ht.1) hlinear _)
        (Nat.cast_nonneg m))
      (mul_nonneg hB hc)
  · have ht : 0 ≤ 1 / ((s : ℝ) + 1) := by positivity
    exact mul_nonneg (mul_nonneg (Nat.cast_nonneg m) (pow_nonneg (hbase _ ht) _))
      (mul_nonneg hB hc)

/-- Centered affine beta moments are integrals against the Stein kernel. -/
private lemma betaAffineSteinIdentity (s m : ℕ) (hs : 0 < s) (A B : ℝ) :
    (s : ℝ) * (∫ t : ℝ in 0..1,
      t ^ (s - 1) * (((s : ℝ) + 1) / s * t - 1) *
        (A + B * (((s : ℝ) + 1) / s * t - 1)) ^ (m + 1)) =
      ((m : ℝ) + 1) * B * ((s : ℝ) * ∫ t : ℝ in 0..1,
        t ^ (s - 1) * (((s : ℝ) + 1) / (s : ℝ) ^ 2 * t * (1 - t)) *
          (A + B * (((s : ℝ) + 1) / s * t - 1)) ^ m) := by
  -- Differentiate the affine power and apply the centered Stein identity.
  let c : ℝ := ((s : ℝ) + 1) / s
  let f : ℝ → ℝ := fun t ↦ A + B * (c * t - 1)
  have hf : Continuous f := by fun_prop
  have hd (t : ℝ) : HasDerivAt (fun t ↦ f t ^ (m + 1))
      (((m : ℝ) + 1) * f t ^ m * (B * c)) t := by
    simpa only [Pi.pow_apply, Nat.cast_add, Nat.cast_one, Nat.add_sub_cancel, id_eq, mul_one] using!
      (((((hasDerivAt_id t).const_mul c).sub_const 1).const_mul B).const_add A).pow (m + 1)
  have hdc : Continuous (fun t : ℝ ↦ ((m : ℝ) + 1) * f t ^ m * (B * c)) := by fun_prop
  have hstein := betaSteinIdentity s hs _ _ (hf.pow (m + 1)) hdc hd
  have hscale (t : ℝ) : t ^ s * (1 - t) *
      (((m : ℝ) + 1) * f t ^ m * (B * c)) =
      ((m : ℝ) + 1) * B * ((s : ℝ) *
        (t ^ (s - 1) * (((s : ℝ) + 1) / (s : ℝ) ^ 2 * t * (1 - t)) * f t ^ m)) := by
    have hsR : (s : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hs.ne'
    have hpow : t ^ s = t ^ (s - 1) * t := by
      rw [← pow_succ, Nat.sub_add_cancel hs]
    rw [hpow]
    dsimp [c]
    field_simp
  simp_rw [hscale] at hstein
  simp only [Pi.pow_apply, intervalIntegral.integral_const_mul] at hstein
  exact hstein

/-- Consecutive affine beta moments satisfy the Gaussian moment recurrence as an inequality. -/
private lemma betaAffineMoment_recurrence (s m : ℕ) (hs : 0 < s)
    (A B : ℝ) (hB : 0 ≤ B) (hAB : B ≤ A) :
    betaAffineMoment s (m + 2) A B ≤ A * betaAffineMoment s (m + 1) A B +
      ((m : ℝ) + 1) * B ^ 2 / ((s : ℝ) * ((s : ℝ) + 2)) *
        betaAffineMoment s m A B := by
  -- Split off one affine factor and bound its centered part by the Stein covariance.
  let c : ℝ := ((s : ℝ) + 1) / s
  let f : ℝ → ℝ := fun t ↦ A + B * (c * t - 1)
  have hstein := betaAffineSteinIdentity s m hs A B
  have hi (p : ℕ) : IntervalIntegrable (fun t : ℝ ↦ t ^ (s - 1) * f t ^ p)
      MeasureTheory.volume 0 1 := by
    apply Continuous.intervalIntegrable
    fun_prop
  have hj : IntervalIntegrable (fun t : ℝ ↦
      t ^ (s - 1) * (c * t - 1) * f t ^ (m + 1)) MeasureTheory.volume 0 1 := by
    apply Continuous.intervalIntegrable
    fun_prop
  have hsplit (t : ℝ) : t ^ (s - 1) * f t ^ (m + 2) =
      A * (t ^ (s - 1) * f t ^ (m + 1)) +
        B * (t ^ (s - 1) * (c * t - 1) * f t ^ (m + 1)) := by
    dsimp [f]
    simp only [pow_succ]
    ring
  have hscaled := congrArg (fun z : ℝ ↦ B * z) hstein
  have hcov := betaAffinePowerCovariance_le s m hs A B hB hAB
  have hcoef : 0 ≤ ((m : ℝ) + 1) * B ^ 2 := by positivity
  have hbound := mul_le_mul_of_nonneg_left hcov hcoef
  unfold betaAffineMoment
  rw [intervalIntegral.integral_congr (fun t _ ↦ hsplit t)]
  rw [intervalIntegral.integral_add ((hi _).const_mul A) (hj.const_mul B),
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul]
  dsimp [f, c, betaAffineMoment] at hscaled hbound ⊢
  linear_combination hbound + hscaled

/-- The zeroth affine beta moment is one. -/
private lemma betaAffineMoment_zero (s : ℕ) (hs : 0 < s) (A B : ℝ) :
    betaAffineMoment s 0 A B = 1 := by
  -- The beta density has total mass one.
  have hsR : (s : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hs.ne'
  have hmoment := weightedMonomial_integral s 0 hs
  simp only [pow_zero, Nat.cast_zero, add_zero] at hmoment
  unfold betaAffineMoment
  simp only [pow_zero]
  rw [hmoment]
  exact mul_one_div_cancel hsR

/-- The first affine beta moment equals its constant coefficient. -/
private lemma betaAffineMoment_one (s : ℕ) (hs : 0 < s) (A B : ℝ) :
    betaAffineMoment s 1 A B = A := by
  -- Centering cancels the linear contribution of the beta variable.
  have hsR : (s : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hs.ne'
  have hpoint (t : ℝ) : A + B * (((s : ℝ) + 1) / s * t - 1) =
      (A - B) + (B * ((s : ℝ) + 1) / s) * t := by ring
  unfold betaAffineMoment
  simp only [pow_one, hpoint]
  rw [weightedAffine_integral s hs]
  field_simp
  ring

/-- The second affine beta moment is its squared mean plus its variance. -/
private lemma betaAffineMoment_two (s : ℕ) (hs : 0 < s) (A B : ℝ) :
    betaAffineMoment s 2 A B = A ^ 2 + B ^ 2 / ((s : ℝ) * ((s : ℝ) + 2)) := by
  -- Substitute the affine change of coordinates into the explicit second beta moment.
  have hsR : (s : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hs.ne'
  have hpoint (t : ℝ) : A + B * (((s : ℝ) + 1) / s * t - 1) =
      (A - B) + (B * ((s : ℝ) + 1) / s) * t := by ring
  unfold betaAffineMoment
  simp only [hpoint]
  rw [weightedQuadratic_integral s hs]
  field_simp
  ring

/-- A normalized nonnegative integral satisfies the concave power mean inequality. -/
private lemma integral_weighted_rpow_le (w f : ℝ → ℝ) (hw : Continuous w)
    (hf : Continuous f) (hw0 : ∀ t ∈ Set.Icc (0 : ℝ) 1, 0 ≤ w t)
    (hf0 : ∀ t ∈ Set.Icc (0 : ℝ) 1, 0 ≤ f t)
    (hmass : (∫ t : ℝ in 0..1, w t) = 1)
    (hpos : 0 < ∫ t : ℝ in 0..1, w t * f t)
    (θ : ℝ) (hθ0 : 0 ≤ θ) (hθ1 : θ ≤ 1) :
    (∫ t : ℝ in 0..1, w t * (f t) ^ θ) ≤
      (∫ t : ℝ in 0..1, w t * f t) ^ θ := by
  -- Integrate the weighted arithmetic-geometric mean inequality at the mean of f.
  let I : ℝ := ∫ t : ℝ in 0..1, w t * f t
  have hweights : θ + (1 - θ) = 1 := by ring
  have hpower : Continuous (fun t ↦ (f t) ^ θ) := by fun_prop
  have hi := (hw.mul hpower).mul_const (I ^ (1 - θ))
  have hj := ((hw.mul hf).const_mul θ).add (hw.mul_const ((1 - θ) * I))
  have hpoint (t : ℝ) (ht : t ∈ Set.Icc (0 : ℝ) 1) :
      (w t * (f t) ^ θ) * I ^ (1 - θ) ≤ θ * (w t * f t) + w t * ((1 - θ) * I) := by
    have h := mul_le_mul_of_nonneg_left
      (Real.geom_mean_le_arith_mean2_weighted hθ0 (sub_nonneg.mpr hθ1)
        (hf0 t ht) hpos.le hweights) (hw0 t ht)
    nlinarith only [h]
  have hbound := intervalIntegral.integral_mono_on (zero_le_one : (0 : ℝ) ≤ 1)
    (hi.intervalIntegrable (μ := MeasureTheory.volume) (a := 0) (b := 1))
    (hj.intervalIntegrable (μ := MeasureTheory.volume) (a := 0) (b := 1)) hpoint
  simp only [Pi.mul_apply, Pi.add_apply] at hbound
  have hleft : IntervalIntegrable (fun t ↦ θ * (w t * f t))
      MeasureTheory.volume 0 1 := ((hw.mul hf).const_mul θ).intervalIntegrable 0 1
  have hright : IntervalIntegrable (fun t ↦ w t * ((1 - θ) * I))
      MeasureTheory.volume 0 1 := (hw.mul_const ((1 - θ) * I)).intervalIntegrable 0 1
  rw [intervalIntegral.integral_mul_const,
    intervalIntegral.integral_add hleft hright,
    intervalIntegral.integral_const_mul, intervalIntegral.integral_mul_const, hmass,
    one_mul] at hbound
  have hpowerI : I ^ θ * I ^ (1 - θ) = I := by
    rw [← Real.rpow_add hpos, hweights, Real.rpow_one]
  apply (mul_le_mul_iff_left₀ (Real.rpow_pos_of_pos hpos (1 - θ))).mp
  nlinarith only [hbound, hpowerI]

/-- A continuously varying partial derivative can be integrated over the unit interval. -/
private lemma hasDerivAt_unitIntegral (F D : ℝ × ℝ → ℝ)
    (hF : Continuous F) (hD : Continuous D)
    (hd : ∀ x t, HasDerivAt (fun x ↦ F (x, t)) (D (x, t)) x) (b : ℝ) :
    HasDerivAt (fun x ↦ ∫ t : ℝ in 0..1, F (x, t))
      (∫ t : ℝ in 0..1, D (b, t)) b := by
  -- Compactness supplies one bound on the partial derivative in a neighborhood of b.
  obtain ⟨M, hM⟩ := (isCompact_Icc.prod isCompact_Icc).exists_bound_of_continuousOn
    (s := Set.Icc (b - 1) (b + 1) ×ˢ Set.Icc (0 : ℝ) 1) hD.continuousOn
  have hFx (x : ℝ) : Continuous (fun t ↦ F (x, t)) :=
    hF.comp (continuous_const.prodMk continuous_id)
  have hDx (x : ℝ) : Continuous (fun t ↦ D (x, t)) :=
    hD.comp (continuous_const.prodMk continuous_id)
  have hneighborhood : Set.Ioo (b - 1) (b + 1) ∈ nhds b :=
    Ioo_mem_nhds (sub_one_lt b) (lt_add_one b)
  have hmeas : ∀ᶠ x in nhds b, MeasureTheory.AEStronglyMeasurable
      (fun t ↦ F (x, t)) (MeasureTheory.volume.restrict (Set.uIoc 0 1)) :=
    Filter.Eventually.of_forall (fun x ↦ (hFx x).aestronglyMeasurable)
  have hbound : ∀ᵐ t : ℝ ∂MeasureTheory.volume, t ∈ Set.uIoc (0 : ℝ) 1 →
      ∀ x ∈ Set.Ioo (b - 1) (b + 1), ‖D (x, t)‖ ≤ M := by
    apply Filter.Eventually.of_forall
    intro t ht x hx
    rw [Set.uIoc_of_le (zero_le_one : (0 : ℝ) ≤ 1)] at ht
    exact hM (x, t) ⟨⟨hx.1.le, hx.2.le⟩, ⟨ht.1.le, ht.2⟩⟩
  have hdiff : ∀ᵐ t : ℝ ∂MeasureTheory.volume, t ∈ Set.uIoc (0 : ℝ) 1 →
      ∀ x ∈ Set.Ioo (b - 1) (b + 1), HasDerivAt (fun x ↦ F (x, t)) (D (x, t)) x :=
    Filter.Eventually.of_forall (fun t _ x _ ↦ hd x t)
  exact (intervalIntegral.hasDerivAt_integral_of_dominated_loc_of_deriv_le hneighborhood
    hmeas ((hFx b).intervalIntegrable 0 1) (hDx b).aestronglyMeasurable hbound
    (intervalIntegrable_const (μ := MeasureTheory.volume)) hdiff).2

/-- Affine beta moments are differentiable in the affine coefficient. -/
private lemma betaAffineMoment_hasDerivAt (s p : ℕ) (A B : ℝ) :
    HasDerivAt (fun b ↦ betaAffineMoment s p A b)
      ((p : ℝ) * ((s : ℝ) * ∫ t : ℝ in 0..1,
        t ^ (s - 1) * (((s : ℝ) + 1) / s * t - 1) *
          (A + B * (((s : ℝ) + 1) / s * t - 1)) ^ (p - 1))) B := by
  -- The polynomial partial derivative justifies differentiation under the integral.
  let Y : ℝ → ℝ := fun t ↦ ((s : ℝ) + 1) / s * t - 1
  let F : ℝ × ℝ → ℝ := fun z ↦ z.2 ^ (s - 1) * (A + z.1 * Y z.2) ^ p
  let D : ℝ × ℝ → ℝ := fun z ↦
    z.2 ^ (s - 1) * ((p : ℝ) * (A + z.1 * Y z.2) ^ (p - 1) * Y z.2)
  have hF : Continuous F := by fun_prop
  have hD : Continuous D := by fun_prop
  have hd (b t : ℝ) : HasDerivAt (fun b ↦ F (b, t)) (D (b, t)) b := by
    simpa only [F, D, Pi.pow_apply, id_eq, mul_one, one_mul] using!
      ((((hasDerivAt_id b).mul_const (Y t)).const_add A).pow p).const_mul (t ^ (s - 1))
  have hi := (hasDerivAt_unitIntegral F D hF hD hd B).const_mul (s : ℝ)
  apply hi.congr_deriv
  have hpoint (t : ℝ) : D (B, t) = (p : ℝ) *
      (t ^ (s - 1) * Y t * (A + B * Y t) ^ (p - 1)) := by
    dsimp [D]
    ring
  simp_rw [hpoint]
  rw [intervalIntegral.integral_const_mul]
  dsimp [Y]
  ring

/-- Affine beta moments are positive when the affine function is positive on its support. -/
private lemma betaAffineMoment_pos (s p : ℕ) (hs : 0 < s) (A B : ℝ)
    (hB : 0 ≤ B) (hAB : B < A) : 0 < betaAffineMoment s p A B := by
  -- The affine function is bounded below by the positive constant A - B.
  have hsR : (0 : ℝ) < s := Nat.cast_pos.mpr hs
  have hc : 0 ≤ ((s : ℝ) + 1) / s := by positivity
  have hpoint (t : ℝ) (ht : t ∈ Set.Icc (0 : ℝ) 1) :
      t ^ (s - 1) * (A - B) ^ p ≤
        t ^ (s - 1) * (A + B * (((s : ℝ) + 1) / s * t - 1)) ^ p := by
    have hbase : A - B ≤ A + B * (((s : ℝ) + 1) / s * t - 1) := by
      nlinarith [mul_nonneg hB (mul_nonneg hc ht.1)]
    exact mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (sub_pos.mpr hAB).le hbase _) (pow_nonneg ht.1 _)
  have hleft : Continuous (fun t : ℝ ↦ t ^ (s - 1) * (A - B) ^ p) := by fun_prop
  have hright : Continuous (fun t : ℝ ↦
      t ^ (s - 1) * (A + B * (((s : ℝ) + 1) / s * t - 1)) ^ p) := by fun_prop
  have hbound := mul_le_mul_of_nonneg_left
    (intervalIntegral.integral_mono_on (μ := MeasureTheory.volume)
      (zero_le_one : (0 : ℝ) ≤ 1)
      (hleft.intervalIntegrable 0 1) (hright.intervalIntegrable 0 1) hpoint) hsR.le
  rw [intervalIntegral.integral_mul_const] at hbound
  have hmass := betaAffineMoment_zero s hs A B
  simp only [betaAffineMoment, pow_zero, mul_one] at hmass
  have hconstant : (s : ℝ) * ((∫ t : ℝ in 0..1, t ^ (s - 1)) * (A - B) ^ p) =
      (A - B) ^ p := by rw [← mul_assoc, hmass, one_mul]
  rw [hconstant] at hbound
  exact (pow_pos (sub_pos.mpr hAB) _).trans_le hbound

/-- Affine beta moments increase with their exponent after taking the corresponding root. -/
private lemma betaAffineMoment_powerMean (s m p : ℕ) (hs : 0 < s) (hp : 0 < p)
    (hmp : m ≤ p) (A B : ℝ) (hB : 0 ≤ B) (hAB : B < A) :
    betaAffineMoment s m A B ≤ (betaAffineMoment s p A B) ^ ((m : ℝ) / p) := by
  -- Apply the normalized power mean inequality to the p-th power of the affine function.
  have hsR : (0 : ℝ) < s := Nat.cast_pos.mpr hs
  have hpR : (0 : ℝ) < p := Nat.cast_pos.mpr hp
  let w : ℝ → ℝ := fun t ↦ (s : ℝ) * t ^ (s - 1)
  let f : ℝ → ℝ := fun t ↦ A + B * (((s : ℝ) + 1) / s * t - 1)
  have hw : Continuous w := by fun_prop
  have hf : Continuous (fun t ↦ f t ^ p) := by fun_prop
  have hw0 (t : ℝ) (ht : t ∈ Set.Icc (0 : ℝ) 1) : 0 ≤ w t :=
    mul_nonneg hsR.le (pow_nonneg ht.1 _)
  have hf0 (t : ℝ) (ht : t ∈ Set.Icc (0 : ℝ) 1) : 0 ≤ f t := by
    have hc : 0 ≤ ((s : ℝ) + 1) / s := by positivity
    dsimp [f]
    nlinarith [mul_nonneg hB (mul_nonneg hc ht.1)]
  have hfp (t : ℝ) (ht : t ∈ Set.Icc (0 : ℝ) 1) : 0 ≤ f t ^ p :=
    pow_nonneg (hf0 t ht) _
  have hmass : (∫ t : ℝ in 0..1, w t) = 1 := by
    rw [intervalIntegral.integral_const_mul]
    simpa only [betaAffineMoment, pow_zero, mul_one] using betaAffineMoment_zero s hs A B
  have hpos : 0 < ∫ t : ℝ in 0..1, w t * f t ^ p := by
    simp only [w, mul_assoc, intervalIntegral.integral_const_mul]
    exact betaAffineMoment_pos s p hs A B hB hAB
  have hθ0 : 0 ≤ (m : ℝ) / p := div_nonneg (Nat.cast_nonneg m) hpR.le
  have hθ1 : (m : ℝ) / p ≤ 1 := (div_le_one hpR).mpr (Nat.cast_le.mpr hmp)
  have hbound := integral_weighted_rpow_le w (fun t ↦ f t ^ p) hw hf hw0 hfp
    hmass hpos ((m : ℝ) / p) hθ0 hθ1
  have hpoint (t : ℝ) (ht : t ∈ Set.uIcc (0 : ℝ) 1) :
      (f t ^ p) ^ ((m : ℝ) / p) = f t ^ m := by
    rw [Set.uIcc_of_le (zero_le_one : (0 : ℝ) ≤ 1)] at ht
    rw [← Real.rpow_natCast (f t) p, ← Real.rpow_mul (hf0 t ht),
      mul_div_cancel₀ _ hpR.ne', Real.rpow_natCast]
  rw [intervalIntegral.integral_congr
    (fun t ht ↦ congrArg (fun z : ℝ ↦ w t * z) (hpoint t ht))] at hbound
  simpa only [w, f, mul_assoc, intervalIntegral.integral_const_mul, betaAffineMoment] using hbound

/-- The derivative of an affine beta moment is bounded by a lower moment. -/
private lemma betaAffineMoment_deriv_le (s p : ℕ) (hs : 0 < s) (hp : 3 ≤ p)
    (A B : ℝ) (hB : 0 ≤ B) (hAB : B ≤ A) :
    deriv (fun b ↦ betaAffineMoment s p A b) B ≤
      (p : ℝ) * ((p : ℝ) - 1) * B / ((s : ℝ) * ((s : ℝ) + 2)) *
        betaAffineMoment s (p - 2) A B := by
  -- The Stein identity rewrites the derivative, and covariance removes the kernel.
  have hsub : p - 1 = p - 2 + 1 := by omega
  have hcast : ((p - 2 : ℕ) : ℝ) + 1 = (p : ℝ) - 1 := by
    have htwo : 2 ≤ p := by omega
    rw [Nat.cast_sub htwo]
    ring
  have hpR : (3 : ℝ) ≤ p := Nat.cast_le.mpr hp
  have hp1 : 0 ≤ (p : ℝ) - 1 := by linarith
  have hcoef : 0 ≤ (p : ℝ) * ((p : ℝ) - 1) * B := by positivity
  have hbound := mul_le_mul_of_nonneg_left
    (betaAffinePowerCovariance_le s (p - 2) hs A B hB hAB) hcoef
  rw [(betaAffineMoment_hasDerivAt s p A B).deriv, hsub,
    betaAffineSteinIdentity s (p - 2) hs A B, hcast]
  simpa only [div_eq_mul_inv, one_mul, mul_assoc] using hbound

/-- The squared root-normalized beta moment has a linear derivative bound. -/
private lemma betaAffineMomentRoot_deriv_le (s p : ℕ) (hs : 0 < s) (hp : 3 ≤ p)
    (A B : ℝ) (hB : 0 ≤ B) (hAB : B < A) :
    deriv (fun b ↦ (betaAffineMoment s p A b) ^ (2 / (p : ℝ))) B ≤
      2 * ((p : ℝ) - 1) / ((s : ℝ) * ((s : ℝ) + 2)) * B := by
  -- Compare the lower moment by the power mean inequality, then cancel the two powers.
  have hp0 : 0 < p := by omega
  have hpR : (0 : ℝ) < p := Nat.cast_pos.mpr hp0
  have hpos := betaAffineMoment_pos s p hs A B hB hAB
  have hd := (betaAffineMoment_hasDerivAt s p A B).rpow_const
    (p := 2 / (p : ℝ)) (Or.inl hpos.ne')
  have hD := betaAffineMoment_deriv_le s p hs hp A B hB hAB.le
  have hpow := betaAffineMoment_powerMean s (p - 2) p hs hp0
    (Nat.sub_le p 2) A B hB hAB
  have hfactor : 0 ≤ 2 / (p : ℝ) * (betaAffineMoment s p A B) ^ (2 / (p : ℝ) - 1) :=
    mul_nonneg (div_nonneg zero_le_two hpR.le) (Real.rpow_pos_of_pos hpos _).le
  have hp1 : 0 ≤ (p : ℝ) - 1 := by
    have hthree : (3 : ℝ) ≤ p := Nat.cast_le.mpr hp
    linarith
  have hcoef : 0 ≤ (p : ℝ) * ((p : ℝ) - 1) * B /
      ((s : ℝ) * ((s : ℝ) + 2)) := by
    positivity
  have hfirst := mul_le_mul_of_nonneg_left hD hfactor
  have hsecond := mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_left hpow hcoef) hfactor
  have htwo : 2 ≤ p := by omega
  have hcast : ((p - 2 : ℕ) : ℝ) = (p : ℝ) - 2 := Nat.cast_sub htwo
  have hexp : 2 / (p : ℝ) - 1 + ((p - 2 : ℕ) : ℝ) / p = 0 := by
    rw [hcast]
    field_simp
    ring
  have hcancel : (betaAffineMoment s p A B) ^ (2 / (p : ℝ) - 1) *
      (betaAffineMoment s p A B) ^ (((p - 2 : ℕ) : ℝ) / p) = 1 := by
    rw [← Real.rpow_add hpos, hexp, Real.rpow_zero]
  have hd' : deriv (fun b ↦ (betaAffineMoment s p A b) ^ (2 / (p : ℝ))) B =
      (2 / (p : ℝ) * (betaAffineMoment s p A B) ^ (2 / (p : ℝ) - 1)) *
        deriv (fun b ↦ betaAffineMoment s p A b) B := by
    rw [hd.deriv, (betaAffineMoment_hasDerivAt s p A B).deriv]
    ring
  rw [hd']
  refine (hfirst.trans hsecond).trans_eq ?_
  calc
    _ = (2 * ((p : ℝ) - 1) / ((s : ℝ) * ((s : ℝ) + 2)) * B) *
        ((betaAffineMoment s p A B) ^ (2 / (p : ℝ) - 1) *
          (betaAffineMoment s p A B) ^ (((p - 2 : ℕ) : ℝ) / p)) := by
      field_simp
    _ = _ := by rw [hcancel, mul_one]

/-- With no affine variation, a beta moment is the corresponding power of its mean. -/
private lemma betaAffineMoment_zeroCoefficient (s p : ℕ) (hs : 0 < s) (A : ℝ) :
    betaAffineMoment s p A 0 = A ^ p := by
  -- A constant integrand factors out of the normalized beta integral.
  have hmass := betaAffineMoment_zero s hs A 0
  simp only [betaAffineMoment, pow_zero, mul_one] at hmass
  simp only [betaAffineMoment, zero_mul, add_zero]
  rw [intervalIntegral.integral_mul_const, ← mul_assoc, hmass, one_mul]

/-- Lemma 3.6, specialized to integer exponents `p ≥ 3` and `0 ≤ B < A`.
The manuscript allows real exponents and includes `B = A`. -/
private lemma betaAffineMoment_le (s p : ℕ) (hs : 0 < s) (hp : 3 ≤ p)
    (A B : ℝ) (hB : 0 ≤ B) (hAB : B < A) :
    (betaAffineMoment s p A B) ^ (2 / (p : ℝ)) ≤
      A ^ 2 + ((p : ℝ) - 1) / ((s : ℝ) * ((s : ℝ) + 2)) * B ^ 2 := by
  -- Subtract the variance quadratic; its derivative is nonpositive on [0,B].
  let c : ℝ := ((p : ℝ) - 1) / ((s : ℝ) * ((s : ℝ) + 2))
  let R : ℝ → ℝ := fun b ↦ (betaAffineMoment s p A b) ^ (2 / (p : ℝ))
  have hp0 : 0 < p := by omega
  have hpR : (0 : ℝ) < p := Nat.cast_pos.mpr hp0
  have hθ : 0 ≤ 2 / (p : ℝ) := div_nonneg zero_le_two hpR.le
  have hmoment : Continuous (fun b ↦ betaAffineMoment s p A b) :=
    continuous_iff_continuousAt.mpr (fun b ↦ (betaAffineMoment_hasDerivAt s p A b).continuousAt)
  have hR : Continuous R := by fun_prop
  have hquadCont : Continuous (fun b : ℝ ↦ c * b ^ 2) := by fun_prop
  have hquad (b : ℝ) : HasDerivAt (fun b : ℝ ↦ c * b ^ 2) (2 * c * b) b := by
    apply (((hasDerivAt_id b).pow 2).const_mul c).congr_deriv
    simp only [Nat.cast_ofNat, id_eq, mul_one, pow_one, Nat.reduceSub]
    ring
  have hd (b : ℝ) (hb : b ∈ Set.Icc (0 : ℝ) B) :
      HasDerivAt (fun b ↦ R b - c * b ^ 2) (deriv R b - 2 * c * b) b := by
    have hpos := betaAffineMoment_pos s p hs A b hb.1 (hb.2.trans_lt hAB)
    have hdiff := ((betaAffineMoment_hasDerivAt s p A b).rpow_const
      (p := 2 / (p : ℝ)) (Or.inl hpos.ne')).differentiableAt
    exact hdiff.hasDerivAt.sub (hquad b)
  have hanti : AntitoneOn (fun b ↦ R b - c * b ^ 2) (Set.Icc (0 : ℝ) B) := by
    apply antitoneOn_of_hasDerivWithinAt_nonpos (convex_Icc 0 B)
      (hR.sub hquadCont).continuousOn
    · intro b hb
      exact (hd b (interior_subset hb)).hasDerivWithinAt
    · intro b hb
      have hb' := interior_subset hb
      have hbound := betaAffineMomentRoot_deriv_le s p hs hp A b hb'.1 (hb'.2.trans_lt hAB)
      dsimp [R, c]
      linear_combination hbound
  have hbound := hanti ⟨le_rfl, hB⟩ ⟨hB, le_rfl⟩ hB
  dsimp only at hbound
  have hA : 0 < A := hB.trans_lt hAB
  have hstart : R 0 = A ^ 2 := by
    dsimp [R]
    rw [betaAffineMoment_zeroCoefficient s p hs A, ← Real.rpow_natCast A p,
      ← Real.rpow_mul hA.le, mul_div_cancel₀ _ hpR.ne', Real.rpow_two]
  rw [hstart, zero_pow two_ne_zero, mul_zero, sub_zero] at hbound
  dsimp [R, c] at hbound
  linarith

/-- A polar affine product is dominated by a centered affine beta moment. -/
private lemma weightedPolar_le_betaAffineMoment {ι : Type*} [Fintype ι]
    (s : ℕ) (q : ι → ℂ) (a : ℝ) (hs : 0 < s) (ha0 : 0 < a) (ha1 : a < 1)
    (hq : ∀ i, ‖q i‖ ≤ ((s : ℝ) + 1) / (2 * (s : ℝ))) :
    (s : ℝ) * (∫ t : ℝ in 0..1, t ^ (s - 1) *
      ‖∏ i, ((a : ℂ) + ((1 - a ^ 2) * t : ℝ) * q i)‖) ≤
        betaAffineMoment s (Fintype.card ι) (a + (1 - a ^ 2) / 2) ((1 - a ^ 2) / 2) := by
  -- The triangle bound identifies the product majorant with the affine beta integrand.
  have hsR : (0 : ℝ) < s := Nat.cast_pos.mpr hs
  have hδ : 0 ≤ 1 - a ^ 2 := by nlinarith
  have harg (t : ℝ) :
      a + ((1 - a ^ 2) * t) * (((s : ℝ) + 1) / (2 * (s : ℝ))) =
        (a + (1 - a ^ 2) / 2) + (1 - a ^ 2) / 2 * (((s : ℝ) + 1) / s * t - 1) := by
    field_simp
    ring
  have hpoint (t : ℝ) (ht : t ∈ Set.Icc (0 : ℝ) 1) :
      t ^ (s - 1) * ‖∏ i, ((a : ℂ) + ((1 - a ^ 2) * t : ℝ) * q i)‖ ≤
        t ^ (s - 1) * ((a + (1 - a ^ 2) / 2) +
          (1 - a ^ 2) / 2 * (((s : ℝ) + 1) / s * t - 1)) ^ Fintype.card ι := by
    have hb := mul_nonneg hδ ht.1
    have h := normAffineProduct_le_power q a ((1 - a ^ 2) * t)
      (((s : ℝ) + 1) / (2 * (s : ℝ))) ha0.le hb hq
    rw [harg] at h
    exact mul_le_mul_of_nonneg_left h (pow_nonneg ht.1 _)
  have hleft : Continuous (fun t : ℝ ↦ t ^ (s - 1) *
      ‖∏ i, ((a : ℂ) + ((1 - a ^ 2) * t : ℝ) * q i)‖) := by fun_prop
  have hright : Continuous (fun t : ℝ ↦ t ^ (s - 1) * ((a + (1 - a ^ 2) / 2) +
      (1 - a ^ 2) / 2 * (((s : ℝ) + 1) / s * t - 1)) ^ Fintype.card ι) := by fun_prop
  exact mul_le_mul_of_nonneg_left
    (intervalIntegral.integral_mono_on (zero_le_one : (0 : ℝ) ≤ 1)
      (hleft.intervalIntegrable 0 1) (hright.intervalIntegrable 0 1) hpoint) hsR.le

/-- Polar moments with cardinality at most the squared weight threshold are strictly below one. -/
private lemma weightedPolar_small_lt_one {ι : Type*} [Fintype ι]
    (s : ℕ) (q : ι → ℂ) (a : ℝ) (hs : 2 ≤ s) (hn : 0 < Fintype.card ι)
    (hsmall : Fintype.card ι ≤ (s + 1) ^ 2) (ha0 : 0 < a) (ha1 : a < 1)
    (hq : ∀ i, ‖q i‖ ≤ ((s : ℝ) + 1) / (2 * (s : ℝ))) :
    (s : ℝ) * (∫ t : ℝ in 0..1, t ^ (s - 1) *
      ‖∏ i, ((a : ℂ) + ((1 - a ^ 2) * t : ℝ) * q i)‖) < 1 := by
  -- The beta moment estimate at p = (s+1)² has variance coefficient exactly one.
  let p : ℕ := (s + 1) ^ 2
  let B : ℝ := (1 - a ^ 2) / 2
  let A : ℝ := a + B
  have hs0 : 0 < s := by omega
  have hp : 3 ≤ p := by
    dsimp [p]
    nlinarith
  have hp0 : 0 < p := by omega
  have hpR : (0 : ℝ) < p := Nat.cast_pos.mpr hp0
  have hB : 0 ≤ B := by
    dsimp [B]
    nlinarith
  have hAB : B < A := by
    dsimp [A]
    linarith
  have hmoment := betaAffineMoment_le s p hs0 hp A B hB hAB
  have hcoefficient : ((p : ℝ) - 1) / ((s : ℝ) * ((s : ℝ) + 2)) = 1 := by
    dsimp [p]
    push_cast
    field_simp
    ring
  rw [hcoefficient, one_mul] at hmoment
  have hgapIdentity : 1 - A ^ 2 - B ^ 2 = (1 - a) ^ 3 * (1 + a) / 2 := by
    dsimp [A, B]
    ring
  have hgap : A ^ 2 + B ^ 2 < 1 := by
    have hsum : 0 < 1 + a := by linarith
    have hpositive := div_pos
      (mul_pos (pow_pos (sub_pos.mpr ha1) 3) hsum) zero_lt_two
    linarith
  have hpos := betaAffineMoment_pos s p hs0 A B hB hAB
  have hP : betaAffineMoment s p A B < 1 :=
    (Real.rpow_lt_one_iff' hpos.le (div_pos zero_lt_two hpR)).mp (hmoment.trans_lt hgap)
  have hcompare := betaAffineMoment_powerMean s (Fintype.card ι) p hs0 hp0 hsmall A B hB hAB
  have hratio : 0 < (Fintype.card ι : ℝ) / p :=
    div_pos (Nat.cast_pos.mpr hn) hpR
  have hsmallMoment := hcompare.trans_lt (Real.rpow_lt_one hpos.le hP hratio)
  exact (weightedPolar_le_betaAffineMoment s q a hs0 ha0 ha1 hq).trans_lt hsmallMoment

/-- Exponentially weighted beta moments satisfy integration by parts. -/
private lemma betaExponential_recurrence (s : ℕ) (hs : 0 < s) (b : ℝ) :
    (s : ℝ) * (∫ t : ℝ in 0..1, t ^ (s - 1) * Real.exp (-b * (1 - t))) =
      1 - b * (∫ t : ℝ in 0..1, t ^ s * Real.exp (-b * (1 - t))) := by
  -- The primitive t^s*exp(-b*(1-t)) vanishes at zero.
  have hd (t : ℝ) : HasDerivAt (fun t : ℝ ↦ t ^ s * Real.exp (-b * (1 - t)))
      ((s : ℝ) * (t ^ (s - 1) * Real.exp (-b * (1 - t))) +
        b * (t ^ s * Real.exp (-b * (1 - t)))) t := by
    have he := (((hasDerivAt_id t).const_sub 1).const_mul (-b)).exp
    apply (((hasDerivAt_id t).pow s).mul he).congr_deriv
    simp only [Pi.pow_apply, id_eq, mul_neg]
    ring
  have hi (n : ℕ) : IntervalIntegrable
      (fun t : ℝ ↦ t ^ n * Real.exp (-b * (1 - t))) MeasureTheory.volume 0 1 := by
    apply Continuous.intervalIntegrable
    fun_prop
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ ↦ hd t)
    (((hi (s - 1)).const_mul (s : ℝ)).add ((hi s).const_mul b))
  rw [intervalIntegral.integral_add ((hi (s - 1)).const_mul _) ((hi s).const_mul _),
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul] at hftc
  simp only [one_pow, sub_self, mul_zero, Real.exp_zero, one_mul, zero_pow hs.ne',
    zero_mul, sub_zero] at hftc
  linarith

/-- A positive exponential on the unit interval has integral at most its reciprocal rate. -/
private lemma integral_unitExponential_le (c : ℝ) (hc : 0 < c) :
    (∫ t : ℝ in 0..1, Real.exp (-c * (1 - t))) ≤ 1 / c := by
  -- Evaluate an exponential primitive and discard its nonnegative initial value.
  have hd (t : ℝ) : HasDerivAt (fun t : ℝ ↦ Real.exp (-c * (1 - t)) / c)
      (Real.exp (-c * (1 - t))) t := by
    have he := ((((hasDerivAt_id t).const_sub 1).const_mul (-c)).exp).div_const c
    apply he.congr_deriv
    simp only [id_eq, mul_neg]
    field_simp
  have hi : IntervalIntegrable (fun t : ℝ ↦ Real.exp (-c * (1 - t)))
      MeasureTheory.volume 0 1 := by
    apply Continuous.intervalIntegrable
    fun_prop
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ ↦ hd t) hi
  rw [hftc]
  simp only [sub_self, mul_zero, Real.exp_zero, sub_zero, mul_one]
  exact sub_le_self _ (div_nonneg (Real.exp_pos _).le hc.le)

/-- The beta Laplace transform is bounded by a rational function of its rate. -/
private lemma betaLaplace_le (s : ℕ) (hs : 0 < s) (b : ℝ) (hb : 0 ≤ b) :
    (s : ℝ) * (∫ t : ℝ in 0..1, t ^ (s - 1) * Real.exp (-b * (1 - t))) ≤
      ((s : ℝ) + 1) / ((s : ℝ) + 1 + b) := by
  -- Two moment recurrences leave a positive remainder dominated by a single exponential.
  have hsR : (0 : ℝ) < s := Nat.cast_pos.mpr hs
  have hden : 0 < (s : ℝ) + 1 := by positivity
  have hrate : 0 < (s : ℝ) + 1 + b := by positivity
  have hpoint (t : ℝ) (ht : t ∈ Set.Icc (0 : ℝ) 1) :
      t ^ (s + 1) * Real.exp (-b * (1 - t)) ≤
        Real.exp (-((s : ℝ) + 1 + b) * (1 - t)) := by
    have hbase : t ≤ Real.exp (t - 1) := by
      linarith [Real.add_one_le_exp (t - 1)]
    have hp := pow_le_pow_left₀ ht.1 hbase (s + 1)
    rw [← Real.exp_nat_mul] at hp
    have heq : Real.exp ((s + 1 : ℕ) * (t - 1)) * Real.exp (-b * (1 - t)) =
        Real.exp (-((s : ℝ) + 1 + b) * (1 - t)) := by
      rw [← Real.exp_add, Nat.cast_add, Nat.cast_one]
      congr 1
      ring
    exact heq ▸ mul_le_mul_of_nonneg_right hp (Real.exp_pos _).le
  have hi : IntervalIntegrable (fun t : ℝ ↦ t ^ (s + 1) * Real.exp (-b * (1 - t)))
      MeasureTheory.volume 0 1 := by
    apply Continuous.intervalIntegrable
    fun_prop
  have hj : IntervalIntegrable (fun t : ℝ ↦ Real.exp (-((s : ℝ) + 1 + b) * (1 - t)))
      MeasureTheory.volume 0 1 := by
    apply Continuous.intervalIntegrable
    fun_prop
  have hbound := (intervalIntegral.integral_mono_on (zero_le_one : (0 : ℝ) ≤ 1)
    hi hj hpoint).trans (integral_unitExponential_le _ hrate)
  have hfirst := betaExponential_recurrence s hs b
  have hsecond := betaExponential_recurrence (s + 1) (Nat.succ_pos s) b
  simp only [Nat.add_sub_cancel, Nat.cast_add, Nat.cast_one] at hsecond
  simp only [neg_mul] at hsecond
  have hexact : (s : ℝ) *
      (∫ t : ℝ in 0..1, t ^ (s - 1) * Real.exp (-b * (1 - t))) =
      1 - b / ((s : ℝ) + 1) + b ^ 2 / ((s : ℝ) + 1) *
        (∫ t : ℝ in 0..1, t ^ (s + 1) * Real.exp (-b * (1 - t))) := by
    rw [hfirst]
    field_simp
    linear_combination -b * hsecond
  rw [hexact]
  have hscaled := mul_le_mul_of_nonneg_left hbound (div_nonneg (sq_nonneg b) hden.le)
  have hrational : 1 - b / ((s : ℝ) + 1) +
      b ^ 2 / ((s : ℝ) + 1) * (1 / ((s : ℝ) + 1 + b)) =
      ((s : ℝ) + 1) / ((s : ℝ) + 1 + b) := by
    field_simp
    ring
  rw [← hrational]
  linarith

/-- The exponential deficit dominates a quadratic for beta weights at least two. -/
private lemma betaExponentialDeficit_pos (s : ℕ) (hs : 2 ≤ s) (v : ℝ) (hv : 0 < v) :
    0 < 1 - v ^ 2 / ((s : ℝ) + 1) - Real.exp v * (1 - v) := by
  -- The deficit vanishes at zero and has strictly positive derivative on the positive axis.
  have hsR : (2 : ℝ) ≤ s := Nat.cast_le.mpr hs
  have hden : 0 < (s : ℝ) + 1 := by positivity
  have hquot : 2 / ((s : ℝ) + 1) < 1 := by
    rw [div_lt_iff₀ hden]
    linarith
  have hd (t : ℝ) : HasDerivAt
      (fun t : ℝ ↦ 1 - t ^ 2 / ((s : ℝ) + 1) - Real.exp t * (1 - t))
      (t * (Real.exp t - 2 / ((s : ℝ) + 1))) t := by
    have hfirst := (((hasDerivAt_id t).pow 2).div_const ((s : ℝ) + 1)).const_sub 1
    have hsecond := (Real.hasDerivAt_exp t).mul ((hasDerivAt_id t).const_sub 1)
    apply (hfirst.sub hsecond).congr_deriv
    simp only [id_eq, mul_one]
    ring
  have hcontinuous : Continuous (fun t : ℝ ↦
      1 - t ^ 2 / ((s : ℝ) + 1) - Real.exp t * (1 - t)) := by fun_prop
  have hmono : StrictMonoOn (fun t : ℝ ↦
      1 - t ^ 2 / ((s : ℝ) + 1) - Real.exp t * (1 - t)) (Set.Ici 0) := by
    refine strictMonoOn_of_deriv_pos (convex_Ici 0) hcontinuous.continuousOn ?_
    intro t ht
    rw [interior_Ici, Set.mem_Ioi] at ht
    rw [(hd t).deriv]
    have hexp : 1 ≤ Real.exp t := (Real.one_le_exp_iff).mpr ht.le
    exact mul_pos ht (sub_pos.mpr (hquot.trans_le hexp))
  have hv0 : v ∈ Set.Ici (0 : ℝ) := hv.le
  have hz : (0 : ℝ) ∈ Set.Ici (0 : ℝ) := Set.self_mem_Ici
  simpa only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
    zero_div, sub_zero, Real.exp_zero, zero_sub, one_mul, sub_self] using hmono hz hv0 hv

/-- A beta exponential moment below the improved mean threshold is strictly smaller than one. -/
private lemma betaExponentialMoment_lt_one (s : ℕ) (hs : 2 ≤ s)
    (α C : ℝ) (hα : 0 < α) (hC : C ≤ 1 + 1 / ((s : ℝ) + α)) :
    (s : ℝ) * (∫ t : ℝ in 0..1,
      t ^ (s - 1) * Real.exp (α * (-1 + C * t))) < 1 := by
  -- Dominate the exponent by the threshold exponent and apply the rational Laplace bound.
  have hsR : (2 : ℝ) ≤ s := Nat.cast_le.mpr hs
  have hsum : 0 < (s : ℝ) + α := by positivity
  let v : ℝ := α / ((s : ℝ) + α)
  have hv : 0 < v := div_pos hα hsum
  have hv1 : v < 1 := by
    dsimp [v]
    rw [div_lt_iff₀ hsum]
    linarith
  have hb : 0 ≤ α + v := (add_pos hα hv).le
  have hpoint (t : ℝ) (ht : t ∈ Set.Icc (0 : ℝ) 1) :
      t ^ (s - 1) * Real.exp (α * (-1 + C * t)) ≤
      Real.exp v * (t ^ (s - 1) * Real.exp (-(α + v) * (1 - t))) := by
    have hcoef : α * C ≤ α + v := by
      have h := mul_le_mul_of_nonneg_left hC hα.le
      simpa only [mul_add, mul_one, mul_one_div] using h
    have he : α * (-1 + C * t) ≤ v + (-(α + v) * (1 - t)) := by
      nlinarith [mul_nonneg (sub_nonneg.mpr hcoef) ht.1]
    have h := mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr he) (pow_nonneg ht.1 (s - 1))
    rw [Real.exp_add] at h
    simpa only [mul_assoc, mul_left_comm, mul_comm] using h
  have hi : IntervalIntegrable (fun t : ℝ ↦
      t ^ (s - 1) * Real.exp (α * (-1 + C * t))) MeasureTheory.volume 0 1 := by
    apply Continuous.intervalIntegrable
    fun_prop
  have hj : IntervalIntegrable (fun t : ℝ ↦
      Real.exp v * (t ^ (s - 1) * Real.exp (-(α + v) * (1 - t))))
      MeasureTheory.volume 0 1 := by
    apply Continuous.intervalIntegrable
    fun_prop
  have hintegral := mul_le_mul_of_nonneg_left
    (intervalIntegral.integral_mono_on (zero_le_one : (0 : ℝ) ≤ 1) hi hj hpoint)
    (Nat.cast_nonneg s)
  rw [intervalIntegral.integral_const_mul] at hintegral
  have hspos : 0 < s := by omega
  have hlap := mul_le_mul_of_nonneg_left (betaLaplace_le s hspos (α + v) hb)
    (Real.exp_pos v).le
  have hupper : (s : ℝ) * (∫ t : ℝ in 0..1,
      t ^ (s - 1) * Real.exp (α * (-1 + C * t))) ≤
      Real.exp v * (((s : ℝ) + 1) / ((s : ℝ) + 1 + (α + v))) := by
    calc
      _ ≤ (s : ℝ) * (Real.exp v *
          (∫ t : ℝ in 0..1, t ^ (s - 1) * Real.exp (-(α + v) * (1 - t)))) := hintegral
      _ = Real.exp v * ((s : ℝ) *
          (∫ t : ℝ in 0..1, t ^ (s - 1) * Real.exp (-(α + v) * (1 - t)))) := by ring
      _ ≤ _ := hlap
  have hden : 0 < (s : ℝ) + 1 + (α + v) := by positivity
  have hrel : α * (1 - v) = (s : ℝ) * v := by
    dsimp [v]
    field_simp
    ring
  have hdeficit := betaExponentialDeficit_pos s hs v hv
  have hcomparison : Real.exp v * (((s : ℝ) + 1) / ((s : ℝ) + 1 + (α + v))) < 1 := by
    rw [← mul_div_assoc, div_lt_one hden]
    have hgap : 0 < (s : ℝ) + 1 - v ^ 2 - Real.exp v * (1 - v) * ((s : ℝ) + 1) := by
      have h := mul_pos hdeficit (add_pos_of_nonneg_of_pos (Nat.cast_nonneg s) zero_lt_one)
      field_simp at h
      nlinarith [h]
    nlinarith [hrel, hgap]
  exact hupper.trans_lt hcomparison

/-- A nonnegative real power is bounded by the tangent exponential majorant. -/
private lemma rpow_le_tangentExponential (w p : ℝ) (hw : 0 ≤ w) (hp : 0 < p) :
    w ^ p ≤ Real.exp (p * (w - 1)) := by
  -- Take logarithms at positive bases; the zero base follows directly.
  by_cases hz : w = 0
  · rw [hz, Real.zero_rpow hp.ne']
    exact (Real.exp_pos _).le
  have hwpos : 0 < w := lt_of_le_of_ne hw (Ne.symm hz)
  rw [Real.rpow_def_of_pos hwpos]
  apply Real.exp_le_exp.mpr
  nlinarith [mul_le_mul_of_nonneg_left (Real.log_le_sub_one_of_pos hwpos) hp.le]

/-- The quadratic polar moment forces the strict improved lower bound on the reciprocal mean. -/
private lemma weightedPolarMean_improved (s n : ℕ) (hs : 2 ≤ s) (hn : 0 < n)
    (a k x : ℝ) (ha0 : 0 < a) (ha1 : a < 1)
    (hw : ∀ t ∈ Set.Icc (0 : ℝ) 1,
      0 ≤ a ^ 2 + 2 * a * (1 - a ^ 2) * x * t + (1 - a ^ 2) ^ 2 * k ^ 2 * t ^ 2)
    (hpolar : 1 ≤ (s : ℝ) * ∫ t : ℝ in 0..1, t ^ (s - 1) *
      (a ^ 2 + 2 * a * (1 - a ^ 2) * x * t + (1 - a ^ 2) ^ 2 * k ^ 2 * t ^ 2) ^
        ((n : ℝ) / 2)) :
    1 + 1 / ((s : ℝ) + n * (1 - a ^ 2) / 2) <
      2 * a * x + (1 - a ^ 2) * k ^ 2 := by
  -- Convert the power to an exponential and contradict the strict beta threshold bound.
  have hnR : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hexp : 0 ≤ (n : ℝ) / 2 := (half_pos hnR).le
  have hδ : 0 < 1 - a ^ 2 := by nlinarith
  let α : ℝ := n * (1 - a ^ 2) / 2
  let C : ℝ := 2 * a * x + (1 - a ^ 2) * k ^ 2
  have hα : 0 < α := div_pos (mul_pos hnR hδ) zero_lt_two
  by_contra hnot
  have hC : C ≤ 1 + 1 / ((s : ℝ) + α) := le_of_not_gt hnot
  have hpoint (t : ℝ) (ht : t ∈ Set.Icc (0 : ℝ) 1) :
      t ^ (s - 1) *
        (a ^ 2 + 2 * a * (1 - a ^ 2) * x * t + (1 - a ^ 2) ^ 2 * k ^ 2 * t ^ 2) ^
          ((n : ℝ) / 2) ≤ t ^ (s - 1) * Real.exp (α * (-1 + C * t)) := by
    have hp := rpow_le_tangentExponential _ ((n : ℝ) / 2) (hw t ht) (half_pos hnR)
    have hquad : (n : ℝ) / 2 *
        ((a ^ 2 + 2 * a * (1 - a ^ 2) * x * t +
          (1 - a ^ 2) ^ 2 * k ^ 2 * t ^ 2) - 1) ≤ α * (-1 + C * t) := by
      have htime : 0 ≤ t * (1 - t) := mul_nonneg ht.1 (sub_nonneg.mpr ht.2)
      have hnonneg := mul_nonneg (mul_nonneg hnR.le (sq_nonneg (1 - a ^ 2)))
        (mul_nonneg (sq_nonneg k) htime)
      dsimp [α, C]
      nlinarith [hnonneg]
    exact mul_le_mul_of_nonneg_left
      (hp.trans (Real.exp_le_exp.mpr hquad)) (pow_nonneg ht.1 _)
  have hi : IntervalIntegrable (fun t : ℝ ↦ t ^ (s - 1) *
      (a ^ 2 + 2 * a * (1 - a ^ 2) * x * t + (1 - a ^ 2) ^ 2 * k ^ 2 * t ^ 2) ^
        ((n : ℝ) / 2)) MeasureTheory.volume 0 1 := by
    apply Continuous.intervalIntegrable
    fun_prop
  have hj : IntervalIntegrable (fun t : ℝ ↦
      t ^ (s - 1) * Real.exp (α * (-1 + C * t))) MeasureTheory.volume 0 1 := by
    apply Continuous.intervalIntegrable
    fun_prop
  have hcomparison := mul_le_mul_of_nonneg_left
    (intervalIntegral.integral_mono_on (zero_le_one : (0 : ℝ) ≤ 1) hi hj hpoint)
    (Nat.cast_nonneg s)
  exact (hpolar.trans hcomparison).not_gt (betaExponentialMoment_lt_one s hs α C hα hC)

/-- The mean-square quadratic dominating a nonempty affine product is nonnegative. -/
private lemma affineMeanSquare_nonneg {ι : Type*} [Fintype ι] (q : ι → ℂ)
    (a b k : ℝ) (hn : 0 < Fintype.card ι) (hq : ∀ i, ‖q i‖ ≤ k) :
    0 ≤ a ^ 2 + 2 * a * b * ((∑ i, (q i).re) / (Fintype.card ι : ℝ)) + b ^ 2 * k ^ 2 := by
  -- Compare the quadratic with the nonnegative real power of a product norm indirectly.
  have hnR : (0 : ℝ) < Fintype.card ι := Nat.cast_pos.mpr hn
  have hpoint (i : ι) : 0 ≤ a ^ 2 + 2 * a * b * (q i).re + b ^ 2 * k ^ 2 := by
    have hnorm := sq_nonneg ‖(a : ℂ) + b * q i‖
    rw [norm_affine_sq] at hnorm
    have hsq := mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (norm_nonneg _) (hq i) 2) (sq_nonneg b)
    linarith
  have hsum := Finset.sum_nonneg (s := Finset.univ) (fun i _ ↦ hpoint i)
  simp only [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ,
    nsmul_eq_mul, ← Finset.mul_sum] at hsum
  apply nonneg_of_mul_nonneg_right ?_ hnR
  field_simp
  nlinarith [hsum]

/-- The polar norm lower bound remains valid after averaging the squared affine factors. -/
private lemma weightedPolarQuadratic_lower {ι : Type*} [Fintype ι]
    (s : ℕ) (q : ι → ℂ) (a k : ℝ) (hn : 0 < Fintype.card ι)
    (hq : ∀ i, ‖q i‖ ≤ k)
    (hpolar : 1 ≤ (s : ℝ) * ∫ t : ℝ in 0..1, t ^ (s - 1) *
      ‖∏ i, ((a : ℂ) + ((1 - a ^ 2) * t : ℝ) * q i)‖) :
    1 ≤ (s : ℝ) * ∫ t : ℝ in 0..1, t ^ (s - 1) *
      (a ^ 2 + 2 * a * (1 - a ^ 2) *
        ((∑ i, (q i).re) / (Fintype.card ι : ℝ)) * t +
        (1 - a ^ 2) ^ 2 * k ^ 2 * t ^ 2) ^ ((Fintype.card ι : ℝ) / 2) := by
  -- Apply the uniform mean-square estimate under the nonnegative beta weight.
  have hexp : 0 ≤ (Fintype.card ι : ℝ) / 2 := by positivity
  have hpoint (t : ℝ) (ht : t ∈ Set.Icc (0 : ℝ) 1) :
      t ^ (s - 1) * ‖∏ i, ((a : ℂ) + ((1 - a ^ 2) * t : ℝ) * q i)‖ ≤
      t ^ (s - 1) * (a ^ 2 + 2 * a * (1 - a ^ 2) *
        ((∑ i, (q i).re) / (Fintype.card ι : ℝ)) * t +
        (1 - a ^ 2) ^ 2 * k ^ 2 * t ^ 2) ^ ((Fintype.card ι : ℝ) / 2) := by
    have h := normAffineProduct_le q a ((1 - a ^ 2) * t) k hn hq
    apply mul_le_mul_of_nonneg_left _ (pow_nonneg ht.1 _)
    simpa only [Complex.ofReal_mul, mul_pow, mul_assoc, mul_left_comm, mul_comm] using h
  have hi : IntervalIntegrable (fun t : ℝ ↦ t ^ (s - 1) *
      ‖∏ i, ((a : ℂ) + ((1 - a ^ 2) * t : ℝ) * q i)‖) MeasureTheory.volume 0 1 := by
    apply Continuous.intervalIntegrable
    fun_prop
  have hj : IntervalIntegrable (fun t : ℝ ↦ t ^ (s - 1) *
      (a ^ 2 + 2 * a * (1 - a ^ 2) *
        ((∑ i, (q i).re) / (Fintype.card ι : ℝ)) * t +
        (1 - a ^ 2) ^ 2 * k ^ 2 * t ^ 2) ^ ((Fintype.card ι : ℝ) / 2))
      MeasureTheory.volume 0 1 := by
    apply Continuous.intervalIntegrable
    fun_prop
  exact hpolar.trans (mul_le_mul_of_nonneg_left
    (intervalIntegral.integral_mono_on (zero_le_one : (0 : ℝ) ≤ 1) hi hj hpoint)
    (Nat.cast_nonneg s))

/-- Factorial-weighted moment recurrences telescope to a finite exponential identity. -/
private lemma factorialMomentTelescoping (A C : ℂ) (I E : ℕ → ℂ)
    (hzero : 1 = C + A * I 0 + E 0)
    (hstep : ∀ m : ℕ, ((m + 1 : ℕ) : ℂ) * I m = C + A * I (m + 1) + E (m + 1))
    (n : ℕ) :
    1 = (∑ m ∈ Finset.range (n + 1), A ^ m / (m.factorial : ℂ)) * C +
      A ^ (n + 1) / (n.factorial : ℂ) * I n +
      ∑ m ∈ Finset.range (n + 1), A ^ m / (m.factorial : ℂ) * E m := by
  -- Each recurrence cancels the preceding moment, leaving just the final moment.
  induction n with
  | zero => simpa only [Nat.zero_add, Finset.sum_range_one, pow_zero, pow_one, Nat.factorial_zero,
      Nat.cast_one, div_one, one_mul] using hzero
  | succ n ih =>
    have hfac : (n.factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
    have hnat : ((n + 1 : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero n)
    have hcoef : A ^ (n + 1) / (n.factorial : ℂ) * I n =
        A ^ (n + 1) / ((n + 1).factorial : ℂ) * (C + A * I (n + 1) + E (n + 1)) := by
      rw [← hstep n, Nat.factorial_succ, Nat.cast_mul]
      field_simp
    calc
      1 = (∑ m ∈ Finset.range (n + 1), A ^ m / (m.factorial : ℂ)) * C +
          A ^ (n + 1) / (n.factorial : ℂ) * I n +
          ∑ m ∈ Finset.range (n + 1), A ^ m / (m.factorial : ℂ) * E m := ih
      _ = _ := by
        rw [Finset.sum_range_succ (n := n + 1),
          Finset.sum_range_succ (n := n + 1), hcoef, pow_succ]
        ring

/-- The derivative of a finite affine product separates its mean term and omitted products. -/
private lemma hasDerivAt_affineProduct {ι : Type*} [Fintype ι] [DecidableEq ι]
    (u : ι → ℂ) (t : ℝ) :
    HasDerivAt (fun t : ℝ ↦ ∏ i, (1 - t * u i))
      (-(∑ i, u i) * (∏ i, (1 - t * u i)) -
        t * ∑ i, (u i) ^ 2 * ∏ j ∈ Finset.univ.erase i, (1 - t * u j)) t := by
  -- Differentiate each factor, then replace each omitted product by its full-product relation.
  have hfactor (i : ι) : HasDerivAt (fun t : ℝ ↦ (1 : ℂ) - t * u i) (-u i) t := by
    simpa only [one_mul, id_eq] using!
      (((hasDerivAt_id (t : ℂ)).mul_const (u i)).const_sub 1).comp_ofReal
  have hd := HasDerivAt.fun_finsetProd (u := Finset.univ) (fun i _ ↦ hfactor i)
  have hprod (i : ι) : (∏ j ∈ Finset.univ.erase i, (1 - (t : ℂ) * u j)) =
      (∏ j, (1 - (t : ℂ) * u j)) +
        t * u i * ∏ j ∈ Finset.univ.erase i, (1 - (t : ℂ) * u j) := by
    have h := Finset.mul_prod_erase Finset.univ (fun j ↦ 1 - (t : ℂ) * u j)
      (Finset.mem_univ i)
    rw [← h]
    ring
  have hsum : (∑ i, (∏ j ∈ Finset.univ.erase i, (1 - (t : ℂ) * u j)) • -u i) =
      -(∑ i, u i) * (∏ i, (1 - (t : ℂ) * u i)) -
        t * ∑ i, (u i) ^ 2 * ∏ j ∈ Finset.univ.erase i, (1 - (t : ℂ) * u j) := by
    rw [neg_mul, Finset.sum_mul, ← Finset.sum_neg_distrib, Finset.mul_sum,
      ← Finset.sum_sub_distrib]
    simp only [smul_eq_mul]
    apply Finset.sum_congr rfl
    intro i _
    nth_rw 1 [hprod i]
    ring
  exact hsum ▸ hd

/-- A first-order product equation gives the zeroth weighted moment recurrence. -/
private lemma integralProductEquation_zero (F H : ℝ → ℂ) (A : ℂ)
    (hF : Continuous F) (hH : Continuous H) (hzero : F 0 = 1)
    (hd : ∀ t, HasDerivAt F (-A * F t - (t : ℂ) * H t) t) :
    1 = F 1 + A * (∫ t : ℝ in 0..1, F t) + ∫ t : ℝ in 0..1, (t : ℂ) * H t := by
  -- Integrating the differential equation records the endpoint values.
  have hleft : IntervalIntegrable (fun t : ℝ ↦ -A * F t) MeasureTheory.volume 0 1 := by
    apply Continuous.intervalIntegrable
    fun_prop
  have hright : IntervalIntegrable (fun t : ℝ ↦ (t : ℂ) * H t) MeasureTheory.volume 0 1 := by
    apply Continuous.intervalIntegrable
    fun_prop
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ ↦ hd t)
    (hleft.sub hright)
  rw [intervalIntegral.integral_sub hleft hright, intervalIntegral.integral_const_mul,
    hzero] at hftc
  linear_combination hftc

/-- A first-order product equation gives the successor weighted moment recurrence. -/
private lemma integralProductEquation_succ (F H : ℝ → ℂ) (A : ℂ)
    (hF : Continuous F) (hH : Continuous H)
    (hd : ∀ t, HasDerivAt F (-A * F t - (t : ℂ) * H t) t) (m : ℕ) :
    ((m + 1 : ℕ) : ℂ) * (∫ t : ℝ in 0..1, (t : ℂ) ^ m * F t) =
      F 1 + A * (∫ t : ℝ in 0..1, (t : ℂ) ^ (m + 1) * F t) +
        ∫ t : ℝ in 0..1, (t : ℂ) ^ (m + 2) * H t := by
  -- Integrate the derivative of t^(m+1)*F; the endpoint at zero vanishes.
  have hderiv (t : ℝ) : HasDerivAt (fun t : ℝ ↦ (t : ℂ) ^ (m + 1) * F t)
      (((m + 1 : ℕ) : ℂ) * ((t : ℂ) ^ m * F t) -
        A * ((t : ℂ) ^ (m + 1) * F t) - (t : ℂ) ^ (m + 2) * H t) t := by
    have hpow : HasDerivAt (fun t : ℝ ↦ (t : ℂ) ^ (m + 1))
        (((m + 1 : ℕ) : ℂ) * (t : ℂ) ^ m) t := by
      simpa only [derivative_X_pow, Nat.add_sub_cancel, eval_mul, eval_C,
        eval_pow, eval_X] using (((X : ℂ[X]) ^ (m + 1)).hasDerivAt (t : ℂ)).comp_ofReal
    apply (hpow.mul (hd t)).congr_deriv
    simp only [pow_succ]
    ring
  have hi (n : ℕ) (K : ℝ → ℂ) (hK : Continuous K) :
      IntervalIntegrable (fun t : ℝ ↦ (t : ℂ) ^ n * K t) MeasureTheory.volume 0 1 := by
    apply Continuous.intervalIntegrable
    fun_prop
  have hleft := (hi m F hF).const_mul ((m + 1 : ℕ) : ℂ)
  have hmiddle := (hi (m + 1) F hF).const_mul A
  have hright := hi (m + 2) H hH
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ ↦ hderiv t)
    ((hleft.sub hmiddle).sub hright)
  rw [intervalIntegral.integral_sub (hleft.sub hmiddle) hright,
    intervalIntegral.integral_sub hleft hmiddle,
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul] at hftc
  simp only [Complex.ofReal_one, one_pow, one_mul, Complex.ofReal_zero,
    zero_pow (Nat.succ_ne_zero m), zero_mul, sub_zero] at hftc
  linear_combination hftc

/-- A finite family determines a product of normalized affine factors. -/
private def affineProduct {ι : Type*} [Fintype ι] (u : ι → ℂ) (t : ℝ) : ℂ :=
  ∏ i, (1 - t * u i)

/-- The quadratic remainder of an affine product sums its omitted factors. -/
private def affineProductRemainder {ι : Type*} [Fintype ι] [DecidableEq ι]
    (u : ι → ℂ) (t : ℝ) : ℂ :=
  ∑ i, (u i) ^ 2 * ∏ j ∈ Finset.univ.erase i, (1 - t * u j)

/-- The normalized affine product and its quadratic remainder are continuous. -/
private lemma continuous_affineProduct {ι : Type*} [Fintype ι] [DecidableEq ι]
    (u : ι → ℂ) : Continuous (affineProduct u) ∧ Continuous (affineProductRemainder u) := by
  -- Finite products and sums preserve continuity of their affine factors.
  constructor
  · unfold affineProduct
    fun_prop
  · unfold affineProductRemainder
    fun_prop

/-- The affine product has value one at the origin. -/
private lemma affineProduct_zero {ι : Type*} [Fintype ι] (u : ι → ℂ) :
    affineProduct u 0 = 1 := by
  -- Every normalized factor equals one at zero.
  simp only [affineProduct, Complex.ofReal_zero, zero_mul, sub_zero, Finset.prod_const_one]

/-- Weighted affine-product moments satisfy the truncated-exponential identity. -/
private lemma weightedProductTelescoping {ι : Type*} [Fintype ι] [DecidableEq ι]
    (u : ι → ℂ) (n : ℕ) :
    1 = (∑ m ∈ Finset.range (n + 1), (∑ i, u i) ^ m / (m.factorial : ℂ)) *
        affineProduct u 1 +
      (∑ i, u i) ^ (n + 1) / (n.factorial : ℂ) *
        (∫ t : ℝ in 0..1, (t : ℂ) ^ n * affineProduct u t) +
      ∑ m ∈ Finset.range (n + 1), (∑ i, u i) ^ m / (m.factorial : ℂ) *
        ∫ t : ℝ in 0..1, (t : ℂ) ^ (m + 1) * affineProductRemainder u t := by
  -- The differential equation supplies recurrences whose interior terms cancel.
  have hcont := continuous_affineProduct u
  have hd (t : ℝ) : HasDerivAt (affineProduct u)
      (-(∑ i, u i) * affineProduct u t - (t : ℂ) * affineProductRemainder u t) t :=
    hasDerivAt_affineProduct u t
  have hzero := integralProductEquation_zero _ _ _ hcont.1 hcont.2
    (affineProduct_zero u) hd
  have hstep := integralProductEquation_succ _ _ _ hcont.1 hcont.2 hd
  refine factorialMomentTelescoping (∑ i, u i) (affineProduct u 1)
    (fun m ↦ ∫ t : ℝ in 0..1, (t : ℂ) ^ m * affineProduct u t)
    (fun m ↦ ∫ t : ℝ in 0..1, (t : ℂ) ^ (m + 1) * affineProductRemainder u t)
    ?_ ?_ n
  · simpa only [pow_zero, one_mul, Nat.zero_add, pow_one] using hzero
  · intro m
    simpa only [Nat.add_assoc, Nat.one_add] using hstep m

/-- The sum of products obtained by omitting one entry of a finite family. -/
private def omittedProductSum {ι : Type*} [DecidableEq ι] (S : Finset ι) (b : ι → ℝ) : ℝ :=
  ∑ i ∈ S, ∏ j ∈ S.erase i, b j

/-- The derivative of a product of translates is the sum of its omitted products. -/
private lemma hasDerivAt_translatedProduct {ι : Type*} [DecidableEq ι]
    (S : Finset ι) (b : ι → ℝ) (t : ℝ) :
    HasDerivAt (fun t : ℝ ↦ ∏ i ∈ S, (b i + t))
      (omittedProductSum S (fun i ↦ b i + t)) t := by
  -- Every translate has derivative one, so the product rule has no extra coefficients.
  have hd (i : ι) : HasDerivAt (fun t : ℝ ↦ b i + t) 1 t :=
    (hasDerivAt_id t).const_add (b i)
  simpa only [omittedProductSum, smul_eq_mul, mul_one] using!
    HasDerivAt.fun_finsetProd (u := S) (fun i _ ↦ hd i)

/-- Inserting an entry splits the omitted-product sum into its two degrees. -/
private lemma omittedProductSum_insert {ι : Type*} [DecidableEq ι]
    (S : Finset ι) (b : ι → ℝ) (i : ι) (hi : i ∉ S) :
    omittedProductSum (insert i S) b = (∏ j ∈ S, b j) + b i * omittedProductSum S b := by
  -- Differentiate the product identity for insertion, then evaluate at zero.
  have hfun : (fun t : ℝ ↦ ∏ j ∈ insert i S, (b j + t)) =
      (fun t ↦ (b i + t) * ∏ j ∈ S, (b j + t)) := by
    ext t
    exact Finset.prod_insert hi
  have hleft := hasDerivAt_translatedProduct (insert i S) b 0
  have hright := ((hasDerivAt_id (0 : ℝ)).const_add (b i)).mul
    (hasDerivAt_translatedProduct S b 0)
  rw [hfun] at hleft
  simpa only [id_eq, add_zero, one_mul] using hleft.unique hright

/-- Omitted-product sums depend only on the values on their index set. -/
private lemma omittedProductSum_congr {ι : Type*} [DecidableEq ι]
    (S : Finset ι) (b c : ι → ℝ) (h : ∀ i ∈ S, b i = c i) :
    omittedProductSum S b = omittedProductSum S c := by
  -- Both sums and all their product factors have the same indices.
  apply Finset.sum_congr rfl
  intro i hi
  apply Finset.prod_congr rfl
  intro j hj
  exact h j (Finset.mem_of_mem_erase hj)

/-- Two distinguished entries separate an omitted-product sum into a sum and a product term. -/
private lemma omittedProductSum_pair {ι : Type*} [DecidableEq ι]
    (S : Finset ι) (b : ι → ℝ) (i j : ι) (hi : i ∈ S) (hj : j ∈ S) (hij : i ≠ j) :
    omittedProductSum S b =
      (b i + b j) * (∏ k ∈ (S.erase i).erase j, b k) +
        b i * b j * omittedProductSum ((S.erase i).erase j) b := by
  -- Insert the two entries back into the twice-erased set and use the insertion identity twice.
  let T := (S.erase i).erase j
  have hiT : i ∉ insert j T := by simp [T, hij]
  have hjT : j ∉ T := Finset.notMem_erase j (S.erase i)
  have hj' : j ∈ S.erase i := Finset.mem_erase.mpr ⟨hij.symm, hj⟩
  have hset : S = insert i (insert j T) := by
    rw [Finset.insert_erase hj', Finset.insert_erase hi]
  nth_rw 1 [hset]
  rw [omittedProductSum_insert _ b i hiT, omittedProductSum_insert T b j hjT,
    Finset.prod_insert hjT]
  ring

/-- Moving two entries toward one while preserving their sum increases omitted products. -/
private lemma omittedProductSum_smoothing {ι : Type*} [DecidableEq ι]
    (S : Finset ι) (b : ι → ℝ) (i j : ι) (hi : i ∈ S) (hj : j ∈ S)
    (hij : i ≠ j) (hb : ∀ k ∈ S, 0 ≤ b k) (hbi : b i ≤ 1) (hbj : 1 ≤ b j) :
    omittedProductSum S b ≤
      omittedProductSum S (Function.update (Function.update b i 1) j (b i + b j - 1)) := by
  -- The pair sum is unchanged and its product increases by (1-b i)*(b j-1).
  let c := Function.update (Function.update b i 1) j (b i + b j - 1)
  let T := (S.erase i).erase j
  have hrest (k : ι) (hk : k ∈ T) : c k = b k := by
    have hki : k ≠ i := (Finset.mem_erase.mp (Finset.mem_erase.mp hk).2).1
    have hkj : k ≠ j := (Finset.mem_erase.mp hk).1
    simp only [c, Function.update_of_ne hkj, Function.update_of_ne hki]
  have hprod : (∏ k ∈ T, c k) = ∏ k ∈ T, b k := Finset.prod_congr rfl hrest
  have hsum : omittedProductSum T c = omittedProductSum T b :=
    omittedProductSum_congr T c b hrest
  have hnonneg : 0 ≤ omittedProductSum T b := by
    apply Finset.sum_nonneg
    intro k hk
    apply Finset.prod_nonneg
    intro l hl
    exact hb l (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hl)))
  have hgain := mul_nonneg (sub_nonneg.mpr hbi) (sub_nonneg.mpr hbj)
  have hproductGain := mul_nonneg hgain hnonneg
  rw [omittedProductSum_pair S b i j hi hj hij, omittedProductSum_pair S c i j hi hj hij,
    hprod, hsum]
  simp only [c, Function.update_self, Function.update_of_ne hij]
  dsimp only [T] at hproductGain ⊢
  nlinarith only [hproductGain]

/-- A nonnegative family with mean one has omitted-product sum at most its cardinality. -/
private lemma omittedProductSum_le_card {ι : Type*} [DecidableEq ι]
    (S : Finset ι) (b : ι → ℝ) (hb : ∀ i ∈ S, 0 ≤ b i)
    (hmean : ∑ i ∈ S, b i = (S.card : ℝ)) :
    omittedProductSum S b ≤ S.card := by
  classical
  -- Smoothing fixes at least one new entry at one, so the number of exceptional entries decreases.
  generalize hcount : (S.filter (fun i ↦ b i ≠ 1)).card = n
  induction n using Nat.strong_induction_on generalizing b with
  | h n ih =>
    by_cases hall : ∀ i ∈ S, b i = 1
    · rw [omittedProductSum_congr S b (fun _ ↦ 1) hall]
      simp only [omittedProductSum, Finset.prod_const_one, Finset.sum_const,
        nsmul_eq_mul, mul_one]
      exact le_rfl
    have hex : ∃ i ∈ S, b i ≠ 1 := by
      push Not at hall
      exact hall
    obtain ⟨k, hk, hkne⟩ := hex
    have hlow : ∃ i ∈ S, b i < 1 := by
      by_contra hnot
      push Not at hnot
      have hklt : 1 < b k := lt_of_le_of_ne (hnot k hk) hkne.symm
      have hsum := Finset.sum_lt_sum (fun i hi ↦ hnot i hi) ⟨k, hk, hklt⟩
      simp only [Finset.sum_const, nsmul_eq_mul, mul_one, hmean, lt_self_iff_false] at hsum
    have hhigh : ∃ j ∈ S, 1 < b j := by
      by_contra hnot
      push Not at hnot
      have hklt : b k < 1 := lt_of_le_of_ne (hnot k hk) hkne
      have hsum := Finset.sum_lt_sum (fun i hi ↦ hnot i hi) ⟨k, hk, hklt⟩
      simp only [Finset.sum_const, nsmul_eq_mul, mul_one, hmean, lt_self_iff_false] at hsum
    obtain ⟨i, hi, hbi⟩ := hlow
    obtain ⟨j, hj, hbj⟩ := hhigh
    have hij : i ≠ j := by
      intro heq
      rw [heq] at hbi
      exact hbi.not_gt hbj
    let c := Function.update (Function.update b i 1) j (b i + b j - 1)
    have hci : c i = 1 := by simp only [c, Function.update_of_ne hij, Function.update_self]
    have hcj : c j = b i + b j - 1 := Function.update_self j _ _
    have hrest (l : ι) (hli : l ≠ i) (hlj : l ≠ j) : c l = b l := by
      simp only [c, Function.update_of_ne hlj, Function.update_of_ne hli]
    have hc (l : ι) (hl : l ∈ S) : 0 ≤ c l := by
      by_cases hli : l = i
      · simpa only [hli, hci] using (zero_le_one : (0 : ℝ) ≤ 1)
      by_cases hlj : l = j
      · rw [hlj, hcj]
        linarith [hb i hi]
      rw [hrest l hli hlj]
      exact hb l hl
    have hcmean : ∑ l ∈ S, c l = (S.card : ℝ) := by
      have hj' : i ∈ S.erase j := Finset.mem_erase.mpr ⟨hij, hi⟩
      have hsumbi := Finset.sum_erase_add (S.erase j) b hj'
      have hsumbj := Finset.sum_erase_add S b hj
      simp only [c, Finset.sum_update_of_mem hj, Finset.sdiff_singleton_eq_erase,
        Finset.sum_update_of_mem hj']
      linarith
    have hsubset : S.filter (fun l ↦ c l ≠ 1) ⊆ S.filter (fun l ↦ b l ≠ 1) := by
      intro l hl
      obtain ⟨hlS, hlc⟩ := Finset.mem_filter.mp hl
      refine Finset.mem_filter.mpr ⟨hlS, ?_⟩
      by_cases hli : l = i
      · exact False.elim (hlc (hli ▸ hci))
      by_cases hlj : l = j
      · exact hlj ▸ hbj.ne'
      rwa [hrest l hli hlj] at hlc
    have hstrict : S.filter (fun l ↦ c l ≠ 1) ⊂ S.filter (fun l ↦ b l ≠ 1) := by
      refine Finset.ssubset_iff_subset_ne.mpr ⟨hsubset, ?_⟩
      intro heq
      have hiold : i ∈ S.filter (fun l ↦ b l ≠ 1) := Finset.mem_filter.mpr ⟨hi, hbi.ne⟩
      rw [← heq] at hiold
      exact (Finset.mem_filter.mp hiold).2 hci
    have hless : (S.filter (fun l ↦ c l ≠ 1)).card < n := by
      rw [← hcount]
      exact Finset.card_lt_card hstrict
    have hind := ih _ hless c hc hcmean rfl
    exact (omittedProductSum_smoothing S b i j hi hj hij hb hbi.le hbj.le).trans hind

/-- Omitted products are bounded by the corresponding power of the arithmetic mean. -/
private lemma omittedProductSum_le_arithmeticMean {ι : Type*} [DecidableEq ι]
    (S : Finset ι) (b : ι → ℝ) (hn : 2 ≤ S.card) (hb : ∀ i ∈ S, 0 ≤ b i) :
    omittedProductSum S b ≤
      (S.card : ℝ) * ((∑ i ∈ S, b i) / (S.card : ℝ)) ^ (S.card - 1) := by
  -- Normalize the mean to one; the zero-mean family is identically zero.
  have hn0 : 0 < S.card := by omega
  have hnR : (0 : ℝ) < S.card := Nat.cast_pos.mpr hn0
  let μ : ℝ := (∑ i ∈ S, b i) / (S.card : ℝ)
  have hμ0 : 0 ≤ μ := div_nonneg (Finset.sum_nonneg hb) hnR.le
  have hsum : μ * (S.card : ℝ) = ∑ i ∈ S, b i := div_mul_cancel₀ _ hnR.ne'
  by_cases hμzero : μ = 0
  · have hsum0 : ∑ i ∈ S, b i = 0 := by
      rw [hμzero, zero_mul] at hsum
      exact hsum.symm
    have hbzero := (Finset.sum_eq_zero_iff_of_nonneg hb).mp hsum0
    have hexp : S.card - 1 ≠ 0 := by omega
    have hzero : omittedProductSum S b = 0 := by
      rw [omittedProductSum_congr S b (fun _ ↦ 0) hbzero]
      apply Finset.sum_eq_zero
      intro i hi
      rw [Finset.prod_const, Finset.card_erase_of_mem hi, zero_pow hexp]
    rw [hzero]
    exact mul_nonneg hnR.le (pow_nonneg hμ0 _)
  have hμ : 0 < μ := lt_of_le_of_ne hμ0 (Ne.symm hμzero)
  let c : ι → ℝ := fun i ↦ b i / μ
  have hc (i : ι) (hi : i ∈ S) : 0 ≤ c i := div_nonneg (hb i hi) hμ.le
  have hcmean : ∑ i ∈ S, c i = (S.card : ℝ) := by
    simp only [c, ← Finset.sum_div]
    apply (div_eq_iff hμ.ne').mpr
    simpa only [mul_comm] using hsum.symm
  have hbound := omittedProductSum_le_card S c hc hcmean
  have hproduct (i : ι) (hi : i ∈ S) :
      (∏ j ∈ S.erase i, b j) = μ ^ (S.card - 1) * ∏ j ∈ S.erase i, c j := by
    simp only [c, Finset.prod_div_distrib, Finset.prod_const, Finset.card_erase_of_mem hi]
    field_simp
  calc
    omittedProductSum S b = μ ^ (S.card - 1) * omittedProductSum S c := by
      rw [omittedProductSum, omittedProductSum, Finset.mul_sum]
      exact Finset.sum_congr rfl hproduct
    _ ≤ μ ^ (S.card - 1) * S.card :=
      mul_le_mul_of_nonneg_left hbound (pow_nonneg hμ.le _)
    _ = _ := mul_comm _ _

/-- The arithmetic mean squared is at most the mean square of a finite family. -/
private lemma arithmeticMean_sq_le_meanSquare {ι : Type*} (S : Finset ι)
    (b : ι → ℝ) (hn : 0 < S.card) :
    ((∑ i ∈ S, b i) / (S.card : ℝ)) ^ 2 ≤ (∑ i ∈ S, b i ^ 2) / (S.card : ℝ) := by
  -- Cauchy–Schwarz applied to the family and the constant function one gives the bound.
  have hnR : (0 : ℝ) < S.card := Nat.cast_pos.mpr hn
  have hbound := Finset.sum_mul_sq_le_sq_mul_sq S b (fun _ ↦ (1 : ℝ))
  simp only [mul_one, one_pow, Finset.sum_const, nsmul_eq_mul, mul_one] at hbound
  rw [div_pow]
  apply (div_le_div_iff₀ (sq_pos_of_pos hnR) hnR).mpr
  nlinarith only [mul_le_mul_of_nonneg_right hbound hnR.le]

/-- The sum of omitted products is bounded by the mean square to half the omitted cardinality. -/
private lemma sumOmittedProducts_le_meanSquare {ι : Type*} [Fintype ι] [DecidableEq ι]
    (b : ι → ℝ) (hn : 2 ≤ Fintype.card ι) (hb : ∀ i, 0 ≤ b i) :
    (∑ i, ∏ j ∈ Finset.univ.erase i, b j) ≤
      (Fintype.card ι : ℝ) *
        ((∑ i, b i ^ 2) / (Fintype.card ι : ℝ)) ^ (((Fintype.card ι : ℝ) - 1) / 2) := by
  -- Use the arithmetic-mean estimate, then Cauchy–Schwarz at the mean level.
  have hn0 : 0 < Fintype.card ι := by omega
  have hnR : (0 : ℝ) < Fintype.card ι := Nat.cast_pos.mpr hn0
  have hn1 : 1 ≤ Fintype.card ι := by omega
  have hcard : 2 ≤ (Finset.univ : Finset ι).card := by simpa only [Finset.card_univ] using hn
  have hnonneg (i : ι) (_hi : i ∈ Finset.univ) : 0 ≤ b i := hb i
  have harithmetic := omittedProductSum_le_arithmeticMean Finset.univ b hcard hnonneg
  have hmeanSquare := arithmeticMean_sq_le_meanSquare Finset.univ b hn0
  simp only [Finset.card_univ] at harithmetic hmeanSquare
  have hmean : 0 ≤ (∑ i, b i) / (Fintype.card ι : ℝ) := by
    exact div_nonneg (Finset.sum_nonneg hnonneg) hnR.le
  have hexp : 0 ≤ ((Fintype.card ι : ℝ) - 1) / 2 := by
    have hn1R : (1 : ℝ) ≤ Fintype.card ι := by exact_mod_cast hn1
    linarith
  have hpower := Real.rpow_le_rpow (sq_nonneg _) hmeanSquare hexp
  have hcast : ((Fintype.card ι - 1 : ℕ) : ℝ) = (Fintype.card ι : ℝ) - 1 := by
    rw [Nat.cast_sub hn1, Nat.cast_one]
  have hidentity : (((∑ i, b i) / (Fintype.card ι : ℝ)) ^ 2) ^
      (((Fintype.card ι : ℝ) - 1) / 2) =
        ((∑ i, b i) / (Fintype.card ι : ℝ)) ^ (Fintype.card ι - 1) := by
    rw [← Real.rpow_natCast_mul hmean 2]
    have hcancel : (2 : ℝ) * (((Fintype.card ι : ℝ) - 1) / 2) =
        ((Fintype.card ι - 1 : ℕ) : ℝ) := by
      rw [hcast]
      ring
    rw [Nat.cast_ofNat, hcancel, Real.rpow_natCast]
  rw [hidentity] at hpower
  exact harithmetic.trans (mul_le_mul_of_nonneg_left hpower hnR.le)

/-- A truncated exponential sum with real argument. -/
private noncomputable def truncatedExponentialSum (s : ℕ) (v : ℝ) : ℝ :=
  ∑ m ∈ Finset.range s, v ^ m / (m.factorial : ℝ)

/-- Truncated exponential sums are nonnegative on the nonnegative real axis. -/
private lemma truncatedExponentialSum_nonneg (s : ℕ) (v : ℝ) (hv : 0 ≤ v) :
    0 ≤ truncatedExponentialSum s v := by
  -- Each power and each factorial denominator is nonnegative.
  exact Finset.sum_nonneg (fun m _ ↦ div_nonneg (pow_nonneg hv m) (Nat.cast_nonneg _))

/-- Truncated exponential sums are monotone between nonnegative real arguments. -/
private lemma truncatedExponentialSum_mono (s : ℕ) {v w : ℝ} (hv : 0 ≤ v) (hvw : v ≤ w) :
    truncatedExponentialSum s v ≤ truncatedExponentialSum s w := by
  -- Compare each power using its nonnegative base and factorial denominator.
  apply Finset.sum_le_sum
  intro j _
  exact div_le_div_of_nonneg_right (pow_le_pow_left₀ hv hvw j) (Nat.cast_nonneg _)

/-- A bound on the argument bounds the norm of a complex truncated exponential sum. -/
private lemma norm_truncatedExponentialSum_le (s : ℕ) (z : ℂ) (A : ℝ) (hz : ‖z‖ ≤ A) :
    ‖∑ m ∈ Finset.range s, z ^ m / (m.factorial : ℂ)‖ ≤ truncatedExponentialSum s A := by
  -- Apply the triangle inequality and compare the individual powers.
  refine (norm_sum_le _ _).trans ?_
  apply Finset.sum_le_sum
  intro m _
  rw [norm_div, norm_pow, Complex.norm_natCast]
  exact div_le_div_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _) hz _) (Nat.cast_nonneg _)

/-- A factorial-weighted sum of moments is one integral against a truncated exponential. -/
private lemma sumFactorialMoments_eq_integral (s : ℕ) (z : ℂ) (H : ℝ → ℂ)
    (hH : Continuous H) :
    (∑ m ∈ Finset.range s, z ^ m / (m.factorial : ℂ) *
      ∫ t : ℝ in 0..1, (t : ℂ) ^ (m + 1) * H t) =
      ∫ t : ℝ in 0..1,
        (t : ℂ) * (∑ m ∈ Finset.range s, ((t : ℂ) * z) ^ m / (m.factorial : ℂ)) * H t := by
  -- Move the finite sum inside the integral and collect its powers of t.
  have hi (m : ℕ) (_hm : m ∈ Finset.range s) : IntervalIntegrable
      (fun t : ℝ ↦ z ^ m / (m.factorial : ℂ) * ((t : ℂ) ^ (m + 1) * H t))
      MeasureTheory.volume 0 1 := by
    apply Continuous.intervalIntegrable
    fun_prop
  simp_rw [← intervalIntegral.integral_const_mul]
  rw [← intervalIntegral.integral_finsetSum hi]
  apply intervalIntegral.integral_congr
  intro t _
  dsimp only
  rw [Finset.mul_sum, Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro m _
  simp only [mul_pow, pow_succ]
  ring

/-- A pointwise envelope controls the factorial-weighted remainder moments. -/
private lemma norm_sumFactorialMoments_le (s : ℕ) (z : ℂ) (A : ℝ) (hA : 0 ≤ A)
    (hz : ‖z‖ ≤ A) (H : ℝ → ℂ) (B : ℝ → ℝ) (hH : Continuous H) (hB : Continuous B)
    (hbound : ∀ t ∈ Set.Icc (0 : ℝ) 1, ‖H t‖ ≤ B t) :
    ‖∑ m ∈ Finset.range s, z ^ m / (m.factorial : ℂ) *
      ∫ t : ℝ in 0..1, (t : ℂ) ^ (m + 1) * H t‖ ≤
      ∫ t : ℝ in 0..1, t * truncatedExponentialSum s (A * t) * B t := by
  -- Normalize to one integral, then apply the pointwise truncated-exponential norm bound.
  rw [sumFactorialMoments_eq_integral s z H hH]
  have hleft : Continuous (fun t : ℝ ↦
      ‖(t : ℂ) * (∑ m ∈ Finset.range s, ((t : ℂ) * z) ^ m / (m.factorial : ℂ)) * H t‖) := by
    fun_prop
  have hright : Continuous (fun t : ℝ ↦ t * truncatedExponentialSum s (A * t) * B t) := by
    unfold truncatedExponentialSum
    fun_prop
  refine (intervalIntegral.norm_integral_le_integral_norm (zero_le_one : (0 : ℝ) ≤ 1)).trans ?_
  apply intervalIntegral.integral_mono_on (zero_le_one : (0 : ℝ) ≤ 1)
    (hleft.intervalIntegrable 0 1) (hright.intervalIntegrable 0 1)
  intro t ht
  have hzt : ‖(t : ℂ) * z‖ ≤ A * t := by
    rw [norm_mul, Complex.norm_of_nonneg ht.1]
    nlinarith only [mul_le_mul_of_nonneg_left hz ht.1]
  have hsum := norm_truncatedExponentialSum_le s ((t : ℂ) * z) (A * t) hzt
  rw [norm_mul, norm_mul, Complex.norm_of_nonneg ht.1]
  exact mul_le_mul (mul_le_mul_of_nonneg_left hsum ht.1) (hbound t ht)
    (norm_nonneg _) (mul_nonneg ht.1 (truncatedExponentialSum_nonneg s _ (mul_nonneg hA ht.1)))

/-- A bound on the affine factors controls their quadratic product remainder by its mean square. -/
private lemma norm_affineProductRemainder_le {ι : Type*} [Fintype ι] [DecidableEq ι]
    (u : ι → ℂ) (v t : ℝ) (hn : 2 ≤ Fintype.card ι) (hu : ∀ i, ‖u i‖ ≤ v) :
    ‖affineProductRemainder u t‖ ≤ v ^ 2 * (Fintype.card ι : ℝ) *
      ((∑ i, ‖1 - (t : ℂ) * u i‖ ^ 2) / (Fintype.card ι : ℝ)) ^
        (((Fintype.card ι : ℝ) - 1) / 2) := by
  -- Bound each quadratic coefficient before using the sharp omitted-product inequality.
  have hnorm := norm_sum_le Finset.univ (fun i ↦ (u i) ^ 2 *
    ∏ j ∈ Finset.univ.erase i, (1 - (t : ℂ) * u j))
  have hterm (i : ι) (_hi : i ∈ Finset.univ) :
      ‖(u i) ^ 2 * ∏ j ∈ Finset.univ.erase i, (1 - (t : ℂ) * u j)‖ ≤
        v ^ 2 * ∏ j ∈ Finset.univ.erase i, ‖1 - (t : ℂ) * u j‖ := by
    rw [norm_mul, norm_pow, norm_prod]
    exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _) (hu i) 2)
      (Finset.prod_nonneg (fun j _ ↦ norm_nonneg _))
  have hsum := Finset.sum_le_sum hterm
  rw [← Finset.mul_sum] at hsum
  have hnonneg (i : ι) : 0 ≤ ‖1 - (t : ℂ) * u i‖ := norm_nonneg _
  have hbound := mul_le_mul_of_nonneg_left (sumOmittedProducts_le_meanSquare _ hn hnonneg)
    (sq_nonneg v)
  calc
    ‖affineProductRemainder u t‖ ≤ v ^ 2 *
        ((Fintype.card ι : ℝ) *
          ((∑ i, ‖1 - (t : ℂ) * u i‖ ^ 2) / (Fintype.card ι : ℝ)) ^
            (((Fintype.card ι : ℝ) - 1) / 2)) := (hnorm.trans hsum).trans hbound
    _ = _ := (mul_assoc _ _ _).symm

/-- Endpoint, origin, and remainder envelopes bound the factorial product identity. -/
private lemma weightedProduct_normMajorant {ι : Type*} [Fintype ι] [DecidableEq ι]
    (s : ℕ) (u : ι → ℂ) (A B C : ℝ) (H : ℝ → ℝ) (hs : 0 < s) (hA : 0 ≤ A)
    (hz : ‖∑ i, u i‖ ≤ A) (hB : ‖affineProduct u 1‖ ≤ B)
    (hC : ‖∫ t : ℝ in 0..1, (t : ℂ) ^ (s - 1) * affineProduct u t‖ ≤ C)
    (hH : Continuous H)
    (hbound : ∀ t ∈ Set.Icc (0 : ℝ) 1, ‖affineProductRemainder u t‖ ≤ H t) :
    1 ≤ truncatedExponentialSum s A * B + A ^ s / ((s - 1).factorial : ℝ) * C +
      ∫ t : ℝ in 0..1, t * truncatedExponentialSum s (A * t) * H t := by
  -- Bound the three terms of the telescoping identity separately before taking their sum.
  let z : ℂ := ∑ i, u i
  let T : ℂ := ∑ m ∈ Finset.range s, z ^ m / (m.factorial : ℂ)
  let I : ℂ := ∫ t : ℝ in 0..1, (t : ℂ) ^ (s - 1) * affineProduct u t
  let R : ℂ := ∑ m ∈ Finset.range s, z ^ m / (m.factorial : ℂ) *
    ∫ t : ℝ in 0..1, (t : ℂ) ^ (m + 1) * affineProductRemainder u t
  have hid : (1 : ℂ) = T * affineProduct u 1 +
      z ^ s / ((s - 1).factorial : ℂ) * I + R := by
    simpa only [Nat.sub_add_cancel hs] using weightedProductTelescoping u (s - 1)
  have hT := norm_truncatedExponentialSum_le s z A hz
  have hfirst : ‖T * affineProduct u 1‖ ≤ truncatedExponentialSum s A * B := by
    rw [norm_mul]
    exact mul_le_mul hT hB (norm_nonneg _) (truncatedExponentialSum_nonneg s A hA)
  have hsecond : ‖z ^ s / ((s - 1).factorial : ℂ) * I‖ ≤
      A ^ s / ((s - 1).factorial : ℝ) * C := by
    rw [norm_mul, norm_div, norm_pow, Complex.norm_natCast]
    exact mul_le_mul
      (div_le_div_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg z) hz s) (Nat.cast_nonneg _))
      hC (norm_nonneg _) (div_nonneg (pow_nonneg hA _) (Nat.cast_nonneg _))
  have hthird := norm_sumFactorialMoments_le s z A hA hz (affineProductRemainder u) H
    (continuous_affineProduct u).2 hH hbound
  have htotal : (1 : ℝ) ≤ ‖T * affineProduct u 1‖ +
      ‖z ^ s / ((s - 1).factorial : ℂ) * I‖ + ‖R‖ := by
    calc
      1 = ‖T * affineProduct u 1 + z ^ s / ((s - 1).factorial : ℂ) * I + R‖ := by
        rw [← hid, norm_one]
      _ ≤ ‖T * affineProduct u 1 + z ^ s / ((s - 1).factorial : ℂ) * I‖ + ‖R‖ :=
        norm_add_le _ _
      _ ≤ _ := add_le_add (norm_add_le _ _) le_rfl
  exact htotal.trans (add_le_add (add_le_add hfirst hsecond) hthird)

/-- The quadratic majorant for a product of scaled reciprocal factors. -/
private def productQuadraticMajorant (a k x t : ℝ) : ℝ :=
  1 - 2 * a * x * t + a ^ 2 * k ^ 2 * t ^ 2

/-- A scaled affine product agrees with the reciprocal-factor spelling. -/
private lemma affineProduct_realScale {ι : Type*} [Fintype ι] (q : ι → ℂ) (a t : ℝ) :
    affineProduct (fun i ↦ (a : ℂ) * q i) t = ∏ i, (1 - (a : ℂ) * t * q i) := by
  -- Commute the real scalar with the interval parameter in each factor.
  apply Finset.prod_congr rfl
  intro i _
  ring

/-- The averaged squared scaled affine factors are bounded by the reciprocal quadratic. -/
private lemma scaledAffineMeanSquare_le {ι : Type*} [Fintype ι] (q : ι → ℂ)
    (a k x t : ℝ) (hn : 0 < Fintype.card ι) (hq : ∀ i, ‖q i‖ ≤ k)
    (hx : (∑ i, (q i).re) / (Fintype.card ι : ℝ) = x) :
    (∑ i, ‖1 - (t : ℂ) * ((a : ℂ) * q i)‖ ^ 2) / (Fintype.card ι : ℝ) ≤
      productQuadraticMajorant a k x t := by
  -- Expand each square once and average its three terms.
  have hnR : (0 : ℝ) < Fintype.card ι := Nat.cast_pos.mpr hn
  have hfactor (i : ι) : 1 - (t : ℂ) * ((a : ℂ) * q i) =
      (1 : ℂ) + ((-a * t : ℝ) : ℂ) * q i := by
    push_cast
    ring
  have hpoint (i : ι) : ‖1 - (t : ℂ) * ((a : ℂ) * q i)‖ ^ 2 ≤
      1 - 2 * a * t * (q i).re + a ^ 2 * t ^ 2 * k ^ 2 := by
    rw [hfactor]
    have hnorm := norm_affine_sq 1 (-a * t) (q i)
    norm_num only [Complex.ofReal_one, one_pow, one_mul] at hnorm
    rw [hnorm]
    have hsq := mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (norm_nonneg _) (hq i) 2) (sq_nonneg (a * t))
    nlinarith only [hsq]
  have hsum := Finset.sum_le_sum (s := Finset.univ) (fun i _ ↦ hpoint i)
  simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_const,
    Finset.card_univ, nsmul_eq_mul, ← Finset.mul_sum] at hsum
  have hx' : ∑ i, (q i).re = x * (Fintype.card ι : ℝ) := (div_eq_iff hnR.ne').mp hx
  apply (div_le_iff₀ hnR).mpr
  dsimp [productQuadraticMajorant]
  nlinarith only [hsum, congrArg (fun z : ℝ ↦ 2 * a * t * z) hx']

/-- The norm of a scaled affine product is bounded by a half-cardinality quadratic power. -/
private lemma norm_scaledAffineProduct_le {ι : Type*} [Fintype ι] (q : ι → ℂ)
    (a k x t : ℝ) (hn : 0 < Fintype.card ι) (hq : ∀ i, ‖q i‖ ≤ k)
    (hx : (∑ i, (q i).re) / (Fintype.card ι : ℝ) = x) :
    ‖affineProduct (fun i ↦ (a : ℂ) * q i) t‖ ≤
      (productQuadraticMajorant a k x t) ^ ((Fintype.card ι : ℝ) / 2) := by
  -- AM–GM transfers the averaged squared-factor estimate to the product.
  have hmean := scaledAffineMeanSquare_le q a k x t hn hq hx
  have hnonneg : 0 ≤
      (∑ i, ‖1 - (t : ℂ) * ((a : ℂ) * q i)‖ ^ 2) / (Fintype.card ι : ℝ) := by positivity
  have hexp : 0 ≤ (Fintype.card ι : ℝ) / 2 := by positivity
  exact (normProduct_le_meanSquare _ hn).trans (Real.rpow_le_rpow hnonneg hmean hexp)

/-- The scaled affine-product remainder is bounded by the omitted-cardinality quadratic power. -/
private lemma norm_scaledAffineRemainder_le {ι : Type*} [Fintype ι] [DecidableEq ι]
    (q : ι → ℂ) (a k x t : ℝ) (hn : 2 ≤ Fintype.card ι) (ha : 0 ≤ a)
    (hq : ∀ i, ‖q i‖ ≤ k) (hx : (∑ i, (q i).re) / (Fintype.card ι : ℝ) = x) :
    ‖affineProductRemainder (fun i ↦ (a : ℂ) * q i) t‖ ≤
      a ^ 2 * (Fintype.card ι : ℝ) * k ^ 2 *
        (productQuadraticMajorant a k x t) ^ (((Fintype.card ι : ℝ) - 1) / 2) := by
  -- The sharp omitted-product estimate uses the same mean-square quadratic as the full product.
  have hn0 : 0 < Fintype.card ι := by omega
  have hu (i : ι) : ‖(a : ℂ) * q i‖ ≤ a * k := by
    rw [norm_mul, Complex.norm_of_nonneg ha]
    exact mul_le_mul_of_nonneg_left (hq i) ha
  have hmean := scaledAffineMeanSquare_le q a k x t hn0 hq hx
  have hnonneg : 0 ≤
      (∑ i, ‖1 - (t : ℂ) * ((a : ℂ) * q i)‖ ^ 2) / (Fintype.card ι : ℝ) := by positivity
  have hexp : 0 ≤ ((Fintype.card ι : ℝ) - 1) / 2 := by
    have hnR : (2 : ℝ) ≤ Fintype.card ι := Nat.cast_le.mpr hn
    linarith
  have hbound := mul_le_mul_of_nonneg_left (Real.rpow_le_rpow hnonneg hmean hexp)
    (mul_nonneg (sq_nonneg (a * k)) (Nat.cast_nonneg (Fintype.card ι)))
  have hnorm := norm_affineProductRemainder_le (fun i ↦ (a : ℂ) * q i) (a * k) t hn hu
  refine (hnorm.trans hbound).trans_eq ?_
  ring

/-- The endpoint and origin contributions to the weighted product majorant. -/
private noncomputable def weightedEndpointMajorant (s n : ℕ) (a k x : ℝ) : ℝ :=
  truncatedExponentialSum s (a * n * k) *
      (productQuadraticMajorant a k x 1) ^ ((n : ℝ) / 2) +
    (a * n * k) ^ s * k ^ n / (((s - 1).factorial : ℝ) * (n + s : ℝ))

/-- The integral remainder contribution to the weighted product majorant. -/
private noncomputable def weightedIntegralMajorant (s n : ℕ) (a k x : ℝ) : ℝ :=
  a ^ 2 * n * k ^ 2 * ∫ t : ℝ in 0..1,
    t * truncatedExponentialSum s (a * n * k * t) *
      (productQuadraticMajorant a k x t) ^ (((n : ℝ) - 1) / 2)

/-- The endpoint majorant is bounded by a finite sum times k to the degree. -/
private lemma weightedEndpointMajorant_le (s n : ℕ) (a k x : ℝ)
    (ha0 : 0 ≤ a) (ha1 : a ≤ 1) (hk : 0 ≤ k)
    (hβ0 : 0 ≤ productQuadraticMajorant a k x 1)
    (hβ1 : productQuadraticMajorant a k x 1 ≤ k ^ 2) :
    weightedEndpointMajorant s n a k x ≤
      (truncatedExponentialSum s (n * k) +
        (n * k) ^ s / (((s - 1).factorial : ℝ) * (n + s : ℝ))) * k ^ n := by
  -- Bound the endpoint power by k^n and increase a*n*k to n*k in both finite terms.
  have hA : 0 ≤ a * (n : ℝ) * k := by positivity
  have hA_le : a * (n : ℝ) * k ≤ n * k := by
    nlinarith only [mul_le_mul_of_nonneg_right ha1 (mul_nonneg (Nat.cast_nonneg n) hk)]
  have hpower := Real.rpow_le_rpow hβ0 hβ1 (div_nonneg (Nat.cast_nonneg n) zero_le_two)
  have hidentity : (k ^ 2) ^ ((n : ℝ) / 2) = k ^ n := by
    have hcancel : (2 : ℝ) * ((n : ℝ) / 2) = n := by ring
    rw [← Real.rpow_natCast_mul hk 2, Nat.cast_ofNat, hcancel, Real.rpow_natCast]
  rw [hidentity] at hpower
  have hfirst := mul_le_mul (truncatedExponentialSum_mono s hA hA_le) hpower
    (Real.rpow_nonneg hβ0 _) (truncatedExponentialSum_nonneg s _ (mul_nonneg
      (Nat.cast_nonneg n) hk))
  have hden : 0 ≤ ((s - 1).factorial : ℝ) * (n + s : ℝ) := by positivity
  have hsecond := div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hA hA_le s) (pow_nonneg hk n)) hden
  refine (add_le_add hfirst hsecond).trans_eq ?_
  ring

/-- The weighted origin bound forces the endpoint and integral majorants to sum to at least one. -/
private lemma weightedProductMajorants_ge_one {ι : Type*} [Fintype ι]
    (s : ℕ) (q : ι → ℂ) (a k x : ℝ) (hs : 0 < s) (hn : 2 ≤ Fintype.card ι)
    (ha : 0 ≤ a) (hk : 0 ≤ k) (hq : ∀ i, ‖q i‖ ≤ k)
    (hx : (∑ i, (q i).re) / (Fintype.card ι : ℝ) = x)
    (horigin : ‖∫ t : ℝ in 0..1, (t : ℂ) ^ (s - 1) *
      ∏ i, (1 - (a : ℂ) * t * q i)‖ ≤ k ^ Fintype.card ι / (Fintype.card ι + s : ℝ)) :
    1 ≤ weightedEndpointMajorant s (Fintype.card ι) a k x +
      weightedIntegralMajorant s (Fintype.card ι) a k x := by
  classical
  -- Apply the norm interface to scaled reciprocal factors and collect the scalar coefficients.
  have hn0 : 0 < Fintype.card ι := by omega
  have hexp : 0 ≤ ((Fintype.card ι : ℝ) - 1) / 2 := by
    have hnR : (2 : ℝ) ≤ Fintype.card ι := Nat.cast_le.mpr hn
    linarith
  have hA : 0 ≤ a * (Fintype.card ι : ℝ) * k := by positivity
  have hz : ‖∑ i, (a : ℂ) * q i‖ ≤ a * (Fintype.card ι : ℝ) * k := by
    have hterm (i : ι) (_hi : i ∈ Finset.univ) : ‖(a : ℂ) * q i‖ ≤ a * k := by
      rw [norm_mul, Complex.norm_of_nonneg ha]
      exact mul_le_mul_of_nonneg_left (hq i) ha
    have hsum := (norm_sum_le Finset.univ _).trans (Finset.sum_le_sum hterm)
    simpa only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
      mul_assoc, mul_left_comm, mul_comm] using hsum
  have hC : ‖∫ t : ℝ in 0..1, (t : ℂ) ^ (s - 1) *
      affineProduct (fun i ↦ (a : ℂ) * q i) t‖ ≤
        k ^ Fintype.card ι / (Fintype.card ι + s : ℝ) := by
    simpa only [affineProduct_realScale] using horigin
  have hH : Continuous (fun t : ℝ ↦ a ^ 2 * (Fintype.card ι : ℝ) * k ^ 2 *
      (productQuadraticMajorant a k x t) ^ (((Fintype.card ι : ℝ) - 1) / 2)) := by
    unfold productQuadraticMajorant
    fun_prop
  have hbound (t : ℝ) (_ht : t ∈ Set.Icc (0 : ℝ) 1) :=
    norm_scaledAffineRemainder_le q a k x t hn ha hq hx
  have hmajorant := weightedProduct_normMajorant s (fun i ↦ (a : ℂ) * q i)
    (a * Fintype.card ι * k) ((productQuadraticMajorant a k x 1) ^ ((Fintype.card ι : ℝ) / 2))
    (k ^ Fintype.card ι / (Fintype.card ι + s : ℝ))
    (fun t ↦ a ^ 2 * (Fintype.card ι : ℝ) * k ^ 2 *
      (productQuadraticMajorant a k x t) ^ (((Fintype.card ι : ℝ) - 1) / 2)) hs hA hz
    (norm_scaledAffineProduct_le q a k x 1 hn0 hq hx) hC hH hbound
  have hpoint (t : ℝ) :
      t * truncatedExponentialSum s (a * Fintype.card ι * k * t) *
        (a ^ 2 * Fintype.card ι * k ^ 2 *
          (productQuadraticMajorant a k x t) ^ (((Fintype.card ι : ℝ) - 1) / 2)) =
        (a ^ 2 * Fintype.card ι * k ^ 2) *
          (t * truncatedExponentialSum s (a * Fintype.card ι * k * t) *
            (productQuadraticMajorant a k x t) ^ (((Fintype.card ι : ℝ) - 1) / 2)) := by ring
  simp_rw [hpoint] at hmajorant
  rw [intervalIntegral.integral_const_mul] at hmajorant
  simpa only [weightedEndpointMajorant, weightedIntegralMajorant, div_eq_mul_inv,
    mul_inv_rev, mul_assoc, mul_left_comm, mul_comm] using hmajorant

/-- Successive exponential moments on the unit interval satisfy integration by parts. -/
private lemma exponentialMoment_succ (m : ℕ) (c : ℝ) :
    c * (∫ t : ℝ in 0..1, t ^ (m + 1) * Real.exp (-c * t)) =
      ((m + 1 : ℕ) : ℝ) * (∫ t : ℝ in 0..1, t ^ m * Real.exp (-c * t)) -
        Real.exp (-c) := by
  -- The derivative of t^(m+1) exp(-c*t) gives the recurrence and its endpoint loss.
  have hd (t : ℝ) : HasDerivAt (fun t : ℝ ↦ t ^ (m + 1) * Real.exp (-c * t))
      (((m + 1 : ℕ) : ℝ) * (t ^ m * Real.exp (-c * t)) -
        c * (t ^ (m + 1) * Real.exp (-c * t))) t := by
    have hp := (hasDerivAt_id t).pow (m + 1)
    have he := ((hasDerivAt_id t).const_mul (-c)).exp
    apply (hp.mul he).congr_deriv
    simp only [Nat.add_sub_cancel, mul_one, Pi.pow_apply, id_eq]
    ring
  have hi (j : ℕ) : IntervalIntegrable (fun t : ℝ ↦ t ^ j * Real.exp (-c * t))
      MeasureTheory.volume 0 1 := by
    apply Continuous.intervalIntegrable
    fun_prop
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ ↦ hd t)
    (((hi m).const_mul ((m + 1 : ℕ) : ℝ)).sub ((hi (m + 1)).const_mul c))
  rw [intervalIntegral.integral_sub, intervalIntegral.integral_const_mul,
    intervalIntegral.integral_const_mul] at hftc
  · simp only [one_pow, one_mul, mul_one, zero_pow (Nat.succ_ne_zero m),
      zero_mul, sub_zero] at hftc
    linarith only [hftc]
  · exact (hi m).const_mul _
  · exact (hi (m + 1)).const_mul _

/-- An exponential moment on the unit interval is bounded by its factorial majorant. -/
private lemma exponentialMoment_le (m : ℕ) (c : ℝ) (hc : 0 < c) :
    (∫ t : ℝ in 0..1, t ^ m * Real.exp (-c * t)) ≤
      (m.factorial : ℝ) / c ^ (m + 1) := by
  -- Discard the positive endpoint loss at each step of the moment recurrence.
  induction m with
  | zero =>
      have he := intervalIntegral.integral_comp_mul_left (a := (0 : ℝ)) (b := 1)
        Real.exp (neg_ne_zero.mpr hc.ne')
      simp only [mul_zero, mul_one, integral_exp, Real.exp_zero, smul_eq_mul,
        inv_neg] at he
      simp only [pow_zero, one_mul, Nat.factorial_zero, Nat.cast_one, zero_add, pow_one,
        one_div]
      rw [he]
      have hexp := Real.exp_pos (-c)
      have hinv : 0 < c⁻¹ := inv_pos.mpr hc
      nlinarith only [mul_pos hinv hexp]
  | succ m ih =>
      have hstep := exponentialMoment_succ m c
      have hbound := mul_le_mul_of_nonneg_left ih (Nat.cast_nonneg (m + 1))
      have hendpoint : 0 ≤ Real.exp (-c) := (Real.exp_pos _).le
      have hnorm : c * ((m + 1).factorial : ℝ) / c ^ (m + 1 + 1) =
          ((m + 1 : ℕ) : ℝ) * ((m.factorial : ℝ) / c ^ (m + 1)) := by
        rw [Nat.factorial_succ, Nat.cast_mul, pow_succ]
        field_simp
      apply (mul_le_mul_iff_right₀ hc).mp
      rw [← mul_div_assoc, hnorm]
      linarith only [hstep, hbound, hendpoint]

/-- The integral of a truncated exponential against t exp(-c*t) has a finite majorant. -/
private lemma integral_truncatedExponential_mul_exp_le (s : ℕ) (A c : ℝ)
    (hA : 0 ≤ A) (hc : 0 < c) :
    (∫ t : ℝ in 0..1, t * truncatedExponentialSum s (A * t) * Real.exp (-c * t)) ≤
      1 / c ^ 2 * ∑ j ∈ Finset.range s, ((j : ℝ) + 1) * (A / c) ^ j := by
  -- Expand the finite sum once and apply the factorial moment bound term by term.
  have hpoint (t : ℝ) :
      t * truncatedExponentialSum s (A * t) * Real.exp (-c * t) =
        ∑ j ∈ Finset.range s, (A ^ j / (j.factorial : ℝ)) *
          (t ^ (j + 1) * Real.exp (-c * t)) := by
    rw [truncatedExponentialSum, Finset.mul_sum, Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro j _
    rw [mul_pow, pow_succ]
    ring
  have hi (j : ℕ) (_hj : j ∈ Finset.range s) : IntervalIntegrable
      (fun t : ℝ ↦ (A ^ j / (j.factorial : ℝ)) * (t ^ (j + 1) * Real.exp (-c * t)))
      MeasureTheory.volume 0 1 := by
    apply Continuous.intervalIntegrable
    fun_prop
  simp_rw [hpoint]
  rw [intervalIntegral.integral_finsetSum hi, Finset.mul_sum]
  apply Finset.sum_le_sum
  intro j _
  rw [intervalIntegral.integral_const_mul]
  have hbound := mul_le_mul_of_nonneg_left (exponentialMoment_le (j + 1) c hc)
    (div_nonneg (pow_nonneg hA j) (Nat.cast_nonneg j.factorial))
  refine hbound.trans_eq ?_
  rw [Nat.factorial_succ, Nat.cast_mul, Nat.cast_add, Nat.cast_one, div_pow,
    pow_add, pow_one]
  have hfact : (j.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero j)
  field_simp
  ring

/-- Exponential decay bounds a truncated-exponential integral of a positive real power. -/
private lemma integral_truncatedExponential_rpow_le (s : ℕ) (A d p : ℝ)
    (β : ℝ → ℝ) (hA : 0 ≤ A) (hd : 0 < d) (hp : 0 < p) (hβ : Continuous β)
    (hβ0 : ∀ t ∈ Set.Icc (0 : ℝ) 1, 0 ≤ β t)
    (hdecay : ∀ t ∈ Set.Icc (0 : ℝ) 1, β t ≤ Real.exp (-d * t)) :
    (∫ t : ℝ in 0..1, t * truncatedExponentialSum s (A * t) * (β t) ^ p) ≤
      1 / (d * p) ^ 2 *
        ∑ j ∈ Finset.range s, ((j : ℝ) + 1) * (A / (d * p)) ^ j := by
  -- Raise the decay estimate to p and then use the finite exponential-moment interface.
  have hp0 : 0 ≤ p := hp.le
  have hleft : Continuous (fun t : ℝ ↦
      t * truncatedExponentialSum s (A * t) * (β t) ^ p) := by
    unfold truncatedExponentialSum
    fun_prop
  have hright : Continuous (fun t : ℝ ↦
      t * truncatedExponentialSum s (A * t) * Real.exp (-(d * p) * t)) := by
    unfold truncatedExponentialSum
    fun_prop
  have hcomp : (∫ t : ℝ in 0..1,
      t * truncatedExponentialSum s (A * t) * (β t) ^ p) ≤
        ∫ t : ℝ in 0..1,
          t * truncatedExponentialSum s (A * t) * Real.exp (-(d * p) * t) := by
    apply intervalIntegral.integral_mono_on (zero_le_one : (0 : ℝ) ≤ 1)
      (hleft.intervalIntegrable 0 1) (hright.intervalIntegrable 0 1)
    intro t ht
    have hpower := Real.rpow_le_rpow (hβ0 t ht) (hdecay t ht) hp.le
    rw [← Real.exp_mul] at hpower
    have hexponent : (-d * t) * p = -(d * p) * t := by ring
    rw [hexponent] at hpower
    exact mul_le_mul_of_nonneg_left hpower
      (mul_nonneg ht.1 (truncatedExponentialSum_nonneg s _ (mul_nonneg hA ht.1)))
  exact hcomp.trans (integral_truncatedExponential_mul_exp_le s A (d * p) hA (mul_pos hd hp))

/-- An exponential quadratic bound yields the explicit finite majorant for the remainder. -/
private lemma weightedRemainder_le_exponentialMajorant (s n : ℕ) (a k x rate : ℝ)
    (hn : 1 < n) (ha : 0 < a) (hk : 0 ≤ k) (hrate : 0 < rate)
    (hβ0 : ∀ t ∈ Set.Icc (0 : ℝ) 1, 0 ≤ productQuadraticMajorant a k x t)
    (hdecay : ∀ t ∈ Set.Icc (0 : ℝ) 1,
      productQuadraticMajorant a k x t ≤ Real.exp (-(rate * a) * t)) :
    weightedIntegralMajorant s n a k x ≤
      4 * n * k ^ 2 / (rate ^ 2 * ((n : ℝ) - 1) ^ 2) *
        ∑ j ∈ Finset.range s,
          ((j : ℝ) + 1) * (2 * n * k / (rate * ((n : ℝ) - 1))) ^ j := by
  -- The rate includes a; its square cancels the prefactor a² of the weighted remainder.
  have hnR : (1 : ℝ) < n := Nat.one_lt_cast.mpr hn
  have hp : 0 < ((n : ℝ) - 1) / 2 := by linarith
  have hβ : Continuous (productQuadraticMajorant a k x) := by
    unfold productQuadraticMajorant
    fun_prop
  have hA : 0 ≤ a * (n : ℝ) * k := by positivity
  have hbound := integral_truncatedExponential_rpow_le s (a * n * k) (rate * a)
    (((n : ℝ) - 1) / 2) (productQuadraticMajorant a k x)
    hA (mul_pos hrate ha) hp hβ hβ0 hdecay
  have hscaled := mul_le_mul_of_nonneg_left hbound
    (mul_nonneg (mul_nonneg (sq_nonneg a) (Nat.cast_nonneg n)) (sq_nonneg k))
  have hnne : (n : ℝ) - 1 ≠ 0 := ne_of_gt (sub_pos.mpr hnR)
  have harg : a * n * k / (rate * a * (((n : ℝ) - 1) / 2)) =
      2 * n * k / (rate * ((n : ℝ) - 1)) := by
    field_simp [ha.ne', hrate.ne', hnne]
  have hcoefficient : a ^ 2 * n * k ^ 2 *
      (1 / (rate * a * (((n : ℝ) - 1) / 2)) ^ 2) =
        4 * n * k ^ 2 / (rate ^ 2 * ((n : ℝ) - 1) ^ 2) := by
    field_simp [ha.ne', hrate.ne', hnne]
    ring
  rw [harg, ← mul_assoc, hcoefficient] at hscaled
  exact hscaled

/-- A quadratic with coefficient 5/16 lies below a Gaussian refinement on the unit interval. -/
private lemma quadratic_le_gaussian (u : ℝ) (hu0 : 0 ≤ u) (hu1 : u ≤ 1) :
    1 - u + 5 / 16 * u ^ 2 ≤ Real.exp (-u - u ^ 2 / 10) := by
  -- Multiplication by the reciprocal Gaussian gives a function with nonpositive derivative.
  let F : ℝ → ℝ := fun u ↦ (1 - u + 5 / 16 * u ^ 2) * Real.exp (u + u ^ 2 / 10)
  have hF : Continuous F := by fun_prop
  have hd (u : ℝ) : HasDerivAt F
      (Real.exp (u + u ^ 2 / 10) * u * (u - 1) * (5 * u + 14) / 80) u := by
    have hp := ((hasDerivAt_const u (1 : ℝ)).sub (hasDerivAt_id u)).add
      (((hasDerivAt_id u).pow 2).const_mul (5 / 16))
    have he := ((hasDerivAt_id u).add (((hasDerivAt_id u).pow 2).div_const 10)).exp
    apply (hp.mul he).congr_deriv
    simp only [Pi.pow_apply, Pi.add_apply, Pi.sub_apply, id_eq,
      Nat.cast_ofNat, Nat.reduceSub, pow_one, mul_one]
    ring
  have hanti : AntitoneOn F (Set.Icc (0 : ℝ) 1) := by
    apply antitoneOn_of_hasDerivWithinAt_nonpos (convex_Icc 0 1) hF.continuousOn
    · intro u _
      exact (hd u).hasDerivWithinAt
    · intro u hu
      have hu' := interior_subset hu
      have hfirst := mul_nonpos_of_nonneg_of_nonpos
        (mul_nonneg (Real.exp_pos (u + u ^ 2 / 10)).le hu'.1) (sub_nonpos.mpr hu'.2)
      have hlast : 0 ≤ 5 * u + 14 := by linarith only [hu'.1]
      apply div_nonpos_of_nonpos_of_nonneg
      · exact mul_nonpos_of_nonpos_of_nonneg hfirst hlast
      · norm_num
  have hbound := hanti ⟨le_rfl, zero_le_one⟩ ⟨hu0, hu1⟩ hu0
  simp only [F, zero_pow two_ne_zero, sub_zero, mul_zero, add_zero, zero_div,
    Real.exp_zero, mul_one] at hbound
  have hquot := (le_div_iff₀ (Real.exp_pos (u + u ^ 2 / 10))).mpr hbound
  simpa only [one_div, ← Real.exp_neg, neg_add, sub_eq_add_neg] using hquot

/-- A small quadratic coefficient gives Gaussian decay for the reciprocal-factor majorant. -/
private lemma productQuadraticMajorant_le_gaussian (a k x t : ℝ)
    (ha0 : 0 ≤ a) (ha1 : a ≤ 1) (hk : k ^ 2 ≤ 5 / 16)
    (hlower : 1 - (1 - a ^ 2) * k ^ 2 ≤ 2 * a * x)
    (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    productQuadraticMajorant a k x t ≤ Real.exp (-a * t - (a * t) ^ 2 / 10) := by
  -- The mean constraint supplies a linear loss of at least a*t; compare the residual quadratic.
  have hcoeff : 0 ≤ 1 - (1 + a) * k ^ 2 := by
    nlinarith only [hk, mul_nonneg (sub_nonneg.mpr ha1) (sq_nonneg k)]
  have hlinear : a ≤ 2 * a * x := by
    nlinarith only [hlower, mul_nonneg (sub_nonneg.mpr ha1) hcoeff]
  have hlin := mul_le_mul_of_nonneg_right hlinear ht0
  have hquad := mul_le_mul_of_nonneg_left hk (sq_nonneg (a * t))
  have hpoly : productQuadraticMajorant a k x t ≤ 1 - a * t + 5 / 16 * (a * t) ^ 2 := by
    dsimp only [productQuadraticMajorant]
    nlinarith only [hlin, hquad]
  have hu0 : 0 ≤ a * t := mul_nonneg ha0 ht0
  have hu1 : a * t ≤ 1 := by
    nlinarith only [mul_le_mul_of_nonneg_left ht1 ha0, ha1]
  simpa only [neg_mul] using hpoly.trans (quadratic_le_gaussian (a * t) hu0 hu1)

/-- At a nonpositive argument, the exponential is bounded by its quadratic Taylor polynomial. -/
private lemma exp_neg_le_quadratic (v : ℝ) (hv : 0 ≤ v) :
    Real.exp (-v) ≤ 1 - v + v ^ 2 / 2 := by
  -- The difference has nonnegative derivative by the tangent-line inequality for exp.
  let F : ℝ → ℝ := fun v ↦ 1 - v + v ^ 2 / 2 - Real.exp (-v)
  have hF : Continuous F := by fun_prop
  have hd (v : ℝ) : HasDerivAt F (-1 + v + Real.exp (-v)) v := by
    have hp := ((hasDerivAt_const v (1 : ℝ)).sub (hasDerivAt_id v)).add
      (((hasDerivAt_id v).pow 2).div_const 2)
    apply (hp.sub ((hasDerivAt_id v).neg.exp)).congr_deriv
    simp only [Pi.neg_apply, id_eq, Nat.cast_ofNat, Nat.reduceSub, pow_one, mul_one]
    ring
  have hmono : MonotoneOn F (Set.Icc (0 : ℝ) v) := by
    apply monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc 0 v) hF.continuousOn
    · intro z _
      exact (hd z).hasDerivWithinAt
    · intro z _
      linarith only [Real.add_one_le_exp (-z)]
  have hbound := hmono ⟨le_rfl, hv⟩ ⟨hv, le_rfl⟩ hv
  simp only [F, neg_zero, zero_pow two_ne_zero, sub_zero, zero_div, add_zero,
    Real.exp_zero, sub_self] at hbound
  linarith only [hbound]

/-- A Gaussian real-power bound retains the negative quadratic correction in its majorant. -/
private lemma rpow_le_gaussianCorrection (b u p : ℝ) (hb : 0 ≤ b) (hp : 0 ≤ p)
    (hgaussian : b ≤ Real.exp (-u - u ^ 2 / 10)) :
    b ^ p ≤ Real.exp (-p * u) * (1 - p * u ^ 2 / 10 + p ^ 2 * u ^ 4 / 200) := by
  -- Separate the linear exponential and apply the quadratic upper Taylor bound to the loss.
  have hpower := Real.rpow_le_rpow hb hgaussian hp
  rw [← Real.exp_mul] at hpower
  have hexponent : (-u - u ^ 2 / 10) * p = -p * u + -(p * u ^ 2 / 10) := by ring
  rw [hexponent, Real.exp_add] at hpower
  have hv : 0 ≤ p * u ^ 2 / 10 := by positivity
  have hcorrection := exp_neg_le_quadratic (p * u ^ 2 / 10) hv
  have hpolynomial : 1 - p * u ^ 2 / 10 + (p * u ^ 2 / 10) ^ 2 / 2 =
      1 - p * u ^ 2 / 10 + p ^ 2 * u ^ 4 / 200 := by ring
  rw [hpolynomial] at hcorrection
  exact hpower.trans (mul_le_mul_of_nonneg_left hcorrection (Real.exp_pos _).le)

/-- Polynomial exponential moments are integrable on the positive half-line. -/
private lemma integrableOn_exponentialMoment (m : ℕ) (b : ℝ) (hb : 0 < b) :
    MeasureTheory.IntegrableOn (fun u : ℝ ↦ u ^ m * Real.exp (-b * u)) (Set.Ioi 0) := by
  -- Scale the convergent Gamma integrand, then remove its constant power of b.
  have hshape : 0 < (m : ℝ) + 1 := by positivity
  have hgamma : MeasureTheory.IntegrableOn (fun u : ℝ ↦ Real.exp (-u) * u ^ m)
      (Set.Ioi 0) := by
    simpa only [add_sub_cancel_right, Real.rpow_natCast] using
      Real.GammaIntegral_convergent hshape
  have hgamma' : MeasureTheory.IntegrableOn (fun u : ℝ ↦ Real.exp (-u) * u ^ m)
      (Set.Ioi (b * 0)) := by simpa only [mul_zero] using hgamma
  have hscaled := (MeasureTheory.integrableOn_Ioi_comp_mul_left_iff
    (fun u : ℝ ↦ Real.exp (-u) * u ^ m) 0 hb).mpr hgamma'
  have hpoint (u : ℝ) : (1 / b ^ m) * (Real.exp (-(b * u)) * (b * u) ^ m) =
      u ^ m * Real.exp (-b * u) := by
    rw [mul_pow]
    field_simp
  have hi : MeasureTheory.IntegrableOn
      (fun u : ℝ ↦ (1 / b ^ m) * (Real.exp (-(b * u)) * (b * u) ^ m))
      (Set.Ioi 0) := hscaled.const_mul (1 / b ^ m)
  exact hi.congr_fun (fun u _ ↦ hpoint u) measurableSet_Ioi

/-- The positive-half-line exponential moment equals its factorial divided by a power
of the decay rate. -/
private lemma integral_exponentialMoment (m : ℕ) (b : ℝ) (hb : 0 < b) :
    (∫ u : ℝ in Set.Ioi 0, u ^ m * Real.exp (-b * u)) =
      (m.factorial : ℝ) / b ^ (m + 1) := by
  -- The natural Gamma values turn the general real-power formula into a factorial.
  have hshape : 0 < (m : ℝ) + 1 := by positivity
  have hmoment := Real.integral_rpow_mul_exp_neg_mul_Ioi hshape hb
  simp only [add_sub_cancel_right, Real.rpow_natCast, Real.Gamma_nat_eq_factorial] at hmoment
  rw [← Nat.cast_add_one, Real.rpow_natCast] at hmoment
  simpa only [
    Real.Gamma_nat_eq_factorial, div_pow, one_pow, div_mul_eq_mul_div,
    one_mul, neg_mul] using hmoment

/-- The signed Gaussian correction is a linear combination of three exponential moments. -/
private lemma gaussianCorrection_expand (m : ℕ) (b u : ℝ) :
    u ^ m * Real.exp (-b * u) * (1 - b * u ^ 2 / 10 + b ^ 2 * u ^ 4 / 200) =
      u ^ m * Real.exp (-b * u) -
        (b / 10) * (u ^ (m + 2) * Real.exp (-b * u)) +
        (b ^ 2 / 200) * (u ^ (m + 4) * Real.exp (-b * u)) := by
  -- Keep the negative moment inside an exact identity rather than bounding it separately.
  rw [pow_add, pow_add]
  ring

/-- A polynomial exponential moment with its Gaussian correction is integrable. -/
private lemma integrableOn_gaussianCorrectionMoment (m : ℕ) (b : ℝ) (hb : 0 < b) :
    MeasureTheory.IntegrableOn (fun u : ℝ ↦
      u ^ m * Real.exp (-b * u) * (1 - b * u ^ 2 / 10 + b ^ 2 * u ^ 4 / 200))
      (Set.Ioi 0) := by
  -- Integrability is preserved under the finite signed expansion.
  simp only [gaussianCorrection_expand]
  exact ((integrableOn_exponentialMoment m b hb).sub
    ((integrableOn_exponentialMoment (m + 2) b hb).const_mul (b / 10))).add
      ((integrableOn_exponentialMoment (m + 4) b hb).const_mul (b ^ 2 / 200))

/-- The Gaussian-corrected exponential moment retains its exact negative term. -/
private lemma integral_gaussianCorrectionMoment (j : ℕ) (b : ℝ) (hb : 0 < b) :
    (∫ u : ℝ in Set.Ioi 0,
      u ^ (j + 1) * Real.exp (-b * u) *
        (1 - b * u ^ 2 / 10 + b ^ 2 * u ^ 4 / 200)) =
      ((j + 1).factorial : ℝ) / b ^ (j + 2) -
        ((j + 3).factorial : ℝ) / (10 * b ^ (j + 3)) +
        ((j + 5).factorial : ℝ) / (200 * b ^ (j + 4)) := by
  -- Route correction: a one-sided bound cannot replace a negatively signed moment.
  -- Evaluate the whole signed expression only after all three moments are integrable.
  simp only [gaussianCorrection_expand]
  rw [MeasureTheory.integral_add, MeasureTheory.integral_sub,
    MeasureTheory.integral_const_mul, MeasureTheory.integral_const_mul,
    integral_exponentialMoment, integral_exponentialMoment, integral_exponentialMoment]
  · simp only [pow_add]
    field_simp
  · exact hb
  · exact hb
  · exact hb
  · exact integrableOn_exponentialMoment (j + 1) b hb
  · exact (integrableOn_exponentialMoment (j + 1 + 2) b hb).const_mul (b / 10)
  · exact (integrableOn_exponentialMoment (j + 1) b hb).sub
      ((integrableOn_exponentialMoment (j + 1 + 2) b hb).const_mul (b / 10))
  · exact (integrableOn_exponentialMoment (j + 1 + 4) b hb).const_mul (b ^ 2 / 200)

/-- A truncated exponential times a Gaussian correction expands into corrected moments. -/
private lemma truncatedGaussian_expand (s : ℕ) (A b u : ℝ) :
    u * truncatedExponentialSum s (A * u) * Real.exp (-b * u) *
        (1 - b * u ^ 2 / 10 + b ^ 2 * u ^ 4 / 200) =
      ∑ j ∈ Finset.range s, (A ^ j / (j.factorial : ℝ)) *
        (u ^ (j + 1) * Real.exp (-b * u) *
          (1 - b * u ^ 2 / 10 + b ^ 2 * u ^ 4 / 200)) := by
  -- Distribute only the finite truncated sum; preserve each signed correction as a unit.
  rw [truncatedExponentialSum, Finset.mul_sum, Finset.sum_mul, Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro j _
  rw [mul_pow, pow_succ]
  ring

/-- A truncated exponential with a Gaussian correction is integrable on the positive half-line. -/
private lemma integrableOn_truncatedGaussian (s : ℕ) (A b : ℝ) (hb : 0 < b) :
    MeasureTheory.IntegrableOn (fun u : ℝ ↦
      u * truncatedExponentialSum s (A * u) * Real.exp (-b * u) *
        (1 - b * u ^ 2 / 10 + b ^ 2 * u ^ 4 / 200)) (Set.Ioi 0) := by
  -- A finite sum of the integrable corrected moments remains integrable.
  simp only [truncatedGaussian_expand]
  apply MeasureTheory.integrable_finsetSum
  intro j _
  exact (integrableOn_gaussianCorrectionMoment (j + 1) b hb).const_mul _

/-- The corrected truncated-exponential integral has an exact factorial-free finite sum. -/
private lemma integral_truncatedGaussian (s : ℕ) (A b : ℝ) (hb : 0 < b) :
    (∫ u : ℝ in Set.Ioi 0,
      u * truncatedExponentialSum s (A * u) * Real.exp (-b * u) *
        (1 - b * u ^ 2 / 10 + b ^ 2 * u ^ 4 / 200)) =
      1 / b ^ 2 * ∑ j ∈ Finset.range s, ((j : ℝ) + 1) * (A / b) ^ j *
        (1 - ((j : ℝ) + 2) * (j + 3) / (10 * b) +
          ((j : ℝ) + 2) * (j + 3) * (j + 4) * (j + 5) / (200 * b ^ 2)) := by
  -- Linearity is used only after convergence of every signed moment is established.
  simp only [truncatedGaussian_expand]
  rw [MeasureTheory.integral_finsetSum, Finset.mul_sum]
  · apply Finset.sum_congr rfl
    intro j _
    rw [MeasureTheory.integral_const_mul, integral_gaussianCorrectionMoment j b hb]
    simp only [Nat.factorial_succ, Nat.cast_mul, Nat.cast_add, Nat.cast_one,
      div_pow, pow_add]
    have hfact : (j.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero j)
    field_simp
    ring
  · intro j _
    exact (integrableOn_gaussianCorrectionMoment (j + 1) b hb).const_mul _

/-- The Gaussian correction polynomial is nonnegative for every real argument and rate. -/
private lemma gaussianCorrection_nonneg (b u : ℝ) :
    0 ≤ 1 - b * u ^ 2 / 10 + b ^ 2 * u ^ 4 / 200 := by
  -- Complete the square in b*u²/10.
  nlinarith only [sq_nonneg (b * u ^ 2 - 10)]

/-- Gaussian decay gives a corrected finite-sum bound for the weighted remainder. -/
private lemma correctedGaussianRemainder_le (s n : ℕ) (a k x : ℝ)
    (hn : 1 < n) (ha : 0 < a) (hk : 0 ≤ k)
    (hβ0 : ∀ t ∈ Set.Icc (0 : ℝ) 1, 0 ≤ productQuadraticMajorant a k x t)
    (hdecay : ∀ t ∈ Set.Icc (0 : ℝ) 1,
      productQuadraticMajorant a k x t ≤ Real.exp (-a * t - (a * t) ^ 2 / 10)) :
    let b := ((n : ℝ) - 1) / 2
    weightedIntegralMajorant s n a k x ≤
      n * k ^ 2 / b ^ 2 * ∑ j ∈ Finset.range s, ((j : ℝ) + 1) * (n * k / b) ^ j *
        (1 - ((j : ℝ) + 2) * (j + 3) / (10 * b) +
          ((j : ℝ) + 2) * (j + 3) * (j + 4) * (j + 5) / (200 * b ^ 2)) := by
  -- Rescale u=a*t before extending the entire nonnegative correction to the half-line.
  let b := ((n : ℝ) - 1) / 2
  have hnR : (1 : ℝ) < n := Nat.one_lt_cast.mpr hn
  have hb : 0 < b := by
    dsimp only [b]
    linarith only [hnR]
  have hb0 : 0 ≤ b := hb.le
  let H : ℝ → ℝ := fun u ↦
    u * truncatedExponentialSum s (n * k * u) * Real.exp (-b * u) *
      (1 - b * u ^ 2 / 10 + b ^ 2 * u ^ 4 / 200)
  have hH : Continuous H := by
    unfold H truncatedExponentialSum
    fun_prop
  have hleft : Continuous (fun t : ℝ ↦ a ^ 2 *
      (t * truncatedExponentialSum s (a * n * k * t) *
        (productQuadraticMajorant a k x t) ^ b)) := by
    unfold productQuadraticMajorant truncatedExponentialSum
    fun_prop
  have hright : Continuous (fun t : ℝ ↦ a * H (a * t)) := by fun_prop
  have hcomparison : (∫ t : ℝ in 0..1, a ^ 2 *
      (t * truncatedExponentialSum s (a * n * k * t) *
        (productQuadraticMajorant a k x t) ^ b)) ≤
        ∫ t : ℝ in 0..1, a * H (a * t) := by
    apply intervalIntegral.integral_mono_on zero_le_one
      (hleft.intervalIntegrable 0 1) (hright.intervalIntegrable 0 1)
    intro t ht
    have ht0 : 0 ≤ t := ht.1
    have hgauss : productQuadraticMajorant a k x t ≤
        Real.exp (-(a * t) - (a * t) ^ 2 / 10) := by
      simpa only [neg_mul] using hdecay t ht
    have hpower := rpow_le_gaussianCorrection (productQuadraticMajorant a k x t)
      (a * t) b (hβ0 t ht) hb0 hgauss
    have hargument : 0 ≤ a * (n : ℝ) * k * t := by positivity
    have hnonneg : 0 ≤ a ^ 2 * (t * truncatedExponentialSum s (a * n * k * t)) := by
      exact mul_nonneg (sq_nonneg a) (mul_nonneg ht.1
        (truncatedExponentialSum_nonneg s _ hargument))
    have hscaled := mul_le_mul_of_nonneg_left hpower hnonneg
    have harg : a * (n : ℝ) * k * t = n * k * (a * t) := by ring
    rw [harg] at hscaled ⊢
    dsimp only [H]
    nlinarith only [hscaled]
  have hscale : (∫ t : ℝ in 0..1, a * H (a * t)) = ∫ u : ℝ in 0..a, H u := by
    rw [intervalIntegral.integral_const_mul]
    simpa only [smul_eq_mul, mul_zero, mul_one] using
      intervalIntegral.smul_integral_comp_mul_left H a (a := 0) (b := 1)
  rw [intervalIntegral.integral_const_mul, hscale] at hcomparison
  have hHintegrable : MeasureTheory.IntegrableOn H (Set.Ioi 0) :=
    integrableOn_truncatedGaussian s (n * k) b hb
  have hHnonneg : 0 ≤ᵐ[MeasureTheory.volume.restrict (Set.Ioi 0)] H := by
    filter_upwards [MeasureTheory.ae_restrict_mem measurableSet_Ioi] with u hu
    have hu0 : 0 ≤ u := hu.le
    have hargument : 0 ≤ (n : ℝ) * k * u := by positivity
    exact mul_nonneg
      (mul_nonneg (mul_nonneg hu.le (truncatedExponentialSum_nonneg s _ hargument))
        (Real.exp_pos _).le) (gaussianCorrection_nonneg b u)
  have hsubset : Set.Ioc (0 : ℝ) a ≤ᵐ[MeasureTheory.volume] Set.Ioi 0 := by
    exact Filter.Eventually.of_forall (fun u hu ↦ hu.1)
  have hextend := MeasureTheory.setIntegral_mono_set hHintegrable hHnonneg hsubset
  rw [← intervalIntegral.integral_of_le ha.le] at hextend
  have htotal := mul_le_mul_of_nonneg_left (hcomparison.trans hextend)
    (mul_nonneg (Nat.cast_nonneg n) (sq_nonneg k))
  rw [integral_truncatedGaussian s (n * k) b hb] at htotal
  -- The rescaling cancels a² and leaves exactly the factorial-free corrected sum.
  simpa only [weightedIntegralMajorant, b, div_eq_mul_inv, mul_assoc, mul_left_comm,
    mul_comm, one_mul] using htotal

/-- An upward quadratic nonpositive at both ends is nonpositive between those ends. -/
private lemma upwardQuadratic_nonpos_between (A B C t v : ℝ) (hA : 0 ≤ A)
    (hC : C ≤ 0) (ht : 0 ≤ t) (hv : 0 ≤ v) (hvt : v ≤ t)
    (hqt : C + B * t + A * t ^ 2 ≤ 0) : C + B * v + A * v ^ 2 ≤ 0 := by
  -- Compare t times the interior value with v times the right endpoint value.
  obtain rfl | htpos := ht.eq_or_lt
  · have hvzero : v = 0 := le_antisymm hvt hv
    simpa only [hvzero, mul_zero, zero_pow two_ne_zero, add_zero] using hC
  have hcurve : 0 ≤ A * t * v * (t - v) := by positivity
  have hleft : C * (t - v) ≤ 0 :=
    mul_nonpos_of_nonpos_of_nonneg hC (sub_nonneg.mpr hvt)
  have hright : v * (C + B * t + A * t ^ 2) ≤ 0 :=
    mul_nonpos_of_nonneg_of_nonpos hv hqt
  by_contra h
  have hpositive := mul_pos htpos (lt_of_not_ge h)
  nlinarith only [hcurve, hleft, hright, hpositive]

/-- An upward quadratic nonpositive at zero stays nonnegative after a positive argument
where it is nonnegative. -/
private lemma upwardQuadratic_nonneg_after (A B C t v : ℝ) (hA : 0 ≤ A)
    (hC : C ≤ 0) (ht : 0 < t) (hvt : t ≤ v)
    (hqt : 0 ≤ C + B * t + A * t ^ 2) : 0 ≤ C + B * v + A * v ^ 2 := by
  -- The difference t*q(v) - v*q(t) has two nonnegative factors after t.
  have hv : 0 ≤ v := ht.le.trans hvt
  have hcurve : 0 ≤ A * t * v * (v - t) := by positivity
  have hleft : 0 ≤ -C * (v - t) :=
    mul_nonneg (neg_nonneg.mpr hC) (sub_nonneg.mpr hvt)
  have hright : 0 ≤ v * (C + B * t + A * t ^ 2) := mul_nonneg hv hqt
  by_contra h
  have hnegative := mul_neg_of_pos_of_neg ht (lt_of_not_ge h)
  nlinarith only [hcurve, hleft, hright, hnegative]

/-- A quadratic with a sufficiently negative initial slope lies below an exponential
whenever its right endpoint does. -/
private lemma quadratic_le_exp_of_endpoint (c d e : ℝ) (hc : 0 ≤ c) (he : 0 ≤ e)
    (hcd : c ≤ d) (hend : 1 - d + e ≤ Real.exp (-c))
    (t : ℝ) (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    1 - d * t + e * t ^ 2 ≤ Real.exp (-c * t) := by
  -- After multiplication by exp(c*t), the derivative has an upward quadratic sign.
  let F : ℝ → ℝ := fun v ↦ (1 - d * v + e * v ^ 2) * Real.exp (c * v)
  let q : ℝ → ℝ := fun v ↦ (c - d) + (2 * e - c * d) * v + c * e * v ^ 2
  have hF : Continuous F := by fun_prop
  have hd (v : ℝ) : HasDerivAt F (Real.exp (c * v) * q v) v := by
    have hp := ((hasDerivAt_const v (1 : ℝ)).sub
      ((hasDerivAt_id v).const_mul d)).add (((hasDerivAt_id v).pow 2).const_mul e)
    have hexp := ((hasDerivAt_id v).const_mul c).exp
    apply (hp.mul hexp).congr_deriv
    simp only [q, Pi.pow_apply, Pi.add_apply, Pi.sub_apply, id_eq, Nat.cast_ofNat,
      Nat.reduceSub, pow_one, mul_one]
    ring
  have hzero : F 0 = 1 := by simp only [F, mul_zero, zero_pow two_ne_zero,
    sub_zero, add_zero, Real.exp_zero, mul_one]
  have hone : F 1 ≤ 1 := by
    have hbound := mul_le_mul_of_nonneg_right hend (Real.exp_pos c).le
    simpa only [F, mul_one, one_pow, ← Real.exp_add, neg_add_cancel,
      Real.exp_zero] using hbound
  have hbound : F t ≤ 1 := by
    by_cases hqt : q t ≤ 0
    · have hanti : AntitoneOn F (Set.Icc (0 : ℝ) t) := by
        apply antitoneOn_of_hasDerivWithinAt_nonpos (convex_Icc 0 t) hF.continuousOn
        · intro v _
          exact (hd v).hasDerivWithinAt
        · intro v hv
          have hv' := interior_subset hv
          have hqv := upwardQuadratic_nonpos_between (c * e) (2 * e - c * d)
            (c - d) t v (mul_nonneg hc he) (sub_nonpos.mpr hcd) ht.1 hv'.1 hv'.2 hqt
          exact mul_nonpos_of_nonneg_of_nonpos (Real.exp_pos _).le hqv
      rw [← hzero]
      exact hanti ⟨le_rfl, ht.1⟩ ⟨ht.1, le_rfl⟩ ht.1
    · have htpos : 0 < t := by
        apply lt_of_le_of_ne ht.1
        intro h
        apply hqt
        simp only [← h, q, mul_zero, zero_pow two_ne_zero, add_zero]
        exact sub_nonpos.mpr hcd
      have hmono : MonotoneOn F (Set.Icc t 1) := by
        apply monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc t 1) hF.continuousOn
        · intro v _
          exact (hd v).hasDerivWithinAt
        · intro v hv
          have hv' := interior_subset hv
          have hqv := upwardQuadratic_nonneg_after (c * e) (2 * e - c * d)
            (c - d) t v (mul_nonneg hc he) (sub_nonpos.mpr hcd) htpos hv'.1
            (le_of_not_ge hqt)
          exact mul_nonneg (Real.exp_pos _).le hqv
      exact (hmono ⟨le_rfl, ht.2⟩ ⟨ht.2, le_rfl⟩ ht.2).trans hone
  -- Cancel the positive exponential only after the endpoint bound is established.
  have hscaled := mul_le_mul_of_nonneg_right hbound (Real.exp_pos (-(c * t))).le
  simpa only [F, mul_assoc, ← Real.exp_add, add_neg_cancel, Real.exp_zero,
    mul_one, one_mul, neg_mul] using hscaled

/-- The fifth-degree Taylor polynomial at a nonpositive argument is below the exponential. -/
private lemma quintic_le_exp_neg (y : ℝ) (hy : 0 ≤ y) :
    1 - y + y ^ 2 / 2 - y ^ 3 / 6 + y ^ 4 / 24 - y ^ 5 / 120 ≤ Real.exp (-y) := by
  -- Multiplication by exp(y) leaves a derivative with the sign of -y⁵.
  let F : ℝ → ℝ := fun z ↦
    (1 - z + z ^ 2 / 2 - z ^ 3 / 6 + z ^ 4 / 24 - z ^ 5 / 120) * Real.exp z
  have hF : Continuous F := by fun_prop
  have hd (z : ℝ) : HasDerivAt F (-Real.exp z * z ^ 5 / 120) z := by
    have hp := (((((hasDerivAt_const z (1 : ℝ)).sub (hasDerivAt_id z)).add
      (((hasDerivAt_id z).pow 2).div_const 2)).sub
      (((hasDerivAt_id z).pow 3).div_const 6)).add
      (((hasDerivAt_id z).pow 4).div_const 24)).sub
      (((hasDerivAt_id z).pow 5).div_const 120)
    apply (hp.mul (Real.hasDerivAt_exp z)).congr_deriv
    simp only [Pi.pow_apply, Pi.add_apply, Pi.sub_apply, id_eq, Nat.cast_ofNat,
      Nat.reduceSub, pow_one, mul_one]
    ring
  have hanti : AntitoneOn F (Set.Icc (0 : ℝ) y) := by
    apply antitoneOn_of_hasDerivWithinAt_nonpos (convex_Icc 0 y) hF.continuousOn
    · intro z _
      exact (hd z).hasDerivWithinAt
    · intro z hz
      have hz' := interior_subset hz
      have hden : (0 : ℝ) ≤ 120 := by norm_num
      exact div_nonpos_of_nonpos_of_nonneg
        (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (Real.exp_pos z).le)
          (pow_nonneg hz'.1 5)) hden
  have hbound := hanti ⟨le_rfl, hy⟩ ⟨hy, le_rfl⟩ hy
  have hzero : F 0 = 1 := by norm_num [F]
  rw [hzero] at hbound
  have hscaled := mul_le_mul_of_nonneg_right hbound (Real.exp_pos (-y)).le
  simpa only [F, mul_assoc, ← Real.exp_add, add_neg_cancel, Real.exp_zero,
    mul_one, one_mul] using hscaled

/-- The exponential decay rates for reciprocal quadratics at small natural weights. -/
private noncomputable def quadraticDecayRate (s : ℕ) : ℝ :=
  if s = 2 then 1 / 2 else if s = 3 then 3 / 4 else if s = 4 then 7 / 8 else 1

/-- Reciprocal quadratics at weights two through eight have uniform exponential decay. -/
private lemma productQuadraticMajorant_smallWeight_decay (s : ℕ) (a k x : ℝ)
    (hs : 2 ≤ s) (hsupper : s ≤ 8) (ha0 : 0 ≤ a) (ha1 : a ≤ 1)
    (hk : k = ((s : ℝ) + 1) / (2 * (s : ℝ)))
    (hlower : 1 - (1 - a ^ 2) * k ^ 2 ≤ 2 * a * x)
    (t : ℝ) (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    productQuadraticMajorant a k x t ≤ Real.exp (-(quadraticDecayRate s * a) * t) := by
  -- First obtain a uniform linear loss, with a sharper coefficient at weight two.
  let d : ℝ := if s = 2 then 31 / 32 else 1
  have hlinear : d * a ≤ 2 * a * x := by
    by_cases hs2 : s = 2
    · have hksquare : k ^ 2 = 9 / 16 := by norm_num [hk, hs2]
      rw [hksquare] at hlower
      simp only [d, if_pos hs2]
      nlinarith only [hlower, sq_nonneg (36 * a - 31)]
    · have hs3 : 3 ≤ s := by omega
      have hsR : (3 : ℝ) ≤ s := Nat.cast_le.mpr hs3
      have hk0 : 0 ≤ k := by
        rw [hk]
        positivity
      have hden : 0 < 2 * (s : ℝ) := by positivity
      have hkbound : k ≤ 2 / 3 := by
        rw [hk]
        apply (div_le_iff₀ hden).mpr
        linarith only [hsR]
      have hksquare : k ^ 2 ≤ 1 / 2 := by
        nlinarith only [pow_le_pow_left₀ hk0 hkbound 2]
      have hcoeff : 0 ≤ 1 - (1 + a) * k ^ 2 := by
        nlinarith only [hksquare, mul_nonneg (sub_nonneg.mpr ha1) (sq_nonneg k)]
      simp only [d, if_neg hs2]
      nlinarith only [hlower, mul_nonneg (sub_nonneg.mpr ha1) hcoeff]
  have hpoly : productQuadraticMajorant a k x t ≤
      1 - d * (a * t) + k ^ 2 * (a * t) ^ 2 := by
    dsimp only [productQuadraticMajorant]
    nlinarith only [mul_le_mul_of_nonneg_right hlinear ht.1]
  -- Seven rational endpoint checks allow the shared quadratic comparison to apply.
  have hrate : 0 ≤ quadraticDecayRate s := by
    interval_cases s
    all_goals norm_num [quadraticDecayRate]
  have hslope : quadraticDecayRate s ≤ d := by
    dsimp only [d]
    interval_cases s
    all_goals norm_num [quadraticDecayRate]
  have hend : 1 - d + k ^ 2 ≤
      1 - quadraticDecayRate s + (quadraticDecayRate s) ^ 2 / 2 -
        (quadraticDecayRate s) ^ 3 / 6 + (quadraticDecayRate s) ^ 4 / 24 -
        (quadraticDecayRate s) ^ 5 / 120 := by
    dsimp only [d]
    interval_cases s
    all_goals norm_num [quadraticDecayRate, hk]
  have hu : a * t ∈ Set.Icc (0 : ℝ) 1 := by
    have hproduct : a * t ≤ a := by
      simpa only [mul_one] using mul_le_mul_of_nonneg_left ht.2 ha0
    exact ⟨mul_nonneg ha0 ht.1,
      hproduct.trans ha1⟩
  have hdecay := quadratic_le_exp_of_endpoint (quadraticDecayRate s) d (k ^ 2)
    hrate (sq_nonneg k) hslope (hend.trans (quintic_le_exp_neg _ hrate)) (a * t) hu
  simpa only [mul_assoc, neg_mul] using hpoly.trans hdecay

/-- Rational exponential-moment degree factors decrease above one. -/
private lemma rationalMomentFactor_antitone (x y : ℝ) (hx : 1 < x) (hxy : x ≤ y)
    (j : ℕ) : y ^ (j + 1) / (y - 1) ^ (j + 2) ≤
      x ^ (j + 1) / (x - 1) ^ (j + 2) := by
  -- Both y/(y-1) and 1/(y-1) decrease; their nonnegative product does too.
  have hxpos : 0 < x := lt_trans zero_lt_one hx
  have hypos : 0 < y := lt_of_lt_of_le hxpos hxy
  have hxden : 0 < x - 1 := sub_pos.mpr hx
  have hyden : 0 < y - 1 := sub_pos.mpr (lt_of_lt_of_le hx hxy)
  have hden : x - 1 ≤ y - 1 := sub_le_sub_right hxy 1
  have hratio : y / (y - 1) ≤ x / (x - 1) := by
    apply (div_le_div_iff₀ hyden hxden).mpr
    nlinarith only [hxy]
  have hpower := pow_le_pow_left₀ (div_nonneg hypos.le hyden.le) hratio (j + 1)
  have hfactor (z : ℝ) : z ^ (j + 1) / (z - 1) ^ (j + 2) =
      (z / (z - 1)) ^ (j + 1) / (z - 1) := by
    rw [div_pow, div_div, ← pow_succ]
  rw [hfactor, hfactor]
  exact (div_le_div_of_nonneg_right hpower hyden.le).trans
    (div_le_div_of_nonneg_left
      (pow_nonneg (div_nonneg hxpos.le hxden.le) (j + 1)) hxden hden)

/-- A weighted geometric sum with ratio `(a + 1) / a` has a two-term closed form. -/
private lemma weightedGeometricSum (a : ℝ) (ha : a ≠ 0) (n : ℕ) :
    (∑ j ∈ Finset.range n, ((j : ℝ) + 1) * ((a + 1) / a) ^ j) =
      a ^ 2 + (a * (n : ℝ) - a ^ 2) * ((a + 1) / a) ^ n := by
  -- The successor summand combines with the boundary term of the induction hypothesis.
  induction n with
  | zero => simp only [Finset.range_zero, Finset.sum_empty, Nat.cast_zero,
      mul_zero, zero_sub, pow_zero, mul_one, add_neg_cancel]
  | succ n ih =>
      rw [Finset.sum_range_succ, ih, Nat.cast_succ, pow_succ ((a + 1) / a) n]
      field_simp
      ring

/-- The weighted geometric sum of length s and ratio `(s + 1) / s` equals s². -/
private lemma weightedRatioSum (s : ℕ) (hs : 0 < s) :
    (∑ j ∈ Finset.range s, ((j : ℝ) + 1) * (((s : ℝ) + 1) / s) ^ j) =
      (s : ℝ) ^ 2 := by
  -- The boundary term vanishes when the length equals the denominator parameter.
  have hsne : (s : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hs)
  simpa only [pow_two, sub_self, zero_mul, add_zero] using weightedGeometricSum s hsne s

/-- A binomial power is bounded by a geometric denominator below its pole. -/
private lemma one_add_pow_le_reciprocal (u : ℝ) (hu : 0 ≤ u) (m : ℕ)
    (hmu : (m : ℝ) * u < 1) : (1 + u) ^ m ≤ 1 / (1 - m * u) := by
  -- Each induction step loses at most one further multiple of u in the denominator.
  induction m with
  | zero => simp only [pow_zero, Nat.cast_zero, zero_mul, sub_zero, div_one, le_refl]
  | succ m ih =>
      have hm : (m : ℝ) * u < 1 := by
        rw [Nat.cast_succ] at hmu
        linarith only [hmu, hu]
      have hmden : 0 < 1 - (m : ℝ) * u := sub_pos.mpr hm
      have hsden : 0 < 1 - ((m + 1 : ℕ) : ℝ) * u := sub_pos.mpr hmu
      have hbase : 0 ≤ 1 + u := by positivity
      calc
        (1 + u) ^ (m + 1) = (1 + u) ^ m * (1 + u) := pow_succ _ _
        _ ≤ (1 / (1 - (m : ℝ) * u)) * (1 + u) :=
          mul_le_mul_of_nonneg_right (ih hm) hbase
        _ = (1 + u) / (1 - (m : ℝ) * u) := by ring
        _ ≤ 1 / (1 - ((m + 1 : ℕ) : ℝ) * u) := by
          apply (div_le_div_iff₀ hmden hsden).mpr
          rw [Nat.cast_succ]
          nlinarith only [sq_nonneg u, mul_nonneg (Nat.cast_nonneg m) (sq_nonneg u)]

/-- Powers times a small geometric factor decrease once degree is at least five times
the exponent bound. -/
private lemma degreePower_step (s j n : ℕ) (k : ℝ) (hj : j ≤ s)
    (hn : 5 * s ≤ n) (hnpos : 0 < n) (hk0 : 0 ≤ k) (hk : k ≤ 3 / 4) :
    ((n + 1 : ℕ) : ℝ) ^ j * k ^ (n + 1) ≤ (n : ℝ) ^ j * k ^ n := by
  -- A geometric-denominator estimate bounds the ratio of successive terms by 15/16.
  have hnR : (0 : ℝ) < n := Nat.cast_pos.mpr hnpos
  have hjs : (j : ℝ) ≤ s := Nat.cast_le.mpr hj
  have hns : 5 * (s : ℝ) ≤ n := by exact_mod_cast hn
  have hsmall : (j : ℝ) * (1 / (n : ℝ)) ≤ 1 / 5 := by
    have hdiv : (j : ℝ) / n ≤ 1 / 5 := by
      apply (div_le_iff₀ hnR).mpr
      nlinarith only [hjs, hns]
    simpa only [div_eq_mul_inv, one_div, one_mul] using hdiv
  have hlt : (j : ℝ) * (1 / (n : ℝ)) < 1 := by linarith only [hsmall]
  have hinvnonneg : 0 ≤ 1 / (n : ℝ) := one_div_nonneg.mpr hnR.le
  have hpower := one_add_pow_le_reciprocal (1 / (n : ℝ)) hinvnonneg j hlt
  have hden : (4 / 5 : ℝ) ≤ 1 - (j : ℝ) * (1 / (n : ℝ)) := by
    linarith only [hsmall]
  have hinv : 1 / (1 - (j : ℝ) * (1 / (n : ℝ))) ≤ 5 / 4 := by
    have hdenpos : 0 < 1 - (j : ℝ) * (1 / (n : ℝ)) := by linarith only [hden]
    apply (div_le_iff₀ hdenpos).mpr
    linarith only [hden]
  have hratio : k * (1 + 1 / (n : ℝ)) ^ j ≤ 15 / 16 := by
    have hpowernonneg : 0 ≤ (1 + 1 / (n : ℝ)) ^ j := by positivity
    have huppernonneg : (0 : ℝ) ≤ 3 / 4 := by norm_num
    have hbound := mul_le_mul hk (hpower.trans hinv) hpowernonneg huppernonneg
    norm_num at hbound ⊢
    exact hbound
  have hadd : (n : ℝ) + 1 = n * (1 + 1 / (n : ℝ)) := by field_simp
  have hidentity : ((n + 1 : ℕ) : ℝ) ^ j * k ^ (n + 1) =
      ((n : ℝ) ^ j * k ^ n) * (k * (1 + 1 / (n : ℝ)) ^ j) := by
    rw [Nat.cast_succ, hadd, mul_pow, pow_succ]
    ring
  rw [hidentity]
  have hnonneg : 0 ≤ (n : ℝ) ^ j * k ^ n := by positivity
  have hfinal : ((n : ℝ) ^ j * k ^ n) * (15 / 16) ≤ (n : ℝ) ^ j * k ^ n := by
    nlinarith only [hnonneg]
  exact (mul_le_mul_of_nonneg_left hratio hnonneg).trans hfinal

/-- The degree sequence `n^j*k^n` is nonincreasing above `5*s` for `j ≤ s` and `k ≤ 3/4`. -/
private lemma degreePower_antitone (s j n m : ℕ) (k : ℝ) (hj : j ≤ s)
    (hn : 5 * s ≤ n) (hnpos : 0 < n) (hnm : n ≤ m) (hk0 : 0 ≤ k) (hk : k ≤ 3 / 4) :
    (m : ℝ) ^ j * k ^ m ≤ (n : ℝ) ^ j * k ^ n := by
  -- Iterate the successive-degree comparison, preserving the original threshold.
  induction m, hnm using Nat.le_induction with
  | base => exact le_rfl
  | succ m hnm ih =>
      have hm : 5 * s ≤ m := hn.trans hnm
      have hmpos : 0 < m := lt_of_lt_of_le hnpos hnm
      exact (degreePower_step s j m k hj hm hmpos hk0 hk).trans ih

/-- The finite endpoint majorant decreases with degree beyond five times the weight. -/
private lemma endpointMajorantSequence_antitone (s m n : ℕ) (k : ℝ)
    (hm : 5 * s ≤ m) (hmpos : 0 < m) (hmn : m ≤ n) (hk0 : 0 ≤ k) (hk : k ≤ 3 / 4) :
    (truncatedExponentialSum s (n * k) +
      (n * k) ^ s / (((s - 1).factorial : ℝ) * (n + s : ℝ))) * k ^ n ≤
    (truncatedExponentialSum s (m * k) +
      (m * k) ^ s / (((s - 1).factorial : ℝ) * (m + s : ℝ))) * k ^ m := by
  -- Expand the finite sum and apply the same degree comparison to each power.
  rw [add_mul, add_mul, truncatedExponentialSum, truncatedExponentialSum,
    Finset.sum_mul, Finset.sum_mul]
  apply add_le_add
  · apply Finset.sum_le_sum
    intro j hj
    have hjs : j ≤ s := (Finset.mem_range.mp hj).le
    have hdegree := degreePower_antitone s j m n k hjs hm hmpos hmn hk0 hk
    have hcoeff : 0 ≤ k ^ j / (j.factorial : ℝ) := by positivity
    have hscaled := mul_le_mul_of_nonneg_left hdegree hcoeff
    simpa only [mul_pow, div_eq_mul_inv, mul_assoc, mul_left_comm, mul_comm] using hscaled
  · have hdegree := degreePower_antitone s s m n k le_rfl hm hmpos hmn hk0 hk
    have hcoeff : 0 ≤ k ^ s / ((s - 1).factorial : ℝ) := by positivity
    have hscaled := mul_le_mul_of_nonneg_left hdegree hcoeff
    have hmden : 0 < (m + s : ℝ) := by
      have hmR : (0 : ℝ) < m := Nat.cast_pos.mpr hmpos
      positivity
    have hnmden : (m + s : ℝ) ≤ (n + s : ℝ) := by
      exact_mod_cast Nat.add_le_add_right hmn s
    have hnum : 0 ≤ k ^ s / ((s - 1).factorial : ℝ) * ((m : ℝ) ^ s * k ^ m) :=
      mul_nonneg hcoeff (mul_nonneg (pow_nonneg (Nat.cast_nonneg m) s) (pow_nonneg hk0 m))
    have hbound := (div_le_div_of_nonneg_right hscaled (hmden.le.trans hnmden)).trans
      (div_le_div_of_nonneg_left hnum hmden hnmden)
    simpa only [mul_pow, div_eq_mul_inv, mul_inv_rev, mul_assoc, mul_left_comm, mul_comm]
      using hbound

/-- The explicit exponential-moment bound for a weighted integral remainder. -/
private noncomputable def exponentialRemainderMajorant (s : ℕ) (n k rate : ℝ) : ℝ :=
  4 * n * k ^ 2 / (rate ^ 2 * (n - 1) ^ 2) *
    ∑ j ∈ Finset.range s, ((j : ℝ) + 1) * (2 * n * k / (rate * (n - 1))) ^ j

/-- Exponential remainder majorants are sums of decreasing rational degree factors. -/
private lemma exponentialRemainderMajorant_expansion (s : ℕ) (n k rate : ℝ) :
    exponentialRemainderMajorant s n k rate =
      ∑ j ∈ Finset.range s,
        (4 * k ^ 2 / rate ^ 2 * ((j : ℝ) + 1) * (2 * k / rate) ^ j) *
          (n ^ (j + 1) / (n - 1) ^ (j + 2)) := by
  -- Distribute the prefactor and separate the powers of n from the fixed coefficients.
  rw [exponentialRemainderMajorant, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j _
  simp only [div_eq_mul_inv, mul_pow, pow_add, pow_one, mul_inv_rev]
  ring

/-- The exponential remainder majorant decreases with real degree above one. -/
private lemma exponentialRemainderMajorant_antitone (s : ℕ) (m n k rate : ℝ)
    (hm : 1 < m) (hmn : m ≤ n) (hk : 0 ≤ k) (hrate : 0 ≤ rate) :
    exponentialRemainderMajorant s n k rate ≤ exponentialRemainderMajorant s m k rate := by
  -- All coefficients in the rational-degree expansion are nonnegative.
  rw [exponentialRemainderMajorant_expansion, exponentialRemainderMajorant_expansion]
  apply Finset.sum_le_sum
  intro j _
  apply mul_le_mul_of_nonneg_left (rationalMomentFactor_antitone m n hm hmn j)
  positivity

/-- Degree thresholds at which the elementary exponential decay bounds suffice. -/
private def exponentialDecayDegreeThreshold (s : ℕ) : ℕ :=
  if s = 2 then 150
  else if s = 3 then 120
  else if s = 4 then 110
  else if s = 5 then 72
  else if s = 6 then 98
  else if s = 7 then 128
  else if s = 8 then 162
  else 0

/-- At the seven decay thresholds the rational remainder bound is below `59 / 100`. -/
private lemma exponentialRemainder_at_threshold (s : ℕ) (hs : 2 ≤ s) (hsupper : s ≤ 8) :
    exponentialRemainderMajorant s (exponentialDecayDegreeThreshold s)
      (((s : ℝ) + 1) / (2 * s)) (quadraticDecayRate s) < 59 / 100 := by
  -- Every table entry is verified as an exact rational finite sum.
  interval_cases s
  all_goals norm_num [exponentialRemainderMajorant, exponentialDecayDegreeThreshold,
    quadraticDecayRate, Finset.sum_range_succ]

/-- At the seven decay thresholds the endpoint majorant is below `1 / 100`. -/
private lemma endpointMajorant_at_threshold (s : ℕ) (hs : 2 ≤ s) (hsupper : s ≤ 8) :
    let m := exponentialDecayDegreeThreshold s
    let k := ((s : ℝ) + 1) / (2 * s)
    (truncatedExponentialSum s (m * k) +
      (m * k) ^ s / (((s - 1).factorial : ℝ) * (m + s : ℝ))) * k ^ m < 1 / 100 := by
  -- The endpoint comparisons use only integer powers, factorials, and rational arithmetic.
  dsimp only
  interval_cases s
  all_goals norm_num [exponentialDecayDegreeThreshold, truncatedExponentialSum,
    Finset.sum_range_succ]

/-- Above each small-weight degree threshold the endpoint and remainder sum is below one. -/
private lemma weightedMajorants_above_decayThreshold (s n : ℕ) (a k x : ℝ)
    (hs : 2 ≤ s) (hsupper : s ≤ 8) (hn : exponentialDecayDegreeThreshold s ≤ n)
    (ha0 : 0 < a) (ha1 : a ≤ 1)
    (hk : k = ((s : ℝ) + 1) / (2 * (s : ℝ))) (hx : x ≤ k)
    (hlower : 1 - (1 - a ^ 2) * k ^ 2 ≤ 2 * a * x) :
    weightedEndpointMajorant s n a k x + weightedIntegralMajorant s n a k x < 1 := by
  -- Both majorants decrease with degree, so the seven threshold checks cover the tail.
  have hsR : (2 : ℝ) ≤ s := Nat.cast_le.mpr hs
  have hk0 : 0 ≤ k := by
    rw [hk]
    positivity
  have hsden : 0 < 2 * (s : ℝ) := by positivity
  have hkbound : k ≤ 3 / 4 := by
    rw [hk]
    apply (div_le_iff₀ hsden).mpr
    linarith only [hsR]
  have hm : 5 * s ≤ exponentialDecayDegreeThreshold s := by
    interval_cases s
    all_goals norm_num [exponentialDecayDegreeThreshold]
  have hmone : 1 < exponentialDecayDegreeThreshold s := by
    interval_cases s
    all_goals norm_num [exponentialDecayDegreeThreshold]
  have hn1 : 1 < n := hmone.trans_le hn
  have hrate : 0 < quadraticDecayRate s := by
    interval_cases s
    all_goals norm_num [quadraticDecayRate]
  have hk1 : k ≤ 1 := by linarith only [hkbound]
  have hmpos : 0 < exponentialDecayDegreeThreshold s := by omega
  have hquadratic (t : ℝ) (ht : t ∈ Set.Icc (0 : ℝ) 1) :=
    quadraticMajorant_bounds a k x t ha0.le hk0 hk1
      hx hlower ht.1 ht.2
  have hβ1 : productQuadraticMajorant a k x 1 ≤ k ^ 2 := by
    dsimp only [productQuadraticMajorant]
    nlinarith only [hlower]
  have hendpoint := (weightedEndpointMajorant_le s n a k x ha0.le ha1 hk0
    (hquadratic 1 ⟨zero_le_one, le_rfl⟩).1 hβ1).trans
      (endpointMajorantSequence_antitone s (exponentialDecayDegreeThreshold s) n k
        hm hmpos hn hk0 hkbound)
  have hendpointlt : weightedEndpointMajorant s n a k x < 1 / 100 := by
    rw [hk] at hendpoint
    simpa only [hk] using hendpoint.trans_lt (endpointMajorant_at_threshold s hs hsupper)
  have hβ0 (t : ℝ) (ht : t ∈ Set.Icc (0 : ℝ) 1) := (hquadratic t ht).1
  have hdecay (t : ℝ) (ht : t ∈ Set.Icc (0 : ℝ) 1) :=
    productQuadraticMajorant_smallWeight_decay s a k x hs hsupper ha0.le ha1 hk hlower t ht
  have hremainder := weightedRemainder_le_exponentialMajorant s n a k x
    (quadraticDecayRate s) hn1 ha0 hk0 hrate hβ0 hdecay
  have hmR : (1 : ℝ) < exponentialDecayDegreeThreshold s := Nat.one_lt_cast.mpr hmone
  have hmnR : (exponentialDecayDegreeThreshold s : ℝ) ≤ n := Nat.cast_le.mpr hn
  have hdecrease := exponentialRemainderMajorant_antitone s (exponentialDecayDegreeThreshold s)
    n k (quadraticDecayRate s) hmR hmnR hk0 hrate.le
  have hremainderlt : weightedIntegralMajorant s n a k x < 59 / 100 := by
    have hbound := hremainder.trans hdecrease
    rw [hk] at hbound
    simpa only [hk] using hbound.trans_lt (exponentialRemainder_at_threshold s hs hsupper)
  linarith only [hendpointlt, hremainderlt]

/-- The weighted covariance equals half the weighted sum of products of pairwise differences. -/
private lemma weightedCovarianceDoubleSum {ι : Type*} (S : Finset ι) (w f g : ι → ℝ) :
    (∑ i ∈ S, ∑ j ∈ S, w i * w j * ((f i - f j) * (g i - g j))) =
      2 * ((∑ i ∈ S, w i) * (∑ i ∈ S, w i * f i * g i) -
        (∑ i ∈ S, w i * f i) * (∑ i ∈ S, w i * g i)) := by
  -- Distribute each pairwise difference, then collect the four product sums.
  calc
    _ = ∑ i ∈ S, ∑ j ∈ S,
        ((w i * f i * g i) * w j + w i * (w j * f j * g j) -
          (w i * f i) * (w j * g j) - (w i * g i) * (w j * f j)) := by
      apply Finset.sum_congr rfl
      intro i _
      apply Finset.sum_congr rfl
      intro j _
      ring
    _ = _ := by
      simp only [Finset.sum_sub_distrib, Finset.sum_add_distrib,
        ← Finset.mul_sum, ← Finset.sum_mul]
      ring

/-- Nonnegative weighted pairwise covariance implies the weighted Chebyshev inequality. -/
private lemma weightedChebyshevOfPairwise {ι : Type*} (S : Finset ι) (w f g : ι → ℝ)
    (hw : ∀ i ∈ S, 0 ≤ w i)
    (hfg : ∀ i ∈ S, ∀ j ∈ S, 0 ≤ (f i - f j) * (g i - g j)) :
    (∑ i ∈ S, w i * f i) * (∑ i ∈ S, w i * g i) ≤
      (∑ i ∈ S, w i) * (∑ i ∈ S, w i * f i * g i) := by
  -- Positivity of every summand gives the desired sign in the covariance identity.
  have hnonneg : 0 ≤ ∑ i ∈ S, ∑ j ∈ S, w i * w j * ((f i - f j) * (g i - g j)) := by
    apply Finset.sum_nonneg
    intro i hi
    apply Finset.sum_nonneg
    intro j hj
    exact mul_nonneg (mul_nonneg (hw i hi) (hw j hj)) (hfg i hi j hj)
  rw [weightedCovarianceDoubleSum] at hnonneg
  linarith only [hnonneg]

/-- The sum of the positive indices below s is `s*(s+1)/2`. -/
private lemma sumPositiveIndices (s : ℕ) :
    (∑ j ∈ Finset.range s, ((j : ℝ) + 1)) = (s : ℝ) * (s + 1) / 2 := by
  -- Adding the next positive index preserves the triangular-number formula.
  induction s with
  | zero => simp only [Finset.range_zero, Finset.sum_empty, Nat.cast_zero, zero_mul, zero_div]
  | succ s ih =>
      rw [Finset.sum_range_succ, ih, Nat.cast_succ]
      ring

/-- The sum of three consecutive rising factors has a quartic closed form. -/
private lemma sumRisingCubic (s : ℕ) :
    (∑ j ∈ Finset.range s, ((j : ℝ) + 1) * (j + 2) * (j + 3)) =
      (s : ℝ) * (s + 1) * (s + 2) * (s + 3) / 4 := by
  -- The quartic boundary term telescopes across the final cubic summand.
  induction s with
  | zero => simp only [Finset.range_zero, Finset.sum_empty, Nat.cast_zero, zero_mul, zero_div]
  | succ s ih =>
      rw [Finset.sum_range_succ, ih, Nat.cast_succ]
      ring

/-- Increasing geometric weights raise the mean of `(j+2)*(j+3)` with base weights `j+1`. -/
private lemma risingQuadraticWeightedMean_ge (s : ℕ) (z : ℝ) (hs : 0 < s) (hz : 1 ≤ z) :
    (s + 2 : ℝ) * (s + 3) / 2 *
        (∑ j ∈ Finset.range s, ((j : ℝ) + 1) * z ^ j) ≤
      ∑ j ∈ Finset.range s, ((j : ℝ) + 1) * z ^ j * (((j : ℝ) + 2) * (j + 3)) := by
  -- Chebyshev compares the weighted mean with the exact unweighted rising-factor mean.
  have hg : Monotone (fun j : ℕ ↦ ((j : ℝ) + 2) * (j + 3)) := by
    intro i j hij
    have hcast : (i : ℝ) ≤ j := Nat.cast_le.mpr hij
    have hi0 : 0 ≤ (i : ℝ) + 3 := by positivity
    have hj0 : 0 ≤ (j : ℝ) + 2 := by positivity
    have htwo : (i : ℝ) + 2 ≤ j + 2 := by linarith only [hcast]
    have hthree : (i : ℝ) + 3 ≤ j + 3 := by linarith only [hcast]
    exact mul_le_mul htwo hthree hi0 hj0
  have hw (j : ℕ) (_hj : j ∈ Finset.range s) : 0 ≤ (j : ℝ) + 1 := by positivity
  have hpair (i : ℕ) (_hi : i ∈ Finset.range s) (j : ℕ) (_hj : j ∈ Finset.range s) :
      0 ≤ (z ^ i - z ^ j) *
        (((i : ℝ) + 2) * (i + 3) - (((j : ℝ) + 2) * (j + 3))) := by
    rcases le_total i j with hij | hji
    · exact mul_nonneg_of_nonpos_of_nonpos (sub_nonpos.mpr (pow_le_pow_right₀ hz hij))
        (sub_nonpos.mpr (hg hij))
    · exact mul_nonneg (sub_nonneg.mpr (pow_le_pow_right₀ hz hji))
        (sub_nonneg.mpr (hg hji))
  have hbound := weightedChebyshevOfPairwise (Finset.range s)
    (fun j : ℕ ↦ (j : ℝ) + 1) (fun j ↦ z ^ j)
    (fun j ↦ ((j : ℝ) + 2) * (j + 3)) hw hpair
  simp only [← mul_assoc, sumPositiveIndices, sumRisingCubic] at hbound
  have hsR : (0 : ℝ) < s := Nat.cast_pos.mpr hs
  have hpositive : 0 < (s : ℝ) * (s + 1) / 2 := by positivity
  apply (mul_le_mul_iff_right₀ hpositive).mp
  simp only [← mul_assoc]
  nlinarith only [hbound]

/-- Weighted Chebyshev and the largest fourth rising factor bound the corrected geometric sum. -/
private lemma correctedGeometricSum_le (s : ℕ) (z b : ℝ) (hs : 0 < s)
    (hz : 1 ≤ z) (hb : 0 < b) :
    (∑ j ∈ Finset.range s, ((j : ℝ) + 1) * z ^ j *
      (1 - ((j : ℝ) + 2) * (j + 3) / (10 * b) +
        ((j : ℝ) + 2) * (j + 3) * (j + 4) * (j + 5) / (200 * b ^ 2))) ≤
      (1 - (s + 2 : ℝ) * (s + 3) / (20 * b) +
        (s + 1 : ℝ) * (s + 2) * (s + 3) * (s + 4) / (200 * b ^ 2)) *
        ∑ j ∈ Finset.range s, ((j : ℝ) + 1) * z ^ j := by
  -- Keep the negative quadratic moment and bound only the positive fourth moment pointwise.
  have hz0 : 0 ≤ z := zero_le_one.trans hz
  have hmax (j : ℕ) (hj : j ∈ Finset.range s) :
      ((j : ℝ) + 2) * (j + 3) * (j + 4) * (j + 5) ≤
        (s + 1 : ℝ) * (s + 2) * (s + 3) * (s + 4) := by
    have hjnat : j + 1 ≤ s := Finset.mem_range.mp hj
    have hjR : (j : ℝ) + 1 ≤ s := by exact_mod_cast hjnat
    have htwo : (j : ℝ) + 2 ≤ s + 1 := by linarith only [hjR]
    have hthree : (j : ℝ) + 3 ≤ s + 2 := by linarith only [hjR]
    have hfour : (j : ℝ) + 4 ≤ s + 3 := by linarith only [hjR]
    have hfive : (j : ℝ) + 5 ≤ s + 4 := by linarith only [hjR]
    have hpair : ((j : ℝ) + 2) * (j + 3) ≤ (s + 1 : ℝ) * (s + 2) := by
      apply mul_le_mul htwo hthree
      · positivity
      · positivity
    have htriple : ((j : ℝ) + 2) * (j + 3) * (j + 4) ≤
        (s + 1 : ℝ) * (s + 2) * (s + 3) := by
      apply mul_le_mul hpair hfour
      · positivity
      · positivity
    apply mul_le_mul htriple hfive
    · positivity
    · positivity
  have hmean := risingQuadraticWeightedMean_ge s z hs hz
  have hdenLinear : (0 : ℝ) ≤ 10 * b := by positivity
  have hmeanScaled := div_le_div_of_nonneg_right hmean hdenLinear
  have hterm (j : ℕ) (hj : j ∈ Finset.range s) :
      ((j : ℝ) + 1) * z ^ j *
        (1 - ((j : ℝ) + 2) * (j + 3) / (10 * b) +
          ((j : ℝ) + 2) * (j + 3) * (j + 4) * (j + 5) / (200 * b ^ 2)) ≤
      ((j : ℝ) + 1) * z ^ j -
        ((j : ℝ) + 1) * z ^ j * (((j : ℝ) + 2) * (j + 3)) / (10 * b) +
        ((s + 1 : ℝ) * (s + 2) * (s + 3) * (s + 4) / (200 * b ^ 2)) *
          (((j : ℝ) + 1) * z ^ j) := by
    have hweight : 0 ≤ ((j : ℝ) + 1) * z ^ j := by positivity
    have hden : 0 ≤ 200 * b ^ 2 := by positivity
    have hfourth := mul_le_mul_of_nonneg_left
      (div_le_div_of_nonneg_right (hmax j hj) hden) hweight
    simp only [div_eq_mul_inv, mul_inv_rev] at hfourth ⊢
    nlinarith only [hfourth]
  have hsum := Finset.sum_le_sum hterm
  simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib,
    ← Finset.sum_div, ← Finset.mul_sum] at hsum
  simp only [div_eq_mul_inv, mul_inv_rev] at hsum hmeanScaled ⊢
  nlinarith only [hsum, hmeanScaled]

/-- A truncated exponential at an argument at least one is bounded by its largest power. -/
private lemma truncatedExponentialSum_le_power (s : ℕ) (A : ℝ) (hA : 1 ≤ A) :
    truncatedExponentialSum s A ≤ (s : ℝ) * A ^ (s - 1) := by
  -- Each factorial denominator is at least one and every exponent is at most s-1.
  unfold truncatedExponentialSum
  calc
    _ ≤ ∑ j ∈ Finset.range s, A ^ (s - 1) := by
      apply Finset.sum_le_sum
      intro j hj
      have hfact : (1 : ℝ) ≤ j.factorial := by exact_mod_cast Nat.factorial_pos j
      have hjbound : j ≤ s - 1 := by
        have hjlt := Finset.mem_range.mp hj
        omega
      exact (div_le_self (pow_nonneg (zero_le_one.trans hA) j) hfact).trans
        (pow_le_pow_right₀ hA hjbound)
    _ = _ := by simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul]

/-- The endpoint finite sum is bounded by `(s+k)*(n*k)^(s-1)*k^n`. -/
private lemma endpointMajorantSequence_le_power (s n : ℕ) (k : ℝ)
    (hs : 0 < s) (hn : 0 < n) (hk : 0 ≤ k) (hA : 1 ≤ (n : ℝ) * k) :
    (truncatedExponentialSum s (n * k) +
      (n * k) ^ s / (((s - 1).factorial : ℝ) * (n + s : ℝ))) * k ^ n ≤
      (s + k) * (n * k) ^ (s - 1) * k ^ n := by
  -- The origin term contributes at most k times the largest truncated power.
  have hS := truncatedExponentialSum_le_power s (n * k) hA
  have hnR : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hfact : (1 : ℝ) ≤ (s - 1).factorial := by exact_mod_cast Nat.factorial_pos (s - 1)
  have hsum : (0 : ℝ) < n + s := by positivity
  have hs0 : (0 : ℝ) ≤ s := Nat.cast_nonneg s
  have hden : (n : ℝ) ≤ ((s - 1).factorial : ℝ) * (n + s : ℝ) := by
    nlinarith only [mul_le_mul_of_nonneg_right hfact hsum.le, hs0]
  have hdenpos : 0 < ((s - 1).factorial : ℝ) * (n + s : ℝ) := hnR.trans_le hden
  have hbase : n * k / (((s - 1).factorial : ℝ) * (n + s : ℝ)) ≤ k := by
    apply (div_le_iff₀ hdenpos).mpr
    nlinarith only [mul_le_mul_of_nonneg_right hden hk]
  have hpows : ((n : ℝ) * k) ^ s = (n * k) ^ (s - 1) * (n * k) := by
    rw [← pow_succ, Nat.sub_add_cancel hs]
  have horigin : (n * k) ^ s / (((s - 1).factorial : ℝ) * (n + s : ℝ)) ≤
      (n * k) ^ (s - 1) * k := by
    rw [hpows, mul_div_assoc]
    exact mul_le_mul_of_nonneg_left hbase (pow_nonneg (zero_le_one.trans hA) _)
  have hbound : truncatedExponentialSum s (n * k) +
      (n * k) ^ s / (((s - 1).factorial : ℝ) * (n + s : ℝ)) ≤
        (s + k) * (n * k) ^ (s - 1) := by nlinarith only [hS, horigin]
  exact mul_le_mul_of_nonneg_right hbound (pow_nonneg hk n)

/-- The weighted geometric sum is bounded by the rational degree majorant. -/
private lemma geometricWeightMajorant_le (s n : ℕ) (hs : 0 < s) (hn : s + 2 < n) :
    let k := ((s : ℝ) + 1) / (2 * s)
    4 * n * k ^ 2 / ((n : ℝ) - 1) ^ 2 *
        (∑ j ∈ Finset.range s, ((j : ℝ) + 1) * (2 * n * k / ((n : ℝ) - 1)) ^ j) ≤
      (s + 1 : ℝ) ^ 2 * (n - 1) / (n * (n - s - 2)) := by
  -- Factor the geometric ratio into a weight ratio and n/(n-1).
  let k : ℝ := ((s : ℝ) + 1) / (2 * s)
  let R : ℝ := (n : ℝ) / ((n : ℝ) - 1)
  let K : ℝ := ((s : ℝ) + 1) / s
  have hsR : (0 : ℝ) < s := Nat.cast_pos.mpr hs
  have hnR : (s : ℝ) + 2 < n := by exact_mod_cast hn
  have hn0 : (0 : ℝ) < n := by linarith only [hnR, hsR]
  have hn1 : 0 < (n : ℝ) - 1 := by linarith only [hnR, hsR]
  have hR : (1 : ℝ) ≤ R := by
    dsimp only [R]
    apply (le_div_iff₀ hn1).mpr
    linarith only [hnR]
  have hK : 0 ≤ K := by
    dsimp only [K]
    positivity
  have hbase : 2 * (n : ℝ) * k / ((n : ℝ) - 1) = R * K := by
    dsimp only [k, R, K]
    field_simp
  have hweighted : (∑ j ∈ Finset.range s, ((j : ℝ) + 1) * K ^ j) = (s : ℝ) ^ 2 :=
    weightedRatioSum s hs
  have hsum : (∑ j ∈ Finset.range s, ((j : ℝ) + 1) * (R * K) ^ j) ≤
      R ^ (s - 1) * (s : ℝ) ^ 2 := by
    calc
      _ ≤ ∑ j ∈ Finset.range s, (((j : ℝ) + 1) * K ^ j) * R ^ (s - 1) := by
        apply Finset.sum_le_sum
        intro j hj
        have hjlt : j < s := Finset.mem_range.mp hj
        have hjle : j ≤ s - 1 := by omega
        have hp : R ^ j ≤ R ^ (s - 1) := pow_le_pow_right₀ hR hjle
        have hw : 0 ≤ ((j : ℝ) + 1) * K ^ j := by positivity
        have hscaled := mul_le_mul_of_nonneg_left hp hw
        simpa only [mul_pow, mul_assoc, mul_left_comm, mul_comm] using hscaled
      _ = R ^ (s - 1) * (s : ℝ) ^ 2 := by rw [← Finset.sum_mul, hweighted, mul_comm]
  -- The binomial denominator estimate controls the remaining power of n/(n-1).
  have hRidentity : R = 1 + 1 / ((n : ℝ) - 1) := by
    dsimp only [R]
    field_simp
    ring
  have hu : 0 ≤ 1 / ((n : ℝ) - 1) := by positivity
  have hmu : ((s + 1 : ℕ) : ℝ) * (1 / ((n : ℝ) - 1)) < 1 := by
    rw [mul_one_div]
    apply (div_lt_iff₀ hn1).mpr
    push_cast
    linarith only [hnR]
  have hden : 1 - ((s : ℝ) + 1) * (1 / ((n : ℝ) - 1)) =
      ((n : ℝ) - s - 2) / ((n : ℝ) - 1) := by
    field_simp
    ring
  have hpower : R ^ (s + 1) ≤ ((n : ℝ) - 1) / ((n : ℝ) - s - 2) := by
    have hb := one_add_pow_le_reciprocal (1 / ((n : ℝ) - 1)) hu (s + 1) hmu
    rw [← hRidentity] at hb
    simpa only [Nat.cast_add, Nat.cast_one, hden, one_div_div] using hb
  have hcoeff : (4 * (n : ℝ) * k ^ 2 / ((n : ℝ) - 1) ^ 2) * (s : ℝ) ^ 2 =
      (((s : ℝ) + 1) ^ 2 / n) * R ^ 2 := by
    dsimp only [k, R]
    field_simp
    ring
  have hexp : 2 + (s - 1) = s + 1 := by omega
  have hc : 0 ≤ 4 * (n : ℝ) * k ^ 2 / ((n : ℝ) - 1) ^ 2 := by positivity
  have hC : 0 ≤ ((s : ℝ) + 1) ^ 2 / (n : ℝ) := by positivity
  calc
    _ ≤ (4 * (n : ℝ) * k ^ 2 / ((n : ℝ) - 1) ^ 2) *
        (R ^ (s - 1) * (s : ℝ) ^ 2) := by
      rw [hbase]
      exact mul_le_mul_of_nonneg_left hsum hc
    _ = (((s : ℝ) + 1) ^ 2 / n) * R ^ (s + 1) := by
      rw [mul_left_comm _ (R ^ (s - 1)), hcoeff, mul_comm (R ^ (s - 1)),
        mul_assoc, ← pow_add, hexp]
    _ ≤ (((s : ℝ) + 1) ^ 2 / n) * (((n : ℝ) - 1) / ((n : ℝ) - s - 2)) :=
      mul_le_mul_of_nonneg_left hpower hC
    _ = _ := div_mul_div_comm _ _ _ _

/-- An endpoint envelope obtained from the quadratic degree threshold. -/
private noncomputable def weightEndpointEnvelope (s : ℕ) : ℝ :=
  ((s : ℝ) + 1) * ((s : ℝ) + 2) ^ (2 * s - 2) *
    (5 / 9 : ℝ) ^ ((s + 1) ^ 2 + s)

/-- A quadratic prefactor multiplied by geometric decay. -/
private noncomputable def quadraticGeometricDecay (s : ℕ) : ℝ :=
  ((s : ℝ) + 3) ^ 2 * (5 / 9 : ℝ) ^ (2 * s + 4)

/-- Shifting the power base by one increases the relevant power by at most nine. -/
private lemma shiftedPower_le_nine_mul (s : ℕ) :
    ((s : ℝ) + 3) ^ (2 * s - 2) ≤ 9 * ((s : ℝ) + 2) ^ (2 * s - 2) := by
  -- Two blocks of the standard exponential approximation suffice for this power.
  have hbase : (1 : ℝ) ≤ 1 + 1 / ((s : ℝ) + 2) := by
    apply le_add_of_nonneg_right
    positivity
  have hexp : (1 + 1 / ((s : ℝ) + 2)) ^ (s + 2) ≤ Real.exp 1 := by
    simpa only [Nat.cast_add, Nat.cast_ofNat, one_div] using
      (Real.one_add_inv_pow_le_exp (n := s + 2))
  have hblock : (1 + 1 / ((s : ℝ) + 2)) ^ (s + 2) ≤ 3 :=
    hexp.trans (le_of_lt Real.exp_one_lt_three)
  have hm : 2 * s - 2 ≤ (s + 2) * 2 := by omega
  have hratio : (1 + 1 / ((s : ℝ) + 2)) ^ (2 * s - 2) ≤ 9 := by
    calc
      _ ≤ (1 + 1 / ((s : ℝ) + 2)) ^ ((s + 2) * 2) := pow_le_pow_right₀ hbase hm
      _ = ((1 + 1 / ((s : ℝ) + 2)) ^ (s + 2)) ^ 2 := pow_mul _ _ _
      _ ≤ (3 : ℝ) ^ 2 := by
        apply pow_le_pow_left₀
        · positivity
        · exact hblock
      _ = 9 := by norm_num
  have hden : ((s : ℝ) + 2) ≠ 0 := by positivity
  have hfactor : (s : ℝ) + 3 = (1 + 1 / ((s : ℝ) + 2)) * ((s : ℝ) + 2) := by
    rw [add_mul, one_mul, one_div, inv_mul_cancel₀ hden]
    ring
  rw [hfactor, mul_pow]
  have hnonneg : 0 ≤ ((s : ℝ) + 2) ^ (2 * s - 2) := by positivity
  exact mul_le_mul_of_nonneg_right hratio hnonneg

/-- The quadratic-geometric sequence decreases at every step. -/
private lemma quadraticGeometricDecay_step (s : ℕ) :
    quadraticGeometricDecay (s + 1) ≤ quadraticGeometricDecay s := by
  -- The factor (5/9)² absorbs the increase in the quadratic prefactor.
  have hs : (0 : ℝ) ≤ s := Nat.cast_nonneg s
  have hpoly : ((s : ℝ) + 4) ^ 2 * (5 / 9 : ℝ) ^ 2 ≤ ((s : ℝ) + 3) ^ 2 := by
    nlinarith only [sq_nonneg (s : ℝ), hs]
  have hexponent : 2 * (s + 1) + 4 = (2 * s + 4) + 2 := by omega
  calc
    quadraticGeometricDecay (s + 1) =
        (((s : ℝ) + 4) ^ 2 * (5 / 9 : ℝ) ^ 2) * (5 / 9 : ℝ) ^ (2 * s + 4) := by
      simp only [quadraticGeometricDecay, Nat.cast_add, Nat.cast_one, hexponent, pow_add]
      ring
    _ ≤ ((s : ℝ) + 3) ^ 2 * (5 / 9 : ℝ) ^ (2 * s + 4) := by
      apply mul_le_mul_of_nonneg_right hpoly
      positivity
    _ = quadraticGeometricDecay s := rfl

/-- Above index nine, quadratic-geometric decay is bounded by its ninth value. -/
private lemma quadraticGeometricDecay_le (s : ℕ) (hs : 9 ≤ s) :
    quadraticGeometricDecay s ≤ 144 * (5 / 9 : ℝ) ^ 22 := by
  -- Iterate the successive comparison to the fixed rational threshold.
  induction s, hs using Nat.le_induction with
  | base => norm_num [quadraticGeometricDecay]
  | succ s _ ih => exact (quadraticGeometricDecay_step s).trans ih

/-- The successor endpoint envelope separates into a decay factor and the preceding power. -/
private lemma weightEndpointEnvelope_succ (s : ℕ) (hs : 9 ≤ s) :
    weightEndpointEnvelope (s + 1) =
      (((s : ℝ) + 2) * quadraticGeometricDecay s *
        (5 / 9 : ℝ) ^ ((s + 1) ^ 2 + s)) * ((s : ℝ) + 3) ^ (2 * s - 2) := by
  -- Align the two natural exponents before collecting their positive factors.
  have hm : 2 * (s + 1) - 2 = (2 * s - 2) + 2 := by omega
  have he : ((s + 1) + 1) ^ 2 + (s + 1) = ((s + 1) ^ 2 + s) + (2 * s + 4) := by ring
  simp only [weightEndpointEnvelope, quadraticGeometricDecay,
    Nat.cast_add, Nat.cast_one, hm, he, pow_add]
  ring

/-- The endpoint envelope decreases from weight nine onward. -/
private lemma weightEndpointEnvelope_step (s : ℕ) (hs : 9 ≤ s) :
    weightEndpointEnvelope (s + 1) ≤ weightEndpointEnvelope s := by
  have hsR : (9 : ℝ) ≤ s := Nat.cast_le.mpr hs
  have hconstant : (11 / 10 : ℝ) * 9 * 144 * (5 / 9 : ℝ) ^ 22 < 1 := by norm_num
  -- The geometric decay absorbs the remaining linear prefactor.
  have hprefactor : ((s : ℝ) + 2) * 9 * quadraticGeometricDecay s ≤ (s : ℝ) + 1 := by
    calc
      _ ≤ ((11 / 10 : ℝ) * ((s : ℝ) + 1) * 9) * (144 * (5 / 9 : ℝ) ^ 22) := by
        apply mul_le_mul
        · nlinarith only [hsR]
        · exact quadraticGeometricDecay_le s hs
        · unfold quadraticGeometricDecay
          positivity
        · positivity
      _ = ((s : ℝ) + 1) * ((11 / 10 : ℝ) * 9 * 144 * (5 / 9 : ℝ) ^ 22) := by ring
      _ ≤ ((s : ℝ) + 1) * 1 := by
        apply mul_le_mul_of_nonneg_left hconstant.le
        positivity
      _ = (s : ℝ) + 1 := mul_one _
  calc
    weightEndpointEnvelope (s + 1) =
        (((s : ℝ) + 2) * quadraticGeometricDecay s *
          (5 / 9 : ℝ) ^ ((s + 1) ^ 2 + s)) * ((s : ℝ) + 3) ^ (2 * s - 2) :=
      weightEndpointEnvelope_succ s hs
    _ ≤ (((s : ℝ) + 2) * quadraticGeometricDecay s *
          (5 / 9 : ℝ) ^ ((s + 1) ^ 2 + s)) * (9 * ((s : ℝ) + 2) ^ (2 * s - 2)) := by
      apply mul_le_mul_of_nonneg_left (shiftedPower_le_nine_mul s)
      unfold quadraticGeometricDecay
      positivity
    _ = (((s : ℝ) + 2) * 9 * quadraticGeometricDecay s) *
        (((s : ℝ) + 2) ^ (2 * s - 2) * (5 / 9 : ℝ) ^ ((s + 1) ^ 2 + s)) := by ring
    _ ≤ ((s : ℝ) + 1) *
        (((s : ℝ) + 2) ^ (2 * s - 2) * (5 / 9 : ℝ) ^ ((s + 1) ^ 2 + s)) := by
      apply mul_le_mul_of_nonneg_right hprefactor
      positivity
    _ = weightEndpointEnvelope s := by rw [weightEndpointEnvelope, mul_assoc]

/-- The endpoint envelope is below `1 / 200` at every weight at least nine. -/
private lemma weightEndpointEnvelope_lt (s : ℕ) (hs : 9 ≤ s) :
    weightEndpointEnvelope s < 1 / 200 := by
  -- The ninth value is an exact rational check and all later values decrease.
  induction s, hs using Nat.le_induction with
  | base => norm_num [weightEndpointEnvelope]
  | succ s hs ih => exact (weightEndpointEnvelope_step s hs).trans_lt ih

/-- The corrected rational Gaussian majorant is strictly below `199 / 200` past the
quadratic degree threshold. -/
private lemma gaussianRationalMajorant_lt (s n : ℝ) (hs : 9 ≤ s)
    (hn : (s + 1) ^ 2 + 1 ≤ n) :
    ((s + 1) ^ 2 * (n - 1) / (n * (n - s - 2))) *
      (1 - (s + 2) * (s + 3) / (10 * (n - 1)) +
        (s + 1) * (s + 2) * (s + 3) * (s + 4) /
          (50 * (n - 1) ^ 2)) < 199 / 200 := by
  -- Shift both parameters to the corner of their admissible region.
  have hgap : 0 < n - s - 2 := by nlinarith only [hn, hs, sq_nonneg s]
  have hnpos : 0 < n := by linarith only [hgap, hs]
  have hmpos : 0 < n - 1 := by linarith only [hgap, hs]
  have hden : 0 < (n - 1) * n * (n - s - 2) :=
    mul_pos (mul_pos hmpos hnpos) hgap
  let e := s - 9
  let d := n - (s + 1) ^ 2 - 1
  have he : 0 ≤ e := sub_nonneg.mpr hs
  have hd : 0 ≤ d := by
    dsimp only [d]
    linarith only [hn]
  let q := (n - 1) ^ 2 - (s + 2) * (s + 3) * (n - 1) / 10 +
    (s + 1) * (s + 2) * (s + 3) * (s + 4) / 50
  let D := (199 / 200 : ℝ) * (n - 1) * n * (n - s - 2) - (s + 1) ^ 2 * q
  -- The cleared denominator difference has a positive coefficient certificate.
  have hidentity : 200 * D =
      (e + 10) ^ 3 * (15 * e ^ 3 + 287 * e ^ 2 + 1435 * e + 427) +
      d * (217 * e ^ 4 + 8342 * e ^ 3 + 120498 * e ^ 2 +
        775161 * e + 1873810) +
      d ^ 2 * (397 * e ^ 2 + 7741 * e + 37909) + 199 * d ^ 3 := by
    dsimp only [D, q, e, d]
    ring
  have hpositive : 0 < 200 * D := by
    rw [hidentity]
    positivity
  have hnormalize :
      ((s + 1) ^ 2 * (n - 1) / (n * (n - s - 2))) *
        (1 - (s + 2) * (s + 3) / (10 * (n - 1)) +
          (s + 1) * (s + 2) * (s + 3) * (s + 4) / (50 * (n - 1) ^ 2)) =
      (s + 1) ^ 2 * q / ((n - 1) * n * (n - s - 2)) := by
    dsimp only [q]
    field_simp [hnpos.ne', hmpos.ne', hgap.ne']
  rw [hnormalize, div_lt_iff₀ hden]
  dsimp only [D] at hpositive
  linarith only [hpositive]

/-- At weights at least nine the Gaussian correction bounds the remainder by `199 / 200`. -/
private lemma weightedIntegralMajorant_largeWeight_lt (s n : ℕ) (a k x : ℝ)
    (hs : 9 ≤ s) (hn : (s + 1) ^ 2 < n) (ha : 0 < a) (ha1 : a ≤ 1)
    (hk : k = ((s : ℝ) + 1) / (2 * (s : ℝ))) (hx : x ≤ k)
    (hlower : 1 - (1 - a ^ 2) * k ^ 2 ≤ 2 * a * x) :
    weightedIntegralMajorant s n a k x < 199 / 200 := by
  -- Use the exact corrected moments before any estimate of their signed sum.
  have hspos : 0 < s := by omega
  have hsR : (9 : ℝ) ≤ s := Nat.cast_le.mpr hs
  have hsn : s + 2 < n := by nlinarith only [hn, hs]
  have hn1 : 1 < n := by omega
  have hnR : (1 : ℝ) < n := Nat.one_lt_cast.mpr hn1
  have hnbase : (s + 1 : ℝ) ^ 2 + 1 ≤ n := by
    exact_mod_cast Nat.succ_le_of_lt hn
  have hsden : 0 < 2 * (s : ℝ) := by positivity
  have hk0 : 0 ≤ k := by
    rw [hk]
    positivity
  have hkbound : k ≤ 5 / 9 := by
    rw [hk]
    apply (div_le_iff₀ hsden).mpr
    linarith only [hsR]
  have hkhalf : 1 / 2 ≤ k := by
    rw [hk]
    apply (le_div_iff₀ hsden).mpr
    linarith only [hsR]
  have hk1 : k ≤ 1 := by linarith only [hkbound]
  have hkgauss : k ^ 2 ≤ 5 / 16 := by
    nlinarith only [pow_le_pow_left₀ hk0 hkbound 2]
  have hβ0 (t : ℝ) (ht : t ∈ Set.Icc (0 : ℝ) 1) :=
    (quadraticMajorant_bounds a k x t ha.le hk0 hk1 hx hlower ht.1 ht.2).1
  have hgauss (t : ℝ) (ht : t ∈ Set.Icc (0 : ℝ) 1) :=
    productQuadraticMajorant_le_gaussian a k x t ha.le ha1 hkgauss hlower ht.1 ht.2
  let b := ((n : ℝ) - 1) / 2
  let z := n * k / b
  have hb : 0 < b := by
    dsimp only [b]
    linarith only [hnR]
  have hz : 1 ≤ z := by
    apply (le_div_iff₀ hb).mpr
    dsimp only [b]
    nlinarith only [mul_le_mul_of_nonneg_left hkhalf (Nat.cast_nonneg n)]
  let B := 1 - (s + 2 : ℝ) * (s + 3) / (10 * ((n : ℝ) - 1)) +
    (s + 1 : ℝ) * (s + 2) * (s + 3) * (s + 4) / (50 * ((n : ℝ) - 1) ^ 2)
  have hB : 1 - (s + 2 : ℝ) * (s + 3) / (20 * b) +
      (s + 1 : ℝ) * (s + 2) * (s + 3) * (s + 4) / (200 * b ^ 2) = B := by
    dsimp only [B, b]
    field_simp
    ring
  have hB0 : 0 ≤ B := by
    have hden : 0 < 10 * ((n : ℝ) - 1) := by positivity
    have hnegative : (s + 2 : ℝ) * (s + 3) / (10 * ((n : ℝ) - 1)) ≤ 1 := by
      apply (div_le_iff₀ hden).mpr
      nlinarith only [hnbase, hsR, sq_nonneg (s : ℝ)]
    have hpositive : 0 ≤ (s + 1 : ℝ) * (s + 2) * (s + 3) * (s + 4) /
        (50 * ((n : ℝ) - 1) ^ 2) := by positivity
    dsimp only [B]
    linarith only [hnegative, hpositive]
  have hC : (n : ℝ) * k ^ 2 / b ^ 2 = 4 * n * k ^ 2 / ((n : ℝ) - 1) ^ 2 := by
    dsimp only [b]
    field_simp
    ring
  have hzformula : z = 2 * n * k / ((n : ℝ) - 1) := by
    dsimp only [z, b]
    field_simp
  have hC0 : 0 ≤ (n : ℝ) * k ^ 2 / b ^ 2 := by positivity
  have hcorrected := correctedGaussianRemainder_le s n a k x hn1 ha hk0 hβ0 hgauss
  have hsum := mul_le_mul_of_nonneg_left (correctedGeometricSum_le s z b hspos hz hb) hC0
  have hbound := hcorrected.trans hsum
  rw [hB, hC, hzformula] at hbound
  have hgeom := geometricWeightMajorant_le s n hspos hsn
  dsimp only at hgeom
  rw [← hk] at hgeom
  have hfinal := mul_le_mul_of_nonneg_left hgeom hB0
  have hcomparison : weightedIntegralMajorant s n a k x ≤
      (s + 1 : ℝ) ^ 2 * ((n : ℝ) - 1) / (n * ((n : ℝ) - s - 2)) * B := by
    apply hbound.trans
    simpa only [mul_assoc, mul_left_comm, mul_comm] using hfinal
  exact hcomparison.trans_lt (gaussianRationalMajorant_lt s n hsR hnbase)

/-- At weights at least nine the endpoint majorant is below `1 / 200`. -/
private lemma weightedEndpointMajorant_largeWeight_lt (s n : ℕ) (a k x : ℝ)
    (hs : 9 ≤ s) (hn : (s + 1) ^ 2 < n) (ha0 : 0 ≤ a) (ha1 : a ≤ 1)
    (hk : k = ((s : ℝ) + 1) / (2 * (s : ℝ)))
    (hβ0 : 0 ≤ productQuadraticMajorant a k x 1)
    (hβ1 : productQuadraticMajorant a k x 1 ≤ k ^ 2) :
    weightedEndpointMajorant s n a k x < 1 / 200 := by
  -- First decrease the degree to the first integer above its quadratic threshold.
  let m := (s + 1) ^ 2 + 1
  have hspos : 0 < s := by omega
  have hsR : (9 : ℝ) ≤ s := Nat.cast_le.mpr hs
  have hmpos : 0 < m := by
    dsimp only [m]
    positivity
  have hm5 : 5 * s ≤ m := by
    have hsquare := Nat.mul_le_mul_left s hs
    dsimp only [m]
    nlinarith only [hs, hsquare]
  have hmn : m ≤ n := Nat.succ_le_of_lt hn
  have hsden : 0 < 2 * (s : ℝ) := by positivity
  have hk0 : 0 ≤ k := by
    rw [hk]
    positivity
  have hkbound : k ≤ 5 / 9 := by
    rw [hk]
    apply (div_le_iff₀ hsden).mpr
    linarith only [hsR]
  have hkthree : k ≤ 3 / 4 := by linarith only [hkbound]
  have hkhalf : 1 / 2 ≤ k := by
    rw [hk]
    apply (le_div_iff₀ hsden).mpr
    linarith only [hsR]
  have hmR : (m : ℝ) = ((s : ℝ) + 1) ^ 2 + 1 := by
    simp only [m, Nat.cast_add, Nat.cast_pow, Nat.cast_one]
  have hm2 : (2 : ℝ) ≤ m := by
    rw [hmR]
    nlinarith only [hsR]
  have hA : 1 ≤ (m : ℝ) * k := by
    nlinarith only [mul_le_mul_of_nonneg_left hkhalf (Nat.cast_nonneg m), hm2]
  have hendpoint := (weightedEndpointMajorant_le s n a k x ha0 ha1 hk0 hβ0 hβ1).trans
    (endpointMajorantSequence_antitone s m n k hm5 hmpos hmn hk0 hkthree)
  have hcoarse := hendpoint.trans (endpointMajorantSequence_le_power s m k hspos hmpos hk0 hA)
  -- The threshold power is bounded by the uniform envelope in the weight.
  have hmUpper : (m : ℝ) ≤ ((s : ℝ) + 2) ^ 2 := by
    rw [hmR]
    nlinarith only [hsR]
  have hexp2 : 2 * (s - 1) = 2 * s - 2 := by omega
  have hpower := pow_le_pow_left₀ (Nat.cast_nonneg m) hmUpper (s - 1)
  rw [← pow_mul, hexp2] at hpower
  have hsk : (s : ℝ) + k ≤ s + 1 := by linarith only [hkbound]
  have hnpow : 0 ≤ (m : ℝ) ^ (s - 1) := by positivity
  have hspref : 0 ≤ (s : ℝ) + 1 := by positivity
  have hfixed := mul_le_mul hsk hpower hnpow hspref
  have hkp := pow_le_pow_left₀ hk0 hkbound (m + (s - 1))
  have hkpn : 0 ≤ k ^ (m + (s - 1)) := by positivity
  have hupper : 0 ≤ ((s : ℝ) + 1) * ((s : ℝ) + 2) ^ (2 * s - 2) := by positivity
  have hbound := mul_le_mul hfixed hkp hkpn hupper
  have hidentity : (s + k) * (m * k) ^ (s - 1) * k ^ m =
      ((s + k) * (m : ℝ) ^ (s - 1)) * k ^ (m + (s - 1)) := by
    rw [mul_pow, pow_add]
    ring
  have hexp : m + (s - 1) = (s + 1) ^ 2 + s := by
    dsimp only [m]
    omega
  have hcomparison : weightedEndpointMajorant s n a k x ≤ weightEndpointEnvelope s := by
    apply hcoarse.trans
    rw [hidentity, weightEndpointEnvelope, ← hexp]
    exact hbound
  exact hcomparison.trans_lt (weightEndpointEnvelope_lt s hs)

/-- A Bernstein expansion with positive coefficients is positive throughout the unit interval. -/
private lemma positiveBernsteinSum (n : ℕ) (b : Fin (n + 1) → ℝ)
    (hb : ∀ i, 0 < b i) (z : ℝ) (hz : z ∈ Set.Icc (0 : ℝ) 1) :
    0 < ∑ i : Fin (n + 1), b i * (n.choose i : ℝ) * z ^ (i : ℕ) *
      (1 - z) ^ (n - i) := by
  -- At an interior point the zeroth term is positive; at the right endpoint use the last term.
  apply Finset.sum_pos'
  · intro i _
    exact mul_nonneg
      (mul_nonneg (mul_nonneg (hb i).le (Nat.cast_nonneg _)) (pow_nonneg hz.1 _))
      (pow_nonneg (sub_nonneg.mpr hz.2) _)
  · by_cases hright : z = 1
    · refine ⟨Fin.last n, Finset.mem_univ _, ?_⟩
      simpa only [hright, Fin.val_last, Nat.choose_self, Nat.cast_one, mul_one,
        one_pow, sub_self, Nat.sub_self, pow_zero] using hb (Fin.last n)
    · have hzlt : z < 1 := lt_of_le_of_ne hz.2 hright
      refine ⟨⟨0, Nat.zero_lt_succ n⟩, Finset.mem_univ _, ?_⟩
      simpa only [Fin.val_zero, Nat.choose_zero_right, Nat.cast_one, pow_zero,
        mul_one, Nat.sub_zero] using
        mul_pos (hb ⟨0, Nat.zero_lt_succ n⟩) (pow_pos (sub_pos.mpr hzlt) n)

/-- Positivity implication of Lemma A.1. Given a Bernstein expansion on `[L, U]` and
positive coefficients, the function is positive on that interval. The certificates below
supply the expansions for the individual polynomials. -/
private lemma positive_of_bernsteinExpansion (n : ℕ) (F : ℝ → ℝ)
    (b : Fin (n + 1) → ℝ) (L U : ℝ) (hLU : L < U) (hb : ∀ i, 0 < b i)
    (hexp : ∀ z : ℝ, F (L + (U - L) * z) =
      ∑ i : Fin (n + 1), b i * (n.choose i : ℝ) * z ^ (i : ℕ) * (1 - z) ^ (n - i))
    (a : ℝ) (ha : a ∈ Set.Icc L U) : 0 < F a := by
  -- Normalize the interval once and then consume the unit-interval positivity interface.
  let z := (a - L) / (U - L)
  have hden : 0 < U - L := sub_pos.mpr hLU
  have hz0 : 0 ≤ z := div_nonneg (sub_nonneg.mpr ha.1) hden.le
  have hz1 : z ≤ 1 := by
    apply (div_le_iff₀ hden).mpr
    linarith only [ha.2]
  have hrepr : a = L + (U - L) * z := by
    dsimp only [z]
    field_simp
    ring
  rw [hrepr, hexp]
  exact positiveBernsteinSum n b hb z ⟨hz0, hz1⟩

/-- The polynomial certificate for the initial slope of a reciprocal quadratic. -/
private noncomputable def decaySlopePolynomial (s hi : ℕ) (rate a : ℝ) : ℝ :=
  (1 - (1 - a ^ 2) * (((s : ℝ) + 1) / (2 * s)) ^ 2 - rate * a) *
    (2 * s + hi * (1 - a ^ 2)) + 2

/-- The polynomial certificate comparing the reciprocal quadratic endpoint with a Taylor bound. -/
private noncomputable def decayEndpointPolynomial (s hi : ℕ) (rate a : ℝ) : ℝ :=
  (1 - rate * a + (rate * a) ^ 2 / 2 - (rate * a) ^ 3 / 6 +
      (rate * a) ^ 4 / 24 - (rate * a) ^ 5 / 120 - (((s : ℝ) + 1) / (2 * s)) ^ 2) *
    (2 * s + hi * (1 - a ^ 2)) + 2

/-- A positive Bernstein expansion certifies the decay slope on this parameter interval. -/
private lemma slopeCertificate2Degree10Interval1 (a : ℝ) (ha : a ∈ Set.Icc ((1 / 3)) ((2 / 3))) :
    0 < decaySlopePolynomial 2 10 ((13 / 10)) a := by
  -- Check positivity and the polynomial identity independently of the range dispatch.
  refine positive_of_bernsteinExpansion 4 (decaySlopePolynomial 2 10 ((13 / 10)))
    ![(386 / 135),
      (395 / 216),
      (1117 / 1080),
      (569 / 1080),
      (311 / 1080)] (1 / 3) (2 / 3) ?_ ?_ ?_ a ha
  · norm_num
  · intro i
    fin_cases i
    all_goals norm_num
  · intro z
    norm_num [decaySlopePolynomial, Fin.sum_univ_succ, Nat.choose]
    ring

/-- A positive Bernstein expansion certifies the decay slope on this parameter interval. -/
private lemma slopeCertificate2Degree10Interval2 (a : ℝ) (ha : a ∈ Set.Icc ((2 / 3)) (1)) :
    0 < decaySlopePolynomial 2 10 ((13 / 10)) a := by
  -- Check positivity and the polynomial identity independently of the range dispatch.
  refine positive_of_bernsteinExpansion 4 (decaySlopePolynomial 2 10 ((13 / 10)))
    ![(311 / 1080), (53 / 1080), (17 / 216), (43 / 120), (4 / 5)] (2 / 3) 1 ?_ ?_ ?_ a ha
  · norm_num
  · intro i
    fin_cases i
    all_goals norm_num
  · intro z
    norm_num [decaySlopePolynomial, Fin.sum_univ_succ, Nat.choose]
    ring

/-- A positive Bernstein expansion certifies the decay slope on this parameter interval. -/
private lemma slopeCertificate2Degree12Interval3 (a : ℝ) (ha : a ∈ Set.Icc ((1 / 3)) ((2 / 3))) :
    0 < decaySlopePolynomial 2 12 ((5 / 4)) a := by
  -- Check positivity and the polynomial identity independently of the range dispatch.
  refine positive_of_bernsteinExpansion 4 (decaySlopePolynomial 2 12 ((5 / 4)))
    ![(29 / 9), (151 / 72), (89 / 72), (25 / 36), (4 / 9)] (1 / 3) (2 / 3) ?_ ?_ ?_ a ha
  · norm_num
  · intro i
    fin_cases i
    all_goals norm_num
  · intro z
    norm_num [decaySlopePolynomial, Fin.sum_univ_succ, Nat.choose]
    ring

/-- A positive Bernstein expansion certifies the decay slope on this parameter interval. -/
private lemma slopeCertificate2Degree12Interval4 (a : ℝ) (ha : a ∈ Set.Icc ((2 / 3)) (1)) :
    0 < decaySlopePolynomial 2 12 ((5 / 4)) a := by
  -- Check positivity and the polynomial identity independently of the range dispatch.
  refine positive_of_bernsteinExpansion 4 (decaySlopePolynomial 2 12 ((5 / 4)))
    ![(4 / 9), (7 / 36), (17 / 72), (13 / 24), 1] (2 / 3) 1 ?_ ?_ ?_ a ha
  · norm_num
  · intro i
    fin_cases i
    all_goals norm_num
  · intro z
    norm_num [decaySlopePolynomial, Fin.sum_univ_succ, Nat.choose]
    ring

/-- A positive Bernstein expansion certifies the decay slope on this parameter interval. -/
private lemma slopeCertificate2Degree24Interval5 (a : ℝ) (ha : a ∈ Set.Icc ((1 / 3)) (1)) :
    0 < decaySlopePolynomial 2 24 ((11 / 10)) a := by
  -- Check positivity and the polynomial identity independently of the range dispatch.
  refine positive_of_bernsteinExpansion 4 (decaySlopePolynomial 2 24 ((11 / 10)))
    ![(242 / 45), (353 / 180), (2 / 9), (47 / 60), (8 / 5)] (1 / 3) 1 ?_ ?_ ?_ a ha
  · norm_num
  · intro i
    fin_cases i
    all_goals norm_num
  · intro z
    norm_num [decaySlopePolynomial, Fin.sum_univ_succ, Nat.choose]
    ring

/-- A positive Bernstein expansion certifies the decay slope on this parameter interval. -/
private lemma slopeCertificate2Degree29Interval6 (a : ℝ) (ha : a ∈ Set.Icc ((1 / 3)) (1)) :
    0 < decaySlopePolynomial 2 29 (1) a := by
  -- Check positivity and the polynomial identity independently of the range dispatch.
  refine positive_of_bernsteinExpansion 4 (decaySlopePolynomial 2 29 (1))
    ![(188 / 27), (359 / 108), (79 / 54), (23 / 12), 2] (1 / 3) 1 ?_ ?_ ?_ a ha
  · norm_num
  · intro i
    fin_cases i
    all_goals norm_num
  · intro z
    norm_num [decaySlopePolynomial, Fin.sum_univ_succ, Nat.choose]
    ring

/-- A positive Bernstein expansion certifies the decay slope on this parameter interval. -/
private lemma slopeCertificate2Degree149Interval7 (a : ℝ) (ha : a ∈ Set.Icc ((1 / 3)) (1)) :
    0 < decaySlopePolynomial 2 149 ((7 / 10)) a := by
  -- Check positivity and the polynomial identity independently of the range dispatch.
  refine positive_of_bernsteinExpansion 4 (decaySlopePolynomial 2 149 ((7 / 10)))
    ![(5182 / 135), (14353 / 540), (1075 / 54), (1069 / 60), (16 / 5)] (1 / 3) 1 ?_ ?_ ?_ a ha
  · norm_num
  · intro i
    fin_cases i
    all_goals norm_num
  · intro z
    norm_num [decaySlopePolynomial, Fin.sum_univ_succ, Nat.choose]
    ring

/-- A positive Bernstein expansion certifies the decay slope on this parameter interval. -/
private lemma slopeCertificate3Degree119Interval8 (a : ℝ) (ha : a ∈ Set.Icc ((1 / 2)) ((2 / 3))) :
    0 < decaySlopePolynomial 3 119 ((13 / 12)) a := by
  -- Check positivity and the polynomial identity independently of the range dispatch.
  refine positive_of_bernsteinExpansion 4 (decaySlopePolynomial 3 119 ((13 / 12)))
    ![(445 / 32),
      (12385 / 1152),
      (15697 / 1944),
      (45911 / 7776),
      (6161 / 1458)] (1 / 2) (2 / 3) ?_ ?_ ?_ a ha
  · norm_num
  · intro i
    fin_cases i
    all_goals norm_num
  · intro z
    norm_num [decaySlopePolynomial, Fin.sum_univ_succ, Nat.choose]
    ring

/-- A positive Bernstein expansion certifies the decay slope on this parameter interval. -/
private lemma slopeCertificate3Degree119Interval9 (a : ℝ) (ha : a ∈ Set.Icc ((2 / 3)) ((5 / 6))) :
    0 < decaySlopePolynomial 3 119 ((13 / 12)) a := by
  -- Check positivity and the polynomial identity independently of the range dispatch.
  refine positive_of_bernsteinExpansion 4 (decaySlopePolynomial 3 119 ((13 / 12)))
    ![(6161 / 1458),
      (59419 / 23328),
      (3967 / 2916),
      (60799 / 93312),
      (8531 / 23328)] (2 / 3) (5 / 6) ?_ ?_ ?_ a ha
  · norm_num
  · intro i
    fin_cases i
    all_goals norm_num
  · intro z
    norm_num [decaySlopePolynomial, Fin.sum_univ_succ, Nat.choose]
    ring

/-- A positive Bernstein expansion certifies the decay slope on this parameter interval. -/
private lemma slopeCertificate3Degree119Interval10 (a : ℝ) (ha : a ∈ Set.Icc ((5 / 6)) (1)) :
    0 < decaySlopePolynomial 3 119 ((13 / 12)) a := by
  -- Check positivity and the polynomial identity independently of the range dispatch.
  refine positive_of_bernsteinExpansion 4 (decaySlopePolynomial 3 119 ((13 / 12)))
    ![(8531 / 23328), (2483 / 31104), (1687 / 7776), (13 / 18), (3 / 2)] (5 / 6) 1 ?_ ?_ ?_ a ha
  · norm_num
  · intro i
    fin_cases i
    all_goals norm_num
  · intro z
    norm_num [decaySlopePolynomial, Fin.sum_univ_succ, Nat.choose]
    ring

/-- A positive Bernstein expansion certifies the decay slope on this parameter interval. -/
private lemma slopeCertificate4Degree109Interval11 (a : ℝ) (ha : a ∈ Set.Icc ((3 / 5)) ((4 / 5))) :
    0 < decaySlopePolynomial 4 109 ((13 / 12)) a := by
  -- Check positivity and the polynomial identity independently of the range dispatch.
  refine positive_of_bernsteinExpansion 4 (decaySlopePolynomial 4 109 ((13 / 12)))
    ![(1222 / 125),
      (2693 / 400),
      (17419 / 4000),
      (64189 / 24000),
      (39733 / 24000)] (3 / 5) (4 / 5) ?_ ?_ ?_ a ha
  · norm_num
  · intro i
    fin_cases i
    all_goals norm_num
  · intro z
    norm_num [decaySlopePolynomial, Fin.sum_univ_succ, Nat.choose]
    ring

/-- A positive Bernstein expansion certifies the decay slope on this parameter interval. -/
private lemma slopeCertificate4Degree109Interval12 (a : ℝ) (ha : a ∈ Set.Icc ((4 / 5)) (1)) :
    0 < decaySlopePolynomial 4 109 ((13 / 12)) a := by
  -- Check positivity and the polynomial identity independently of the range dispatch.
  refine positive_of_bernsteinExpansion 4 (decaySlopePolynomial 4 109 ((13 / 12)))
    ![(39733 / 24000), (15277 / 24000), (223 / 800), (131 / 240), (4 / 3)] (4 / 5) 1 ?_ ?_ ?_ a ha
  · norm_num
  · intro i
    fin_cases i
    all_goals norm_num
  · intro z
    norm_num [decaySlopePolynomial, Fin.sum_univ_succ, Nat.choose]
    ring

/-- A positive Bernstein expansion certifies the decay slope on this parameter interval. -/
private lemma slopeCertificate5Degree71Interval13 (a : ℝ) (ha : a ∈ Set.Icc ((2 / 3)) (1)) :
    0 < decaySlopePolynomial 5 71 ((13 / 12)) a := by
  -- Check positivity and the polynomial identity independently of the range dispatch.
  refine positive_of_bernsteinExpansion 4 (decaySlopePolynomial 5 71 ((13 / 12)))
    ![(947 / 162), (3559 / 1296), (559 / 600), (29 / 60), (7 / 6)] (2 / 3) 1 ?_ ?_ ?_ a ha
  · norm_num
  · intro i
    fin_cases i
    all_goals norm_num
  · intro z
    norm_num [decaySlopePolynomial, Fin.sum_univ_succ, Nat.choose]
    ring

/-- A positive Bernstein expansion certifies the decay slope on this parameter interval. -/
private lemma slopeCertificate6Degree97Interval14 (a : ℝ) (ha : a ∈ Set.Icc ((5 / 7)) (1)) :
    0 < decaySlopePolynomial 6 97 ((13 / 12)) a := by
  -- Check positivity and the polynomial identity independently of the range dispatch.
  refine positive_of_bernsteinExpansion 4 (decaySlopePolynomial 6 97 ((13 / 12)))
    ![(1901 / 343), (4969 / 2058), (1613 / 2646), (4 / 21), 1] (5 / 7) 1 ?_ ?_ ?_ a ha
  · norm_num
  · intro i
    fin_cases i
    all_goals norm_num
  · intro z
    norm_num [decaySlopePolynomial, Fin.sum_univ_succ, Nat.choose]
    ring

/-- A positive Bernstein expansion certifies the decay slope on this parameter interval. -/
private lemma slopeCertificate7Degree127Interval15 (a : ℝ) (ha : a ∈ Set.Icc ((3 / 4)) ((7 / 8))) :
    0 < decaySlopePolynomial 7 127 ((13 / 12)) a := by
  -- Check positivity and the polynomial identity independently of the range dispatch.
  refine positive_of_bernsteinExpansion 4 (decaySlopePolynomial 7 127 ((13 / 12)))
    ![(1307 / 256),
      (50885 / 14336),
      (234049 / 100352),
      (1758619 / 1204224),
      (279997 / 301056)] (3 / 4) (7 / 8) ?_ ?_ ?_ a ha
  · norm_num
  · intro i
    fin_cases i
    all_goals norm_num
  · intro z
    norm_num [decaySlopePolynomial, Fin.sum_univ_succ, Nat.choose]
    ring

/-- A positive Bernstein expansion certifies the decay slope on this parameter interval. -/
private lemma slopeCertificate7Degree127Interval16 (a : ℝ) (ha : a ∈ Set.Icc ((7 / 8)) (1)) :
    0 < decaySlopePolynomial 7 127 ((13 / 12)) a := by
  -- Check positivity and the polynomial identity independently of the range dispatch.
  refine positive_of_bernsteinExpansion 4 (decaySlopePolynomial 7 127 ((13 / 12)))
    ![(279997 / 301056),
      (481357 / 1204224),
      (5293 / 25088),
      (121 / 336),
      (5 / 6)] (7 / 8) 1 ?_ ?_ ?_ a ha
  · norm_num
  · intro i
    fin_cases i
    all_goals norm_num
  · intro z
    norm_num [decaySlopePolynomial, Fin.sum_univ_succ, Nat.choose]
    ring

/-- A positive Bernstein expansion certifies the decay slope on this parameter interval. -/
private lemma slopeCertificate8Degree161Interval17 (a : ℝ)
    (ha : a ∈ Set.Icc ((7 / 9)) ((23 / 27))) :
    0 < decaySlopePolynomial 8 161 ((13 / 12)) a := by
  -- Check positivity and the polynomial identity independently of the range dispatch.
  refine positive_of_bernsteinExpansion 4 (decaySlopePolynomial 8 161 ((13 / 12)))
    ![(10016 / 2187),
      (41501 / 11664),
      (1694279 / 629856),
      (933977 / 472392),
      (335317 / 236196)] (7 / 9) (23 / 27) ?_ ?_ ?_ a ha
  · norm_num
  · intro i
    fin_cases i
    all_goals norm_num
  · intro z
    norm_num [decaySlopePolynomial, Fin.sum_univ_succ, Nat.choose]
    ring

/-- A positive Bernstein expansion certifies the decay slope on this parameter interval. -/
private lemma slopeCertificate8Degree161Interval18 (a : ℝ)
    (ha : a ∈ Set.Icc ((23 / 27)) ((25 / 27))) :
    0 < decaySlopePolynomial 8 161 ((13 / 12)) a := by
  -- Check positivity and the polynomial identity independently of the range dispatch.
  refine positive_of_bernsteinExpansion 4 (decaySlopePolynomial 8 161 ((13 / 12)))
    ![(335317 / 236196),
      (407291 / 472392),
      (289783 / 629856),
      (100813 / 472392),
      (28517 / 236196)] (23 / 27) (25 / 27) ?_ ?_ ?_ a ha
  · norm_num
  · intro i
    fin_cases i
    all_goals norm_num
  · intro z
    norm_num [decaySlopePolynomial, Fin.sum_univ_succ, Nat.choose]
    ring

/-- A positive Bernstein expansion certifies the decay slope on this parameter interval. -/
private lemma slopeCertificate8Degree161Interval19 (a : ℝ) (ha : a ∈ Set.Icc ((25 / 27)) (1)) :
    0 < decaySlopePolynomial 8 161 ((13 / 12)) a := by
  -- Check positivity and the polynomial identity independently of the range dispatch.
  refine positive_of_bernsteinExpansion 4 (decaySlopePolynomial 8 161 ((13 / 12)))
    ![(28517 / 236196),
      (13255 / 472392),
      (695 / 7776),
      (131 / 432),
      (2 / 3)] (25 / 27) 1 ?_ ?_ ?_ a ha
  · norm_num
  · intro i
    fin_cases i
    all_goals norm_num
  · intro z
    norm_num [decaySlopePolynomial, Fin.sum_univ_succ, Nat.choose]
    ring

/-- A positive Bernstein expansion certifies the decay endpoint on this parameter interval. -/
private lemma endpointCertificate2Degree10Interval20 (a : ℝ) (ha : a ∈ Set.Icc ((1 / 3)) (1)) :
    0 < decayEndpointPolynomial 2 10 ((13 / 10)) a := by
  -- Check positivity and the polynomial identity independently of the range dispatch.
  refine positive_of_bernsteinExpansion 7 (decayEndpointPolynomial 2 10 ((13 / 10)))
    ![(20380608853 / 6561000000),
      (30878739077 / 15309000000),
      (6009520249 / 5103000000),
      (341495069 / 567000000),
      (163420871 / 567000000),
      (42661361 / 189000000),
      (25327997 / 63000000),
      (2452757 / 3000000)] (1 / 3) 1 ?_ ?_ ?_ a ha
  · norm_num
  · intro i
    fin_cases i
    all_goals norm_num
  · intro z
    norm_num [decayEndpointPolynomial, Fin.sum_univ_succ, Nat.choose]
    ring

/-- A positive Bernstein expansion certifies the decay endpoint on this parameter interval. -/
private lemma endpointCertificate2Degree12Interval21 (a : ℝ) (ha : a ∈ Set.Icc ((1 / 3)) (1)) :
    0 < decayEndpointPolynomial 2 12 ((5 / 4)) a := by
  -- Check positivity and the polynomial identity independently of the range dispatch.
  refine positive_of_bernsteinExpansion 7 (decayEndpointPolynomial 2 12 ((5 / 4)))
    ![(15312553 / 4478976),
      (3275377 / 1492992),
      (38986295 / 31352832),
      (2053573 / 3483648),
      (271325 / 1161216),
      (195983 / 1161216),
      (7067 / 18432),
      (5395 / 6144)] (1 / 3) 1 ?_ ?_ ?_ a ha
  · norm_num
  · intro i
    fin_cases i
    all_goals norm_num
  · intro z
    norm_num [decayEndpointPolynomial, Fin.sum_univ_succ, Nat.choose]
    ring

/-- A positive Bernstein expansion certifies the decay endpoint on this parameter interval. -/
private lemma endpointCertificate2Degree24Interval22 (a : ℝ)
    (ha : a ∈ Set.Icc ((1 / 3)) ((2 / 3))) :
    0 < decayEndpointPolynomial 2 24 ((11 / 10)) a := by
  -- Check positivity and the polynomial identity independently of the range dispatch.
  refine positive_of_bernsteinExpansion 7 (decayEndpointPolynomial 2 24 ((11 / 10)))
    ![(11606294881 / 2187000000),
      (32820718663 / 7654500000),
      (51632630429 / 15309000000),
      (702530653 / 273375000),
      (3607149551 / 1913625000),
      (1265019559 / 956812500),
      (211425448 / 239203125),
      (78172499 / 136687500)] (1 / 3) (2 / 3) ?_ ?_ ?_ a ha
  · norm_num
  · intro i
    fin_cases i
    all_goals norm_num
  · intro z
    norm_num [decayEndpointPolynomial, Fin.sum_univ_succ, Nat.choose]
    ring

/-- A positive Bernstein expansion certifies the decay endpoint on this parameter interval. -/
private lemma endpointCertificate2Degree24Interval23 (a : ℝ) (ha : a ∈ Set.Icc ((2 / 3)) (1)) :
    0 < decayEndpointPolynomial 2 24 ((11 / 10)) a := by
  -- Check positivity and the polynomial identity independently of the range dispatch.
  refine positive_of_bernsteinExpansion 7 (decayEndpointPolynomial 2 24 ((11 / 10)))
    ![(78172499 / 136687500),
      (41452199 / 159468750),
      (10148909 / 136687500),
      (3506893 / 212625000),
      (6191929 / 70875000),
      (23246863 / 81000000),
      (19385011 / 31500000),
      (3218999 / 3000000)] (2 / 3) 1 ?_ ?_ ?_ a ha
  · norm_num
  · intro i
    fin_cases i
    all_goals norm_num
  · intro z
    norm_num [decayEndpointPolynomial, Fin.sum_univ_succ, Nat.choose]
    ring

/-- A positive Bernstein expansion certifies the decay endpoint on this parameter interval. -/
private lemma endpointCertificate2Degree29Interval24 (a : ℝ)
    (ha : a ∈ Set.Icc ((1 / 3)) ((2 / 3))) :
    0 < decayEndpointPolynomial 2 29 (1) a := by
  -- Check positivity and the polynomial identity independently of the range dispatch.
  refine positive_of_bernsteinExpansion 7 (decayEndpointPolynomial 2 29 (1))
    ![(864301 / 131220),
      (9973087 / 1837080),
      (16081651 / 3674160),
      (2529361 / 734832),
      (4836107 / 1837080),
      (1795259 / 918540),
      (741499 / 524880),
      (530471 / 524880)] (1 / 3) (2 / 3) ?_ ?_ ?_ a ha
  · norm_num
  · intro i
    fin_cases i
    all_goals norm_num
  · intro z
    norm_num [decayEndpointPolynomial, Fin.sum_univ_succ, Nat.choose]
    ring

/-- A positive Bernstein expansion certifies the decay endpoint on this parameter interval. -/
private lemma endpointCertificate2Degree29Interval25 (a : ℝ) (ha : a ∈ Set.Icc ((2 / 3)) (1)) :
    0 < decayEndpointPolynomial 2 29 (1) a := by
  -- Check positivity and the polynomial identity independently of the range dispatch.
  refine positive_of_bernsteinExpansion 7 (decayEndpointPolynomial 2 29 (1))
    ![(530471 / 524880),
      (106481 / 174960),
      (106021 / 306180),
      (1717 / 7560),
      (1277 / 5040),
      (19343 / 45360),
      (269 / 360),
      (73 / 60)] (2 / 3) 1 ?_ ?_ ?_ a ha
  · norm_num
  · intro i
    fin_cases i
    all_goals norm_num
  · intro z
    norm_num [decayEndpointPolynomial, Fin.sum_univ_succ, Nat.choose]
    ring

/-- A positive Bernstein expansion certifies the decay endpoint on this parameter interval. -/
private lemma endpointCertificate2Degree149Interval26 (a : ℝ)
    (ha : a ∈ Set.Icc ((1 / 3)) ((2 / 3))) :
    0 < decayEndpointPolynomial 2 149 ((7 / 10)) a := by
  -- Check positivity and the polynomial identity independently of the range dispatch.
  refine positive_of_bernsteinExpansion 7 (decayEndpointPolynomial 2 149 ((7 / 10)))
    ![(218474098301 / 6561000000),
      (375449262431 / 13122000000),
      (634475839223 / 26244000000),
      (16444218953 / 820125000),
      (53435819017 / 3280500000),
      (2652146351 / 205031250),
      (1028133794 / 102515625),
      (12472019491 / 1640250000)] (1 / 3) (2 / 3) ?_ ?_ ?_ a ha
  · norm_num
  · intro i
    fin_cases i
    all_goals norm_num
  · intro z
    norm_num [decayEndpointPolynomial, Fin.sum_univ_succ, Nat.choose]
    ring

/-- A positive Bernstein expansion certifies the decay endpoint on this parameter interval. -/
private lemma endpointCertificate2Degree149Interval27 (a : ℝ) (ha : a ∈ Set.Icc ((2 / 3)) (1)) :
    0 < decayEndpointPolynomial 2 149 ((7 / 10)) a := by
  -- Check positivity and the polynomial identity independently of the range dispatch.
  refine positive_of_bernsteinExpansion 7 (decayEndpointPolynomial 2 149 ((7 / 10)))
    ![(12472019491 / 1640250000),
      (1415649713 / 273375000),
      (442057163 / 136687500),
      (73076119 / 40500000),
      (3096853 / 3375000),
      (193637689 / 324000000),
      (15563869 / 18000000),
      (5207243 / 3000000)] (2 / 3) 1 ?_ ?_ ?_ a ha
  · norm_num
  · intro i
    fin_cases i
    all_goals norm_num
  · intro z
    norm_num [decayEndpointPolynomial, Fin.sum_univ_succ, Nat.choose]
    ring

/-- A positive Bernstein expansion certifies the decay endpoint on this parameter interval. -/
private lemma endpointCertificate3Degree119Interval28 (a : ℝ)
    (ha : a ∈ Set.Icc ((1 / 2)) ((3 / 5))) :
    0 < decayEndpointPolynomial 3 119 ((13 / 12)) a := by
  -- Check positivity and the polynomial identity independently of the range dispatch.
  refine positive_of_bernsteinExpansion 7 (decayEndpointPolynomial 3 119 ((13 / 12)))
    ![(19209549029 / 1274019840),
      (935492595347 / 66886041600),
      (3245188834529 / 250822656000),
      (83147654137 / 6967296000),
      (1274362004959 / 116121600000),
      (2920413910633 / 290304000000),
      (61762650673 / 6720000000),
      (120497154367 / 14400000000)] (1 / 2) (3 / 5) ?_ ?_ ?_ a ha
  · norm_num
  · intro i
    fin_cases i
    all_goals norm_num
  · intro z
    norm_num [decayEndpointPolynomial, Fin.sum_univ_succ, Nat.choose]
    ring

/-- A positive Bernstein expansion certifies the decay endpoint on this parameter interval. -/
private lemma endpointCertificate3Degree119Interval29 (a : ℝ)
    (ha : a ∈ Set.Icc ((3 / 5)) ((7 / 10))) :
    0 < decayEndpointPolynomial 3 119 ((13 / 12)) a := by
  -- Check positivity and the polynomial identity independently of the range dispatch.
  refine positive_of_bernsteinExpansion 7 (decayEndpointPolynomial 3 119 ((13 / 12)))
    ![(120497154367 / 14400000000),
      (760520401043 / 100800000000),
      (49117960062337 / 7257600000000),
      (87630069941353 / 14515200000000),
      (116553987548849 / 21772800000000),
      (3696748602267683 / 783820800000000),
      (4312876304847643 / 1045094400000000),
      (39645294525803 / 11059200000000)] (3 / 5) (7 / 10) ?_ ?_ ?_ a ha
  · norm_num
  · intro i
    fin_cases i
    all_goals norm_num
  · intro z
    norm_num [decayEndpointPolynomial, Fin.sum_univ_succ, Nat.choose]
    ring

/-- A positive Bernstein expansion certifies the decay endpoint on this parameter interval. -/
private lemma endpointCertificate3Degree119Interval30 (a : ℝ)
    (ha : a ∈ Set.Icc ((7 / 10)) ((4 / 5))) :
    0 < decayEndpointPolynomial 3 119 ((13 / 12)) a := by
  -- Check positivity and the polynomial identity independently of the range dispatch.
  refine positive_of_bernsteinExpansion 7 (decayEndpointPolynomial 3 119 ((13 / 12)))
    ![(39645294525803 / 11059200000000),
      (795021090132281 / 261273600000000),
      (3995121371579809 / 1567641600000000),
      (68647638097877 / 32659200000000),
      (6954033818261 / 4082400000000),
      (517868108561 / 382725000000),
      (134101780853 / 127575000000),
      (302880137 / 379687500)] (7 / 10) (4 / 5) ?_ ?_ ?_ a ha
  · norm_num
  · intro i
    fin_cases i
    all_goals norm_num
  · intro z
    norm_num [decayEndpointPolynomial, Fin.sum_univ_succ, Nat.choose]
    ring

/-- A positive Bernstein expansion certifies the decay endpoint on this parameter interval. -/
private lemma endpointCertificate3Degree119Interval31 (a : ℝ)
    (ha : a ∈ Set.Icc ((4 / 5)) ((9 / 10))) :
    0 < decayEndpointPolynomial 3 119 ((13 / 12)) a := by
  -- Check positivity and the polynomial identity independently of the range dispatch.
  refine positive_of_bernsteinExpansion 7 (decayEndpointPolynomial 3 119 ((13 / 12)))
    ![(302880137 / 379687500),
      (69433671211 / 127575000000),
      (129859450709 / 382725000000),
      (248993048761 / 1360800000000),
      (273575237933 / 3628800000000),
      (107369505541 / 6451200000000),
      (3144211937 / 460800000000),
      (169625976583 / 3686400000000)] (4 / 5) (9 / 10) ?_ ?_ ?_ a ha
  · norm_num
  · intro i
    fin_cases i
    all_goals norm_num
  · intro z
    norm_num [decayEndpointPolynomial, Fin.sum_univ_succ, Nat.choose]
    ring

/-- A positive Bernstein expansion certifies the decay endpoint on this parameter interval. -/
private lemma endpointCertificate3Degree119Interval32 (a : ℝ) (ha : a ∈ Set.Icc ((9 / 10)) (1)) :
    0 < decayEndpointPolynomial 3 119 ((13 / 12)) a := by
  -- Check positivity and the polynomial identity independently of the range dispatch.
  refine positive_of_bernsteinExpansion 7 (decayEndpointPolynomial 3 119 ((13 / 12)))
    ![(169625976583 / 3686400000000),
      (31409825767 / 368640000000),
      (22373509463 / 129024000000),
      (18039574093 / 58060800000),
      (34639403669 / 69672960000),
      (45956810257 / 62705664000),
      (531936509 / 522547200),
      (6730847 / 4976640)] (9 / 10) 1 ?_ ?_ ?_ a ha
  · norm_num
  · intro i
    fin_cases i
    all_goals norm_num
  · intro z
    norm_num [decayEndpointPolynomial, Fin.sum_univ_succ, Nat.choose]
    ring

/-- A positive Bernstein expansion certifies the decay endpoint on this parameter interval. -/
private lemma endpointCertificate4Degree109Interval33 (a : ℝ) (ha : a ∈ Set.Icc ((3 / 5)) (1)) :
    0 < decayEndpointPolynomial 4 109 ((13 / 12)) a := by
  -- Check positivity and the polynomial identity independently of the range dispatch.
  refine positive_of_bernsteinExpansion 7 (decayEndpointPolynomial 4 109 ((13 / 12)))
    ![(4884733367 / 400000000),
      (9758672031 / 1120000000),
      (11791715899 / 2016000000),
      (17488231 / 4800000),
      (2276753 / 1080000),
      (77652049 / 62208000),
      (30949417 / 29030400),
      (5849567 / 3732480)] (3 / 5) 1 ?_ ?_ ?_ a ha
  · norm_num
  · intro i
    fin_cases i
    all_goals norm_num
  · intro z
    norm_num [decayEndpointPolynomial, Fin.sum_univ_succ, Nat.choose]
    ring

/-- A positive Bernstein expansion certifies the decay endpoint on this parameter interval. -/
private lemma endpointCertificate5Degree71Interval34 (a : ℝ) (ha : a ∈ Set.Icc ((2 / 3)) (1)) :
    0 < decayEndpointPolynomial 5 71 ((13 / 12)) a := by
  -- Check positivity and the polynomial identity independently of the range dispatch.
  refine positive_of_bernsteinExpansion 7 (decayEndpointPolynomial 5 71 ((13 / 12)))
    ![(16744110713 / 2040733440),
      (43513228609 / 6802444800),
      (15487268233 / 3174474240),
      (38692670963 / 10581580800),
      (38563014109 / 14108774400),
      (793754953 / 376233984),
      (2800665673 / 1567641600),
      (26355163 / 14929920)] (2 / 3) 1 ?_ ?_ ?_ a ha
  · norm_num
  · intro i
    fin_cases i
    all_goals norm_num
  · intro z
    norm_num [decayEndpointPolynomial, Fin.sum_univ_succ, Nat.choose]
    ring

/-- A positive Bernstein expansion certifies the decay endpoint on this parameter interval. -/
private lemma endpointCertificate6Degree97Interval35 (a : ℝ) (ha : a ∈ Set.Icc ((5 / 7)) (1)) :
    0 < decayEndpointPolynomial 6 97 ((13 / 12)) a := by
  -- Check positivity and the polynomial identity independently of the range dispatch.
  refine positive_of_bernsteinExpansion 7 (decayEndpointPolynomial 6 97 ((13 / 12)))
    ![(15488662023 / 1686616064),
      (2238211991441 / 307385777664),
      (93291299671 / 16467095232),
      (544339738589 / 125463582720),
      (59206881463 / 17923368960),
      (1404810097 / 548674560),
      (385979689 / 182891520),
      (4864607 / 2488320)] (5 / 7) 1 ?_ ?_ ?_ a ha
  · norm_num
  · intro i
    fin_cases i
    all_goals norm_num
  · intro z
    norm_num [decayEndpointPolynomial, Fin.sum_univ_succ, Nat.choose]
    ring

/-- A positive Bernstein expansion certifies the decay endpoint on this parameter interval. -/
private lemma endpointCertificate7Degree127Interval36 (a : ℝ) (ha : a ∈ Set.Icc ((3 / 4)) (1)) :
    0 < decayEndpointPolynomial 7 127 ((13 / 12)) a := by
  -- Check positivity and the polynomial identity independently of the range dispatch.
  refine positive_of_bernsteinExpansion 7 (decayEndpointPolynomial 7 127 ((13 / 12)))
    ![(47582275359 / 4697620480),
      (468001585881 / 57545850880),
      (1246549497233 / 194217246720),
      (24221874121 / 4855431168),
      (93346501891 / 24277155840),
      (489719089003 / 163870801920),
      (4130267627 / 1706987520),
      (223643183 / 104509440)] (3 / 4) 1 ?_ ?_ ?_ a ha
  · norm_num
  · intro i
    fin_cases i
    all_goals norm_num
  · intro z
    norm_num [decayEndpointPolynomial, Fin.sum_univ_succ, Nat.choose]
    ring

/-- A positive Bernstein expansion certifies the decay endpoint on this parameter interval. -/
private lemma endpointCertificate8Degree161Interval37 (a : ℝ) (ha : a ∈ Set.Icc ((7 / 9)) (1)) :
    0 < decayEndpointPolynomial 8 161 ((13 / 12)) a := by
  -- Check positivity and the polynomial identity independently of the range dispatch.
  refine positive_of_bernsteinExpansion 7 (decayEndpointPolynomial 8 161 ((13 / 12)))
    ![(98674736764547 / 8926168066560),
      (248902121602877 / 27770300651520),
      (7354192759159 / 1028529653760),
      (192625443023 / 34284321792),
      (83214122689 / 19046845440),
      (685759063 / 201553920),
      (1279007531 / 470292480),
      (4333247 / 1866240)] (7 / 9) 1 ?_ ?_ ?_ a ha
  · norm_num
  · intro i
    fin_cases i
    all_goals norm_num
  · intro z
    norm_num [decayEndpointPolynomial, Fin.sum_univ_succ, Nat.choose]
    ring

/-- The slope certificates are positive on each prescribed finite decay range. -/
private lemma decaySlopePolynomial_positive (s hi : ℕ) (rate a : ℝ)
    (hrow : (s = 2 ∧ hi = 10 ∧ rate = (13 / 10)) ∨
      (s = 2 ∧ hi = 12 ∧ rate = (5 / 4)) ∨
      (s = 2 ∧ hi = 24 ∧ rate = (11 / 10)) ∨
      (s = 2 ∧ hi = 29 ∧ rate = 1) ∨
      (s = 2 ∧ hi = 149 ∧ rate = (7 / 10)) ∨
      (s = 3 ∧ hi = 119 ∧ rate = (13 / 12)) ∨
      (s = 4 ∧ hi = 109 ∧ rate = (13 / 12)) ∨
      (s = 5 ∧ hi = 71 ∧ rate = (13 / 12)) ∨
      (s = 6 ∧ hi = 97 ∧ rate = (13 / 12)) ∨
      (s = 7 ∧ hi = 127 ∧ rate = (13 / 12)) ∨
      (s = 8 ∧ hi = 161 ∧ rate = (13 / 12)))
    (ha : ((s : ℝ) - 1) / ((s : ℝ) + 1) ≤ a) (ha1 : a ≤ 1) :
    0 < decaySlopePolynomial s hi rate a := by
  -- Each subinterval is certified by an exact Bernstein expansion with positive coefficients.
  rcases hrow with ⟨rfl, rfl, rfl⟩ |
    ⟨rfl, rfl, rfl⟩ |
    ⟨rfl, rfl, rfl⟩ |
    ⟨rfl, rfl, rfl⟩ |
    ⟨rfl, rfl, rfl⟩ |
    ⟨rfl, rfl, rfl⟩ |
    ⟨rfl, rfl, rfl⟩ |
    ⟨rfl, rfl, rfl⟩ |
    ⟨rfl, rfl, rfl⟩ |
    ⟨rfl, rfl, rfl⟩ |
    ⟨rfl, rfl, rfl⟩
  all_goals norm_num at ha
  · by_cases hcut0 : a ≤ (2 / 3)
    · apply slopeCertificate2Degree10Interval1 a
      constructor
      all_goals linarith
    · apply slopeCertificate2Degree10Interval2 a
      constructor
      all_goals linarith
  · by_cases hcut0 : a ≤ (2 / 3)
    · apply slopeCertificate2Degree12Interval3 a
      constructor
      all_goals linarith
    · apply slopeCertificate2Degree12Interval4 a
      constructor
      all_goals linarith
  · apply slopeCertificate2Degree24Interval5 a
    constructor
    all_goals linarith
  · apply slopeCertificate2Degree29Interval6 a
    constructor
    all_goals linarith
  · apply slopeCertificate2Degree149Interval7 a
    constructor
    all_goals linarith
  · by_cases hcut0 : a ≤ (2 / 3)
    · apply slopeCertificate3Degree119Interval8 a
      constructor
      all_goals linarith
    · by_cases hcut1 : a ≤ (5 / 6)
      · apply slopeCertificate3Degree119Interval9 a
        constructor
        all_goals linarith
      · apply slopeCertificate3Degree119Interval10 a
        constructor
        all_goals linarith
  · by_cases hcut0 : a ≤ (4 / 5)
    · apply slopeCertificate4Degree109Interval11 a
      constructor
      all_goals linarith
    · apply slopeCertificate4Degree109Interval12 a
      constructor
      all_goals linarith
  · apply slopeCertificate5Degree71Interval13 a
    constructor
    all_goals linarith
  · apply slopeCertificate6Degree97Interval14 a
    constructor
    all_goals linarith
  · by_cases hcut0 : a ≤ (7 / 8)
    · apply slopeCertificate7Degree127Interval15 a
      constructor
      all_goals linarith
    · apply slopeCertificate7Degree127Interval16 a
      constructor
      all_goals linarith
  · by_cases hcut0 : a ≤ (23 / 27)
    · apply slopeCertificate8Degree161Interval17 a
      constructor
      all_goals linarith
    · by_cases hcut1 : a ≤ (25 / 27)
      · apply slopeCertificate8Degree161Interval18 a
        constructor
        all_goals linarith
      · apply slopeCertificate8Degree161Interval19 a
        constructor
        all_goals linarith

/-- The endpoint certificates are positive on each prescribed finite decay range. -/
private lemma decayEndpointPolynomial_positive (s hi : ℕ) (rate a : ℝ)
    (hrow : (s = 2 ∧ hi = 10 ∧ rate = (13 / 10)) ∨
      (s = 2 ∧ hi = 12 ∧ rate = (5 / 4)) ∨
      (s = 2 ∧ hi = 24 ∧ rate = (11 / 10)) ∨
      (s = 2 ∧ hi = 29 ∧ rate = 1) ∨
      (s = 2 ∧ hi = 149 ∧ rate = (7 / 10)) ∨
      (s = 3 ∧ hi = 119 ∧ rate = (13 / 12)) ∨
      (s = 4 ∧ hi = 109 ∧ rate = (13 / 12)) ∨
      (s = 5 ∧ hi = 71 ∧ rate = (13 / 12)) ∨
      (s = 6 ∧ hi = 97 ∧ rate = (13 / 12)) ∨
      (s = 7 ∧ hi = 127 ∧ rate = (13 / 12)) ∨
      (s = 8 ∧ hi = 161 ∧ rate = (13 / 12)))
    (ha : ((s : ℝ) - 1) / ((s : ℝ) + 1) ≤ a) (ha1 : a ≤ 1) :
    0 < decayEndpointPolynomial s hi rate a := by
  -- Each subinterval is certified by an exact Bernstein expansion with positive coefficients.
  rcases hrow with ⟨rfl, rfl, rfl⟩ |
    ⟨rfl, rfl, rfl⟩ |
    ⟨rfl, rfl, rfl⟩ |
    ⟨rfl, rfl, rfl⟩ |
    ⟨rfl, rfl, rfl⟩ |
    ⟨rfl, rfl, rfl⟩ |
    ⟨rfl, rfl, rfl⟩ |
    ⟨rfl, rfl, rfl⟩ |
    ⟨rfl, rfl, rfl⟩ |
    ⟨rfl, rfl, rfl⟩ |
    ⟨rfl, rfl, rfl⟩
  all_goals norm_num at ha
  · apply endpointCertificate2Degree10Interval20 a
    constructor
    all_goals linarith
  · apply endpointCertificate2Degree12Interval21 a
    constructor
    all_goals linarith
  · by_cases hcut0 : a ≤ (2 / 3)
    · apply endpointCertificate2Degree24Interval22 a
      constructor
      all_goals linarith
    · apply endpointCertificate2Degree24Interval23 a
      constructor
      all_goals linarith
  · by_cases hcut0 : a ≤ (2 / 3)
    · apply endpointCertificate2Degree29Interval24 a
      constructor
      all_goals linarith
    · apply endpointCertificate2Degree29Interval25 a
      constructor
      all_goals linarith
  · by_cases hcut0 : a ≤ (2 / 3)
    · apply endpointCertificate2Degree149Interval26 a
      constructor
      all_goals linarith
    · apply endpointCertificate2Degree149Interval27 a
      constructor
      all_goals linarith
  · by_cases hcut0 : a ≤ (3 / 5)
    · apply endpointCertificate3Degree119Interval28 a
      constructor
      all_goals linarith
    · by_cases hcut1 : a ≤ (7 / 10)
      · apply endpointCertificate3Degree119Interval29 a
        constructor
        all_goals linarith
      · by_cases hcut2 : a ≤ (4 / 5)
        · apply endpointCertificate3Degree119Interval30 a
          constructor
          all_goals linarith
        · by_cases hcut3 : a ≤ (9 / 10)
          · apply endpointCertificate3Degree119Interval31 a
            constructor
            all_goals linarith
          · apply endpointCertificate3Degree119Interval32 a
            constructor
            all_goals linarith
  · apply endpointCertificate4Degree109Interval33 a
    constructor
    all_goals linarith
  · apply endpointCertificate5Degree71Interval34 a
    constructor
    all_goals linarith
  · apply endpointCertificate6Degree97Interval35 a
    constructor
    all_goals linarith
  · apply endpointCertificate7Degree127Interval36 a
    constructor
    all_goals linarith
  · apply endpointCertificate8Degree161Interval37 a
    constructor
    all_goals linarith

/-- Positive slope and endpoint certificates imply the corresponding exponential decay. -/
private lemma quadraticDecay_of_polynomialCertificates (s n hi : ℕ) (a k x rate : ℝ)
    (hs : 0 < s) (hn : n ≤ hi) (ha0 : 0 < a) (ha1 : a < 1) (hrate : 0 ≤ rate)
    (hk : k = ((s : ℝ) + 1) / (2 * (s : ℝ)))
    (hmean : 1 + 1 / ((s : ℝ) + n * (1 - a ^ 2) / 2) <
      2 * a * x + (1 - a ^ 2) * k ^ 2)
    (hP : 0 < decaySlopePolynomial s hi rate a)
    (hQ : 0 < decayEndpointPolynomial s hi rate a)
    (t : ℝ) (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    productQuadraticMajorant a k x t ≤ Real.exp (-(rate * a) * t) := by
  -- The maximum degree bounds the denominator in both polynomial certificates.
  let δ := 1 - a ^ 2
  let H := 2 * (s : ℝ) + hi * δ
  let D := 2 * (s : ℝ) + n * δ
  let c := rate * a
  let d := 1 + 2 / D - δ * k ^ 2
  have hsR : (0 : ℝ) < s := Nat.cast_pos.mpr hs
  have hδ : 0 < δ := by
    dsimp only [δ]
    nlinarith only [ha0, ha1]
  have hD : 0 < D := by
    dsimp only [D]
    positivity
  have hH : 0 < H := by
    dsimp only [H]
    positivity
  have hDH : D ≤ H := by
    have hbound := mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hn) hδ.le
    dsimp only [D, H]
    linarith only [hbound]
  have hdiv : 2 / H ≤ 2 / D := div_le_div_of_nonneg_left zero_le_two hD hDH
  have hHcancel : (2 / H) * H = 2 := div_mul_cancel₀ _ hH.ne'
  have hinv : 1 / ((s : ℝ) + n * (1 - a ^ 2) / 2) = 2 / D := by
    dsimp only [D, δ]
    field_simp
  have hlinear : d ≤ 2 * a * x := by
    rw [hinv] at hmean
    dsimp only [d, δ]
    linarith only [hmean]
  have hPraw : 0 < (1 - δ * k ^ 2 - c) * H + 2 := by
    simpa only [decaySlopePolynomial, H, δ, c, hk] using hP
  have hslopeH : c < 1 + 2 / H - δ * k ^ 2 := by
    apply (mul_lt_mul_iff_left₀ hH).mp
    nlinarith only [hPraw, hHcancel]
  have hslope : c ≤ d := by
    dsimp only [d]
    linarith only [hslopeH, hdiv]
  have hQraw : 0 <
      (1 - c + c ^ 2 / 2 - c ^ 3 / 6 + c ^ 4 / 24 - c ^ 5 / 120 - k ^ 2) * H + 2 := by
    simpa only [decayEndpointPolynomial, H, δ, c, hk] using hQ
  have hEndpointH : k ^ 2 - 2 / H <
      1 - c + c ^ 2 / 2 - c ^ 3 / 6 + c ^ 4 / 24 - c ^ 5 / 120 := by
    apply (mul_lt_mul_iff_left₀ hH).mp
    nlinarith only [hQraw, hHcancel]
  have hc : 0 ≤ c := mul_nonneg hrate ha0.le
  have hendpoint : 1 - d + a ^ 2 * k ^ 2 ≤ Real.exp (-c) := by
    have hTaylor := quintic_le_exp_neg c hc
    dsimp only [d, δ]
    nlinarith only [hEndpointH, hTaylor, hdiv]
  -- The endpoint comparison controls the entire quadratic, including possible negative values.
  have hquad := quadratic_le_exp_of_endpoint c d (a ^ 2 * k ^ 2) hc
    (mul_nonneg (sq_nonneg a) (sq_nonneg k)) hslope hendpoint t ht
  have hpoly : productQuadraticMajorant a k x t ≤ 1 - d * t + a ^ 2 * k ^ 2 * t ^ 2 := by
    dsimp only [productQuadraticMajorant]
    nlinarith only [mul_le_mul_of_nonneg_right hlinear ht.1]
  exact hpoly.trans hquad

/-- At weight two the improved reciprocal mean gives a sharper rational endpoint bound. -/
private lemma weightedEndpointMajorant_two_le (n hi : ℕ) (a x : ℝ)
    (hn : 10 ≤ n) (hnhi : n ≤ hi) (ha0 : 0 < a) (ha1 : a < 1) (haThird : 1 / 3 ≤ a)
    (hβ0 : 0 ≤ productQuadraticMajorant a (3 / 4) x 1)
    (hmean : 1 + 1 / (2 + n * (1 - a ^ 2) / 2) <
      2 * a * x + (1 - a ^ 2) * (3 / 4) ^ 2) :
    let B := (9 / 16 : ℝ) - 2 / (4 + 8 * hi / 9)
    weightedEndpointMajorant 2 n a (3 / 4) x ≤
      (1 + 3 * n / 4) * B ^ (n / 2) +
        (3 * n / 4) ^ 2 * (3 / 4 : ℝ) ^ n / (n + 2) := by
  -- The degree cap and a≥1/3 strengthen the endpoint base before rounding its exponent down.
  let B := (9 / 16 : ℝ) - 2 / (4 + 8 * hi / 9)
  have hnR : (10 : ℝ) ≤ n := Nat.cast_le.mpr hn
  have hhiR : (n : ℝ) ≤ hi := Nat.cast_le.mpr hnhi
  have hδ : 0 < 1 - a ^ 2 := by nlinarith only [ha0, ha1]
  have hδupper : 1 - a ^ 2 ≤ 8 / 9 := by nlinarith only [haThird, ha0]
  have hD : 0 < 4 + (n : ℝ) * (1 - a ^ 2) := by positivity
  have hH : 0 < 4 + 8 * (hi : ℝ) / 9 := by positivity
  have hDH : 4 + (n : ℝ) * (1 - a ^ 2) ≤ 4 + 8 * (hi : ℝ) / 9 := by
    nlinarith only [mul_le_mul_of_nonneg_left hδupper (Nat.cast_nonneg n), hhiR]
  have hdiv := div_le_div_of_nonneg_left zero_le_two hD hDH
  have hinv : 1 / (2 + (n : ℝ) * (1 - a ^ 2) / 2) =
      2 / (4 + (n : ℝ) * (1 - a ^ 2)) := by
    field_simp
    ring
  have hβle : productQuadraticMajorant a (3 / 4) x 1 ≤ B := by
    rw [hinv] at hmean
    dsimp only [productQuadraticMajorant, B]
    nlinarith only [hmean, hdiv]
  have hBpos : 0 < B := by
    apply (sub_pos.mpr ?_)
    apply (div_lt_iff₀ hH).mpr
    nlinarith only [hnR, hhiR]
  have hBone : B ≤ 1 := by
    have hnonneg : 0 ≤ 2 / (4 + 8 * (hi : ℝ) / 9) := by positivity
    dsimp only [B]
    linarith only [hnonneg]
  have hhalf : ((n / 2 : ℕ) : ℝ) ≤ (n : ℝ) / 2 := by
    have hnat := Nat.div_mul_le_self n 2
    have hcast : ((n / 2 : ℕ) : ℝ) * 2 ≤ n := by exact_mod_cast hnat
    linarith only [hcast]
  have hexpnonneg : (0 : ℝ) ≤ n / 2 := by positivity
  have hpow := (Real.rpow_le_rpow hβ0 hβle hexpnonneg).trans
    (Real.rpow_le_rpow_of_exponent_ge hBpos hBone hhalf)
  rw [Real.rpow_natCast] at hpow
  have hS : truncatedExponentialSum 2 (a * n * (3 / 4)) ≤ 1 + 3 * n / 4 := by
    norm_num [truncatedExponentialSum, Finset.sum_range_succ]
    nlinarith only [mul_le_mul_of_nonneg_right ha1.le (Nat.cast_nonneg n)]
  have hSupper : (0 : ℝ) ≤ 1 + 3 * n / 4 := by positivity
  have hfirst := mul_le_mul hS hpow (Real.rpow_nonneg hβ0 _) hSupper
  have hA0 : 0 ≤ a * (n : ℝ) * (3 / 4) := by positivity
  have hA : a * (n : ℝ) * (3 / 4) ≤ 3 * n / 4 := by
    nlinarith only [mul_le_mul_of_nonneg_right ha1.le (Nat.cast_nonneg n)]
  have hkpnonneg : (0 : ℝ) ≤ (3 / 4) ^ n := by positivity
  have hdennonneg : (0 : ℝ) ≤ n + 2 := by positivity
  have hsecond := div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hA0 hA 2) hkpnonneg) hdennonneg
  have htotal := add_le_add hfirst hsecond
  simpa only [weightedEndpointMajorant, Nat.reduceSub, Nat.factorial_one, Nat.cast_one,
    Nat.cast_ofNat, one_mul, B] using htotal

/-- Slope and endpoint certificates reduce the majorant sum to a single rational threshold check. -/
private lemma weightedMajorants_lt_of_decayCertificates (s lo n hi : ℕ) (a k x rate : ℝ)
    (hs : 2 ≤ s) (hlo : 5 * s ≤ lo) (hlo1 : 1 < lo) (hln : lo ≤ n) (hnhi : n ≤ hi)
    (ha0 : 0 < a) (ha1 : a < 1) (hrate : 0 < rate)
    (hk : k = ((s : ℝ) + 1) / (2 * (s : ℝ))) (hx : x ≤ k)
    (hlower : 1 - (1 - a ^ 2) * k ^ 2 ≤ 2 * a * x)
    (hmean : 1 + 1 / ((s : ℝ) + n * (1 - a ^ 2) / 2) <
      2 * a * x + (1 - a ^ 2) * k ^ 2)
    (hP : 0 < decaySlopePolynomial s hi rate a) (hQ : 0 < decayEndpointPolynomial s hi rate a)
    (hnum : (truncatedExponentialSum s (lo * k) +
      (lo * k) ^ s / (((s - 1).factorial : ℝ) * (lo + s : ℝ))) * k ^ lo +
        exponentialRemainderMajorant s lo k rate < 1) :
    weightedEndpointMajorant s n a k x + weightedIntegralMajorant s n a k x < 1 := by
  -- The certificates give pointwise decay; both scalar degree sequences then decrease to lo.
  have hspos : 0 < s := by omega
  have hsR : (2 : ℝ) ≤ s := Nat.cast_le.mpr hs
  have hsden : 0 < 2 * (s : ℝ) := by positivity
  have hk0 : 0 ≤ k := by
    rw [hk]
    positivity
  have hkbound : k ≤ 3 / 4 := by
    rw [hk]
    apply (div_le_iff₀ hsden).mpr
    linarith only [hsR]
  have hk1 : k ≤ 1 := by linarith only [hkbound]
  have hβ0 (t : ℝ) (ht : t ∈ Set.Icc (0 : ℝ) 1) :=
    (quadraticMajorant_bounds a k x t ha0.le hk0 hk1 hx hlower ht.1 ht.2).1
  have hβ1 : productQuadraticMajorant a k x 1 ≤ k ^ 2 := by
    dsimp only [productQuadraticMajorant]
    nlinarith only [hlower]
  have hlopos : 0 < lo := by omega
  have hn1 : 1 < n := hlo1.trans_le hln
  have hM := (weightedEndpointMajorant_le s n a k x ha0.le ha1.le hk0
    (hβ0 1 ⟨zero_le_one, le_rfl⟩) hβ1).trans
      (endpointMajorantSequence_antitone s lo n k hlo hlopos hln hk0 hkbound)
  have hdecay := quadraticDecay_of_polynomialCertificates s n hi a k x rate hspos hnhi
    ha0 ha1 hrate.le hk hmean hP hQ
  have hE := weightedRemainder_le_exponentialMajorant s n a k x rate hn1 ha0 hk0 hrate hβ0 hdecay
  have hloR : (1 : ℝ) < lo := Nat.one_lt_cast.mpr hlo1
  have hlnR : (lo : ℝ) ≤ n := Nat.cast_le.mpr hln
  have hElo := hE.trans (exponentialRemainderMajorant_antitone s lo n k rate hloR hlnR hk0 hrate.le)
  exact (add_le_add hM hElo).trans_lt hnum

/-- At weight two the sharper endpoint certificate and an exponential certificate exclude
any degree for which their rational bounds sum to less than one. -/
private lemma weightedMajorants_two_lt_of_decayCertificates (n hi : ℕ) (a x rate : ℝ)
    (hn : 10 ≤ n) (hnhi : n ≤ hi) (ha0 : 0 < a) (ha1 : a < 1) (haThird : 1 / 3 ≤ a)
    (hrate : 0 < rate)
    (hβ0 : ∀ t ∈ Set.Icc (0 : ℝ) 1, 0 ≤ productQuadraticMajorant a (3 / 4) x t)
    (hmean : 1 + 1 / (2 + n * (1 - a ^ 2) / 2) <
      2 * a * x + (1 - a ^ 2) * (3 / 4) ^ 2)
    (hP : 0 < decaySlopePolynomial 2 hi rate a) (hQ : 0 < decayEndpointPolynomial 2 hi rate a)
    (hnum : (1 + 3 * n / 4) * ((9 / 16 : ℝ) - 2 / (4 + 8 * hi / 9)) ^ (n / 2) +
      (3 * n / 4) ^ 2 * (3 / 4 : ℝ) ^ n / (n + 2) +
        exponentialRemainderMajorant 2 n (3 / 4) rate < 1) :
    weightedEndpointMajorant 2 n a (3 / 4) x + weightedIntegralMajorant 2 n a (3 / 4) x < 1 := by
  -- Use the same decay certificate for E and the degree-sensitive sharper bound for M.
  have hn1 : 1 < n := by omega
  have hs : 0 < (2 : ℕ) := by norm_num
  have hk : (3 / 4 : ℝ) = ((2 : ℝ) + 1) / (2 * 2) := by norm_num
  have hk0 : (0 : ℝ) ≤ 3 / 4 := by norm_num
  have hdecay := quadraticDecay_of_polynomialCertificates 2 n hi a (3 / 4) x rate hs hnhi
    ha0 ha1 hrate.le hk hmean hP hQ
  have hE := weightedRemainder_le_exponentialMajorant 2 n a (3 / 4) x rate hn1 ha0 hk0
    hrate hβ0 hdecay
  have hM := weightedEndpointMajorant_two_le n hi a x hn hnhi ha0 ha1 haThird
    (hβ0 1 ⟨zero_le_one, le_rfl⟩) hmean
  exact (add_le_add hM hE).trans_lt hnum

/-- The certified decay and rational bounds exclude the prescribed finite degree range. -/
private lemma weightedMajorants_twoMiddle_lt (n : ℕ) (a k x : ℝ)
    (hlo : 25 ≤ n) (hhi : n ≤ 29) (ha0 : 0 < a) (ha1 : a < 1)
    (haLower : ((2 : ℝ) - 1) / (2 + 1) ≤ a)
    (hk : k = ((2 : ℝ) + 1) / (2 * 2)) (hx : x ≤ k)
    (hlower : 1 - (1 - a ^ 2) * k ^ 2 ≤ 2 * a * x)
    (hmean : 1 + 1 / ((2 : ℝ) + n * (1 - a ^ 2) / 2) <
      2 * a * x + (1 - a ^ 2) * k ^ 2) :
    weightedEndpointMajorant 2 n a k x + weightedIntegralMajorant 2 n a k x < 1 := by
  -- Positive polynomial certificates supply the decay rate on the entire a interval.
  have hP : 0 < decaySlopePolynomial 2 29 1 a := by
    apply decaySlopePolynomial_positive 2 29 1 a
    · norm_num
    · exact haLower
    · exact ha1.le
  have hQ : 0 < decayEndpointPolynomial 2 29 1 a := by
    apply decayEndpointPolynomial_positive 2 29 1 a
    · norm_num
    · exact haLower
    · exact ha1.le
  refine weightedMajorants_lt_of_decayCertificates 2 25 n 29 a k x 1
    ?_ ?_ ?_ hlo hhi ha0 ha1 ?_ hk hx hlower hmean hP hQ ?_
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · -- Both majorants decrease in the degree, so only the lower threshold is checked.
    rw [hk]
    norm_num [truncatedExponentialSum, exponentialRemainderMajorant, Finset.sum_range_succ]

/-- The certified decay and rational bounds exclude the prescribed finite degree range. -/
private lemma weightedMajorants_twoUpper_lt (n : ℕ) (a k x : ℝ)
    (hlo : 30 ≤ n) (hhi : n ≤ 149) (ha0 : 0 < a) (ha1 : a < 1)
    (haLower : ((2 : ℝ) - 1) / (2 + 1) ≤ a)
    (hk : k = ((2 : ℝ) + 1) / (2 * 2)) (hx : x ≤ k)
    (hlower : 1 - (1 - a ^ 2) * k ^ 2 ≤ 2 * a * x)
    (hmean : 1 + 1 / ((2 : ℝ) + n * (1 - a ^ 2) / 2) <
      2 * a * x + (1 - a ^ 2) * k ^ 2) :
    weightedEndpointMajorant 2 n a k x + weightedIntegralMajorant 2 n a k x < 1 := by
  -- Positive polynomial certificates supply the decay rate on the entire a interval.
  have hP : 0 < decaySlopePolynomial 2 149 (7 / 10) a := by
    apply decaySlopePolynomial_positive 2 149 (7 / 10) a
    · norm_num
    · exact haLower
    · exact ha1.le
  have hQ : 0 < decayEndpointPolynomial 2 149 (7 / 10) a := by
    apply decayEndpointPolynomial_positive 2 149 (7 / 10) a
    · norm_num
    · exact haLower
    · exact ha1.le
  refine weightedMajorants_lt_of_decayCertificates 2 30 n 149 a k x (7 / 10)
    ?_ ?_ ?_ hlo hhi ha0 ha1 ?_ hk hx hlower hmean hP hQ ?_
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · -- Both majorants decrease in the degree, so only the lower threshold is checked.
    rw [hk]
    norm_num [truncatedExponentialSum, exponentialRemainderMajorant, Finset.sum_range_succ]

/-- The certified decay and rational bounds exclude the prescribed finite degree range. -/
private lemma weightedMajorants_three_lt (n : ℕ) (a k x : ℝ)
    (hlo : 17 ≤ n) (hhi : n ≤ 119) (ha0 : 0 < a) (ha1 : a < 1)
    (haLower : ((3 : ℝ) - 1) / (3 + 1) ≤ a)
    (hk : k = ((3 : ℝ) + 1) / (2 * 3)) (hx : x ≤ k)
    (hlower : 1 - (1 - a ^ 2) * k ^ 2 ≤ 2 * a * x)
    (hmean : 1 + 1 / ((3 : ℝ) + n * (1 - a ^ 2) / 2) <
      2 * a * x + (1 - a ^ 2) * k ^ 2) :
    weightedEndpointMajorant 3 n a k x + weightedIntegralMajorant 3 n a k x < 1 := by
  -- Positive polynomial certificates supply the decay rate on the entire a interval.
  have hP : 0 < decaySlopePolynomial 3 119 (13 / 12) a := by
    apply decaySlopePolynomial_positive 3 119 (13 / 12) a
    · norm_num
    · exact haLower
    · exact ha1.le
  have hQ : 0 < decayEndpointPolynomial 3 119 (13 / 12) a := by
    apply decayEndpointPolynomial_positive 3 119 (13 / 12) a
    · norm_num
    · exact haLower
    · exact ha1.le
  refine weightedMajorants_lt_of_decayCertificates 3 17 n 119 a k x (13 / 12)
    ?_ ?_ ?_ hlo hhi ha0 ha1 ?_ hk hx hlower hmean hP hQ ?_
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · -- Both majorants decrease in the degree, so only the lower threshold is checked.
    rw [hk]
    norm_num [truncatedExponentialSum, exponentialRemainderMajorant, Finset.sum_range_succ]

/-- The certified decay and rational bounds exclude the prescribed finite degree range. -/
private lemma weightedMajorants_four_lt (n : ℕ) (a k x : ℝ)
    (hlo : 26 ≤ n) (hhi : n ≤ 109) (ha0 : 0 < a) (ha1 : a < 1)
    (haLower : ((4 : ℝ) - 1) / (4 + 1) ≤ a)
    (hk : k = ((4 : ℝ) + 1) / (2 * 4)) (hx : x ≤ k)
    (hlower : 1 - (1 - a ^ 2) * k ^ 2 ≤ 2 * a * x)
    (hmean : 1 + 1 / ((4 : ℝ) + n * (1 - a ^ 2) / 2) <
      2 * a * x + (1 - a ^ 2) * k ^ 2) :
    weightedEndpointMajorant 4 n a k x + weightedIntegralMajorant 4 n a k x < 1 := by
  -- Positive polynomial certificates supply the decay rate on the entire a interval.
  have hP : 0 < decaySlopePolynomial 4 109 (13 / 12) a := by
    apply decaySlopePolynomial_positive 4 109 (13 / 12) a
    · norm_num
    · exact haLower
    · exact ha1.le
  have hQ : 0 < decayEndpointPolynomial 4 109 (13 / 12) a := by
    apply decayEndpointPolynomial_positive 4 109 (13 / 12) a
    · norm_num
    · exact haLower
    · exact ha1.le
  refine weightedMajorants_lt_of_decayCertificates 4 26 n 109 a k x (13 / 12)
    ?_ ?_ ?_ hlo hhi ha0 ha1 ?_ hk hx hlower hmean hP hQ ?_
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · -- Both majorants decrease in the degree, so only the lower threshold is checked.
    rw [hk]
    norm_num [truncatedExponentialSum, exponentialRemainderMajorant, Finset.sum_range_succ]

/-- The certified decay and rational bounds exclude the prescribed finite degree range. -/
private lemma weightedMajorants_five_lt (n : ℕ) (a k x : ℝ)
    (hlo : 37 ≤ n) (hhi : n ≤ 71) (ha0 : 0 < a) (ha1 : a < 1)
    (haLower : ((5 : ℝ) - 1) / (5 + 1) ≤ a)
    (hk : k = ((5 : ℝ) + 1) / (2 * 5)) (hx : x ≤ k)
    (hlower : 1 - (1 - a ^ 2) * k ^ 2 ≤ 2 * a * x)
    (hmean : 1 + 1 / ((5 : ℝ) + n * (1 - a ^ 2) / 2) <
      2 * a * x + (1 - a ^ 2) * k ^ 2) :
    weightedEndpointMajorant 5 n a k x + weightedIntegralMajorant 5 n a k x < 1 := by
  -- Positive polynomial certificates supply the decay rate on the entire a interval.
  have hP : 0 < decaySlopePolynomial 5 71 (13 / 12) a := by
    apply decaySlopePolynomial_positive 5 71 (13 / 12) a
    · norm_num
    · exact haLower
    · exact ha1.le
  have hQ : 0 < decayEndpointPolynomial 5 71 (13 / 12) a := by
    apply decayEndpointPolynomial_positive 5 71 (13 / 12) a
    · norm_num
    · exact haLower
    · exact ha1.le
  refine weightedMajorants_lt_of_decayCertificates 5 37 n 71 a k x (13 / 12)
    ?_ ?_ ?_ hlo hhi ha0 ha1 ?_ hk hx hlower hmean hP hQ ?_
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · -- Both majorants decrease in the degree, so only the lower threshold is checked.
    rw [hk]
    norm_num [truncatedExponentialSum, exponentialRemainderMajorant, Finset.sum_range_succ]

/-- The certified decay and rational bounds exclude the prescribed finite degree range. -/
private lemma weightedMajorants_six_lt (n : ℕ) (a k x : ℝ)
    (hlo : 50 ≤ n) (hhi : n ≤ 97) (ha0 : 0 < a) (ha1 : a < 1)
    (haLower : ((6 : ℝ) - 1) / (6 + 1) ≤ a)
    (hk : k = ((6 : ℝ) + 1) / (2 * 6)) (hx : x ≤ k)
    (hlower : 1 - (1 - a ^ 2) * k ^ 2 ≤ 2 * a * x)
    (hmean : 1 + 1 / ((6 : ℝ) + n * (1 - a ^ 2) / 2) <
      2 * a * x + (1 - a ^ 2) * k ^ 2) :
    weightedEndpointMajorant 6 n a k x + weightedIntegralMajorant 6 n a k x < 1 := by
  -- Positive polynomial certificates supply the decay rate on the entire a interval.
  have hP : 0 < decaySlopePolynomial 6 97 (13 / 12) a := by
    apply decaySlopePolynomial_positive 6 97 (13 / 12) a
    · norm_num
    · exact haLower
    · exact ha1.le
  have hQ : 0 < decayEndpointPolynomial 6 97 (13 / 12) a := by
    apply decayEndpointPolynomial_positive 6 97 (13 / 12) a
    · norm_num
    · exact haLower
    · exact ha1.le
  refine weightedMajorants_lt_of_decayCertificates 6 50 n 97 a k x (13 / 12)
    ?_ ?_ ?_ hlo hhi ha0 ha1 ?_ hk hx hlower hmean hP hQ ?_
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · -- Both majorants decrease in the degree, so only the lower threshold is checked.
    rw [hk]
    norm_num [truncatedExponentialSum, exponentialRemainderMajorant, Finset.sum_range_succ]

/-- The certified decay and rational bounds exclude the prescribed finite degree range. -/
private lemma weightedMajorants_seven_lt (n : ℕ) (a k x : ℝ)
    (hlo : 65 ≤ n) (hhi : n ≤ 127) (ha0 : 0 < a) (ha1 : a < 1)
    (haLower : ((7 : ℝ) - 1) / (7 + 1) ≤ a)
    (hk : k = ((7 : ℝ) + 1) / (2 * 7)) (hx : x ≤ k)
    (hlower : 1 - (1 - a ^ 2) * k ^ 2 ≤ 2 * a * x)
    (hmean : 1 + 1 / ((7 : ℝ) + n * (1 - a ^ 2) / 2) <
      2 * a * x + (1 - a ^ 2) * k ^ 2) :
    weightedEndpointMajorant 7 n a k x + weightedIntegralMajorant 7 n a k x < 1 := by
  -- Positive polynomial certificates supply the decay rate on the entire a interval.
  have hP : 0 < decaySlopePolynomial 7 127 (13 / 12) a := by
    apply decaySlopePolynomial_positive 7 127 (13 / 12) a
    · norm_num
    · exact haLower
    · exact ha1.le
  have hQ : 0 < decayEndpointPolynomial 7 127 (13 / 12) a := by
    apply decayEndpointPolynomial_positive 7 127 (13 / 12) a
    · norm_num
    · exact haLower
    · exact ha1.le
  refine weightedMajorants_lt_of_decayCertificates 7 65 n 127 a k x (13 / 12)
    ?_ ?_ ?_ hlo hhi ha0 ha1 ?_ hk hx hlower hmean hP hQ ?_
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · -- Both majorants decrease in the degree, so only the lower threshold is checked.
    rw [hk]
    norm_num [truncatedExponentialSum, exponentialRemainderMajorant, Finset.sum_range_succ]

/-- The certified decay and rational bounds exclude the prescribed finite degree range. -/
private lemma weightedMajorants_eight_lt (n : ℕ) (a k x : ℝ)
    (hlo : 82 ≤ n) (hhi : n ≤ 161) (ha0 : 0 < a) (ha1 : a < 1)
    (haLower : ((8 : ℝ) - 1) / (8 + 1) ≤ a)
    (hk : k = ((8 : ℝ) + 1) / (2 * 8)) (hx : x ≤ k)
    (hlower : 1 - (1 - a ^ 2) * k ^ 2 ≤ 2 * a * x)
    (hmean : 1 + 1 / ((8 : ℝ) + n * (1 - a ^ 2) / 2) <
      2 * a * x + (1 - a ^ 2) * k ^ 2) :
    weightedEndpointMajorant 8 n a k x + weightedIntegralMajorant 8 n a k x < 1 := by
  -- Positive polynomial certificates supply the decay rate on the entire a interval.
  have hP : 0 < decaySlopePolynomial 8 161 (13 / 12) a := by
    apply decaySlopePolynomial_positive 8 161 (13 / 12) a
    · norm_num
    · exact haLower
    · exact ha1.le
  have hQ : 0 < decayEndpointPolynomial 8 161 (13 / 12) a := by
    apply decayEndpointPolynomial_positive 8 161 (13 / 12) a
    · norm_num
    · exact haLower
    · exact ha1.le
  refine weightedMajorants_lt_of_decayCertificates 8 82 n 161 a k x (13 / 12)
    ?_ ?_ ?_ hlo hhi ha0 ha1 ?_ hk hx hlower hmean hP hQ ?_
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · -- Both majorants decrease in the degree, so only the lower threshold is checked.
    rw [hk]
    norm_num [truncatedExponentialSum, exponentialRemainderMajorant, Finset.sum_range_succ]

/-- The certified decay and rational bounds exclude the prescribed finite degree range. -/
private lemma weightedMajorants_twoLowest_lt (n : ℕ) (a k x : ℝ)
    (hlo : 10 ≤ n) (hhi : n ≤ 10) (ha0 : 0 < a) (ha1 : a < 1)
    (haLower : ((2 : ℝ) - 1) / (2 + 1) ≤ a)
    (hk : k = ((2 : ℝ) + 1) / (2 * 2)) (hx : x ≤ k)
    (hlower : 1 - (1 - a ^ 2) * k ^ 2 ≤ 2 * a * x)
    (hmean : 1 + 1 / ((2 : ℝ) + n * (1 - a ^ 2) / 2) <
      2 * a * x + (1 - a ^ 2) * k ^ 2) :
    weightedEndpointMajorant 2 n a k x + weightedIntegralMajorant 2 n a k x < 1 := by
  -- Positive polynomial certificates supply the decay rate on the entire a interval.
  have hP : 0 < decaySlopePolynomial 2 10 (13 / 10) a := by
    apply decaySlopePolynomial_positive 2 10 (13 / 10) a
    · norm_num
    · exact haLower
    · exact ha1.le
  have hQ : 0 < decayEndpointPolynomial 2 10 (13 / 10) a := by
    apply decayEndpointPolynomial_positive 2 10 (13 / 10) a
    · norm_num
    · exact haLower
    · exact ha1.le
  have hkval : k = 3 / 4 := by
    norm_num at hk
    exact hk
  rw [hkval] at hx hlower hmean ⊢
  have hβ0 (t : ℝ) (ht : t ∈ Set.Icc (0 : ℝ) 1) :
      0 ≤ productQuadraticMajorant a (3 / 4) x t := by
    apply (quadraticMajorant_bounds a (3 / 4) x t ha0.le _ _ hx hlower ht.1 ht.2).1
    all_goals norm_num
  refine weightedMajorants_two_lt_of_decayCertificates n 10 a x (13 / 10)
    ?_ hhi ha0 ha1 ?_ ?_ hβ0 hmean hP hQ ?_
  · omega
  · norm_num at haLower
    exact haLower
  · norm_num
  · -- Each of these finitely many degrees has an exact rational certificate.
    interval_cases n
    all_goals norm_num [exponentialRemainderMajorant, Finset.sum_range_succ]

/-- The certified decay and rational bounds exclude the prescribed finite degree range. -/
private lemma weightedMajorants_twoLower_lt (n : ℕ) (a k x : ℝ)
    (hlo : 11 ≤ n) (hhi : n ≤ 12) (ha0 : 0 < a) (ha1 : a < 1)
    (haLower : ((2 : ℝ) - 1) / (2 + 1) ≤ a)
    (hk : k = ((2 : ℝ) + 1) / (2 * 2)) (hx : x ≤ k)
    (hlower : 1 - (1 - a ^ 2) * k ^ 2 ≤ 2 * a * x)
    (hmean : 1 + 1 / ((2 : ℝ) + n * (1 - a ^ 2) / 2) <
      2 * a * x + (1 - a ^ 2) * k ^ 2) :
    weightedEndpointMajorant 2 n a k x + weightedIntegralMajorant 2 n a k x < 1 := by
  -- Positive polynomial certificates supply the decay rate on the entire a interval.
  have hP : 0 < decaySlopePolynomial 2 12 (5 / 4) a := by
    apply decaySlopePolynomial_positive 2 12 (5 / 4) a
    · norm_num
    · exact haLower
    · exact ha1.le
  have hQ : 0 < decayEndpointPolynomial 2 12 (5 / 4) a := by
    apply decayEndpointPolynomial_positive 2 12 (5 / 4) a
    · norm_num
    · exact haLower
    · exact ha1.le
  have hkval : k = 3 / 4 := by
    norm_num at hk
    exact hk
  rw [hkval] at hx hlower hmean ⊢
  have hβ0 (t : ℝ) (ht : t ∈ Set.Icc (0 : ℝ) 1) :
      0 ≤ productQuadraticMajorant a (3 / 4) x t := by
    apply (quadraticMajorant_bounds a (3 / 4) x t ha0.le _ _ hx hlower ht.1 ht.2).1
    all_goals norm_num
  refine weightedMajorants_two_lt_of_decayCertificates n 12 a x (5 / 4)
    ?_ hhi ha0 ha1 ?_ ?_ hβ0 hmean hP hQ ?_
  · omega
  · norm_num at haLower
    exact haLower
  · norm_num
  · -- Each of these finitely many degrees has an exact rational certificate.
    interval_cases n
    all_goals norm_num [exponentialRemainderMajorant, Finset.sum_range_succ]

/-- The certified decay and rational bounds exclude the prescribed finite degree range. -/
private lemma weightedMajorants_twoLow_lt (n : ℕ) (a k x : ℝ)
    (hlo : 13 ≤ n) (hhi : n ≤ 24) (ha0 : 0 < a) (ha1 : a < 1)
    (haLower : ((2 : ℝ) - 1) / (2 + 1) ≤ a)
    (hk : k = ((2 : ℝ) + 1) / (2 * 2)) (hx : x ≤ k)
    (hlower : 1 - (1 - a ^ 2) * k ^ 2 ≤ 2 * a * x)
    (hmean : 1 + 1 / ((2 : ℝ) + n * (1 - a ^ 2) / 2) <
      2 * a * x + (1 - a ^ 2) * k ^ 2) :
    weightedEndpointMajorant 2 n a k x + weightedIntegralMajorant 2 n a k x < 1 := by
  -- Positive polynomial certificates supply the decay rate on the entire a interval.
  have hP : 0 < decaySlopePolynomial 2 24 (11 / 10) a := by
    apply decaySlopePolynomial_positive 2 24 (11 / 10) a
    · norm_num
    · exact haLower
    · exact ha1.le
  have hQ : 0 < decayEndpointPolynomial 2 24 (11 / 10) a := by
    apply decayEndpointPolynomial_positive 2 24 (11 / 10) a
    · norm_num
    · exact haLower
    · exact ha1.le
  have hkval : k = 3 / 4 := by
    norm_num at hk
    exact hk
  rw [hkval] at hx hlower hmean ⊢
  have hβ0 (t : ℝ) (ht : t ∈ Set.Icc (0 : ℝ) 1) :
      0 ≤ productQuadraticMajorant a (3 / 4) x t := by
    apply (quadraticMajorant_bounds a (3 / 4) x t ha0.le _ _ hx hlower ht.1 ht.2).1
    all_goals norm_num
  refine weightedMajorants_two_lt_of_decayCertificates n 24 a x (11 / 10)
    ?_ hhi ha0 ha1 ?_ ?_ hβ0 hmean hP hQ ?_
  · omega
  · norm_num at haLower
    exact haLower
  · norm_num
  · -- Each of these finitely many degrees has an exact rational certificate.
    interval_cases n
    all_goals norm_num [exponentialRemainderMajorant, Finset.sum_range_succ]

/-- The scalar endpoint and remainder majorants have sum below one in the large-degree range. -/
private lemma weightedMajorants_lt_one (s n : ℕ) (a k x : ℝ) (hs : 2 ≤ s)
    (hn : (s + 1) ^ 2 < n) (ha0 : 0 < a) (ha1 : a < 1)
    (haR : 2 * (s : ℝ) / ((s : ℝ) + 1) - 1 < a)
    (hk : k = ((s : ℝ) + 1) / (2 * (s : ℝ))) (hx : x ≤ k)
    (hlower : 1 - (1 - a ^ 2) * k ^ 2 ≤ 2 * a * x)
    (hmean : 1 + 1 / ((s : ℝ) + n * (1 - a ^ 2) / 2) <
      2 * a * x + (1 - a ^ 2) * k ^ 2) :
    weightedEndpointMajorant s n a k x + weightedIntegralMajorant s n a k x < 1 := by
  -- The reciprocal constraints supply all positivity conditions for the scalar estimates.
  have hsR : (2 : ℝ) ≤ s := Nat.cast_le.mpr hs
  have hk0 : 0 ≤ k := by
    rw [hk]
    positivity
  have hk1 : k ≤ 1 := by
    rw [hk, div_le_one₀]
    · linarith
    · positivity
  have hquadratic (t : ℝ) (ht : t ∈ Set.Icc (0 : ℝ) 1) :
      0 ≤ productQuadraticMajorant a k x t ∧
        productQuadraticMajorant a k x t ≤
          1 - (1 - k ^ 2) * t - a ^ 2 * k ^ 2 * t * (1 - t) ∧
        1 - (1 - k ^ 2) * t - a ^ 2 * k ^ 2 * t * (1 - t) ≤ 1 :=
    quadraticMajorant_bounds a k x t ha0.le hk0 hk1 hx hlower ht.1 ht.2
  have hβ1 : productQuadraticMajorant a k x 1 ≤ k ^ 2 := by
    dsimp only [productQuadraticMajorant]
    nlinarith only [hlower]
  -- The seven unbounded small-weight tails are covered by exact threshold comparisons.
  by_cases hsupper : s ≤ 8
  · by_cases htail : exponentialDecayDegreeThreshold s ≤ n
    · exact weightedMajorants_above_decayThreshold s n a k x hs hsupper htail
        ha0 ha1.le hk hx hlower
    · have hsden : (0 : ℝ) < s + 1 := by positivity
      have hendpointIdentity : 2 * (s : ℝ) / ((s : ℝ) + 1) - 1 =
          ((s : ℝ) - 1) / ((s : ℝ) + 1) := by
        field_simp
        all_goals ring
      have haLower : ((s : ℝ) - 1) / ((s : ℝ) + 1) ≤ a := by
        rw [← hendpointIdentity]
        exact haR.le
      -- The finite partition uses stronger decay rates certified on the full a interval.
      interval_cases s
      all_goals norm_num [exponentialDecayDegreeThreshold] at htail
      · by_cases hten : n ≤ 10
        · refine weightedMajorants_twoLowest_lt n a k x ?_ hten ha0 ha1 haLower hk hx hlower hmean
          omega
        · by_cases htwelve : n ≤ 12
          · refine weightedMajorants_twoLower_lt n a k x ?_ htwelve ha0 ha1 haLower hk hx
              hlower hmean
            omega
          · by_cases htwentyFour : n ≤ 24
            · refine weightedMajorants_twoLow_lt n a k x ?_ htwentyFour ha0 ha1 haLower hk hx
                hlower hmean
              omega
            · by_cases htwentyNine : n ≤ 29
              · refine weightedMajorants_twoMiddle_lt n a k x ?_ htwentyNine ha0 ha1 haLower
                  hk hx hlower hmean
                omega
              · refine weightedMajorants_twoUpper_lt n a k x ?_ ?_ ha0 ha1 haLower hk hx
                  hlower hmean
                all_goals omega
      · refine weightedMajorants_three_lt n a k x ?_ ?_ ha0 ha1 haLower hk hx hlower hmean
        all_goals omega
      · refine weightedMajorants_four_lt n a k x ?_ ?_ ha0 ha1 haLower hk hx hlower hmean
        all_goals omega
      · refine weightedMajorants_five_lt n a k x ?_ ?_ ha0 ha1 haLower hk hx hlower hmean
        all_goals omega
      · refine weightedMajorants_six_lt n a k x ?_ ?_ ha0 ha1 haLower hk hx hlower hmean
        all_goals omega
      · refine weightedMajorants_seven_lt n a k x ?_ ?_ ha0 ha1 haLower hk hx hlower hmean
        all_goals omega
      · refine weightedMajorants_eight_lt n a k x ?_ ?_ ha0 ha1 haLower hk hx hlower hmean
        all_goals omega
  · -- The exact Gaussian sum and the decreasing endpoint envelope cover all large weights.
    have hslarge : 9 ≤ s := by omega
    have hendpoint := weightedEndpointMajorant_largeWeight_lt s n a k x hslarge hn
      ha0.le ha1.le hk (hquadratic 1 ⟨zero_le_one, le_rfl⟩).1 hβ1
    have hremainder := weightedIntegralMajorant_largeWeight_lt s n a k x hslarge hn
      ha0 ha1.le hk hx hlower
    linarith only [hendpoint, hremainder]

/-- Reciprocal factors confined by the disk constraints cannot simultaneously satisfy
the weighted origin upper bound and the weighted polar lower bound. -/
private lemma weightedProductMoments_incompatible {ι : Type*} [Fintype ι]
    (s : ℕ) (q : ι → ℂ) (a : ℝ) (hs : 2 ≤ s) (hn : 0 < Fintype.card ι)
    (ha0 : 0 < a) (ha1 : a < 1)
    (haR : 2 * (s : ℝ) / ((s : ℝ) + 1) - 1 < a)
    (hq : ∀ i, ‖q i‖ < ((s : ℝ) + 1) / (2 * (s : ℝ)))
    (hhalf : ∀ i, 1 - (1 - a ^ 2) * ‖q i‖ ^ 2 ≤ 2 * a * (q i).re)
    (horigin : ‖∫ t : ℝ in 0..1, (t : ℂ) ^ (s - 1) *
      ∏ i, (1 - (a : ℂ) * t * q i)‖ ≤
        (((s : ℝ) + 1) / (2 * (s : ℝ))) ^ Fintype.card ι /
          (Fintype.card ι + s : ℝ))
    (hpolar : 1 ≤ (s : ℝ) * ∫ t : ℝ in 0..1, t ^ (s - 1) *
      ‖∏ i, ((a : ℂ) + ((1 - a ^ 2) * t : ℝ) * q i)‖) : False := by
  -- The cardinality-one case uses only the first beta moment and the triangle inequality.
  have hspos : 0 < s := by omega
  by_cases hsingle : Fintype.card ι = 1
  · have hqle (i : ι) : ‖q i‖ ≤ ((s : ℝ) + 1) / (2 * (s : ℝ)) := (hq i).le
    exact (weightedPolar_single_lt_one s q a hspos hsingle ha0 ha1 hqle).not_ge hpolar
  have hnlarge : 2 ≤ Fintype.card ι := by omega
  by_cases hpair : Fintype.card ι = 2
  · have hqle (i : ι) : ‖q i‖ ≤ ((s : ℝ) + 1) / (2 * (s : ℝ)) := (hq i).le
    exact (weightedPolar_pair_lt_one s q a hspos hpair ha0 ha1 hqle).not_ge hpolar
  have hnthree : 3 ≤ Fintype.card ι := by omega
  -- The beta affine-moment inequality excludes the entire small-cardinality range.
  by_cases hsmall : Fintype.card ι ≤ (s + 1) ^ 2
  · have hqle (i : ι) : ‖q i‖ ≤ ((s : ℝ) + 1) / (2 * (s : ℝ)) := (hq i).le
    exact (weightedPolar_small_lt_one s q a hs hn hsmall ha0 ha1 hqle).not_ge hpolar
  have hnlargeRange : (s + 1) ^ 2 < Fintype.card ι := lt_of_not_ge hsmall
  let k : ℝ := ((s : ℝ) + 1) / (2 * (s : ℝ))
  let x : ℝ := (∑ i, (q i).re) / (Fintype.card ι : ℝ)
  have hqle (i : ι) : ‖q i‖ ≤ k := (hq i).le
  -- The quadratic polar inequality and beta Laplace estimate improve the mean bound.
  have hquadratic := weightedPolarQuadratic_lower s q a k hn hqle hpolar
  have hnonneg (t : ℝ) (_ht : t ∈ Set.Icc (0 : ℝ) 1) :
      0 ≤ a ^ 2 + 2 * a * (1 - a ^ 2) * x * t +
        (1 - a ^ 2) ^ 2 * k ^ 2 * t ^ 2 := by
    have h := affineMeanSquare_nonneg q a ((1 - a ^ 2) * t) k hn hqle
    simpa only [x, mul_pow, mul_assoc, mul_left_comm, mul_comm] using h
  have hmean := weightedPolarMean_improved s (Fintype.card ι) hs hn a k x
    ha0 ha1 hnonneg hquadratic
  -- The telescoping identity forces the scalar majorants above one, contrary to their bounds.
  have hk : 0 ≤ k := by
    dsimp only [k]
    positivity
  have hmajorant := weightedProductMajorants_ge_one s q a k x hspos hnlarge ha0.le hk
    hqle rfl horigin
  have hbounds := reciprocalMean_bounds q a k hn ha0.le ha1.le hqle hhalf
  exact (weightedMajorants_lt_one s (Fintype.card ι) a k x hs hnlargeRange ha0 ha1 haR
    rfl hbounds.2 hbounds.1 hmean).not_ge hmajorant

/-- For a monic polynomial, a counterexample in the strict real interior contradicts
the weighted origin and polar moment estimates. -/
private lemma weightedCounterexample_impossible (s : ℕ) (g : ℂ[X]) (a : ℝ)
    (hs : 2 ≤ s) (hg : 0 < g.natDegree) (hmonic : g.Monic)
    (hroots : g.rootSet ℂ ⊆ Metric.closedBall (0 : ℂ) 1)
    (ha : 2 * (s : ℝ) / ((s : ℝ) + 1) - 1 < a) (ha1 : a < 1)
    (hga : g.eval (a : ℂ) ≠ 0)
    (hfar : ∀ z : ℂ, (weightedDerivative s g a).IsRoot z →
      2 * (s : ℝ) / ((s : ℝ) + 1) < ‖(a : ℂ) - z‖) : False := by
  classical
  -- All remaining analytic information is encoded by the reciprocal roots with multiplicity.
  let p := weightedDerivative s g a
  let q : p.roots → ℂ := fun z ↦ ((a : ℂ) - (z : ℂ))⁻¹
  have hspos : 0 < s := by omega
  have hsR : (2 : ℝ) ≤ s := Nat.cast_le.mpr hs
  have hsden : 0 < (s : ℝ) + 1 := by positivity
  have hRone : 1 ≤ 2 * (s : ℝ) / ((s : ℝ) + 1) := by
    rw [le_div_iff₀ hsden]
    linarith
  have ha0 : 0 < a := by linarith
  have hcard : Fintype.card p.roots = g.natDegree := by
    rw [Multiset.card_coe, ← (IsAlgClosed.splits _).natDegree_eq_card_roots,
      weightedDerivative_natDegree s g a hg]
  have hn : 0 < Fintype.card p.roots := by rwa [hcard]
  have hpzero : p ≠ 0 := by
    apply ne_zero_of_natDegree_gt
    rwa [weightedDerivative_natDegree s g a hg]
  have hq (z : p.roots) : ‖q z‖ < ((s : ℝ) + 1) / (2 * (s : ℝ)) := by
    have hzroot := (mem_roots hpzero).mp (Multiset.coe_mem (x := z))
    exact reciprocalRoot_norm_lt s hspos a z (hfar z hzroot)
  have hqbound (z : ℂ) (hz : z ∈ p.roots) :
      ‖((a : ℂ) - z)⁻¹‖ ≤ ((s : ℝ) + 1) / (2 * (s : ℝ)) := by
    have hzroot := (mem_roots hpzero).mp hz
    exact (reciprocalRoot_norm_lt s hspos a z (hfar z hzroot)).le
  have hhalf (z : p.roots) :
      1 - (1 - a ^ 2) * ‖q z‖ ^ 2 ≤ 2 * a * (q z).re := by
    have hzroot := (mem_roots hpzero).mp (Multiset.coe_mem (x := z))
    have hanorm : ‖(a : ℂ)‖ ≤ 1 := by
      simpa only [Complex.norm_of_nonneg ha0.le] using ha1.le
    have hznorm : ‖(z : ℂ)‖ ≤ 1 := by
      simpa only [Metric.mem_closedBall, dist_zero_right] using
        weightedDerivative_roots_subset s g a hspos hg hroots hanorm
          (mem_rootSet.mpr ⟨hpzero, hzroot⟩)
    have hpos : 0 < ‖(a : ℂ) - (z : ℂ)‖ :=
      (lt_of_lt_of_le zero_lt_one hRone).trans (hfar z hzroot)
    exact reciprocalRoot_halfPlane a z hznorm (norm_pos_iff.mp hpos)
  -- The origin and polar identities supply exactly the two incompatible moment bounds.
  have harg (t : ℝ) : (a : ℂ) - (a : ℂ) * t = (a : ℂ) + (-(a : ℂ) * t) := by ring
  have hfactor (t : ℝ) (z : p.roots) :
      1 + (-(a : ℂ) * t) * ((a : ℂ) - (z : ℂ))⁻¹ =
        1 - (a : ℂ) * t * q z := by ring
  have hWa : p.eval (a : ℂ) ≠ 0 := by
    rw [weightedDerivative_eval]
    simpa only [sub_self, zero_mul, zero_add] using
      mul_ne_zero (Nat.cast_ne_zero.mpr hspos.ne') hga
  have horigin := weightedDerivative_originMoment_bound s g a
    (((s : ℝ) + 1) / (2 * (s : ℝ))) hspos hg hmonic hroots hqbound
  have hratio (t : ℝ) :
      (weightedDerivative s g a).eval ((a : ℂ) - (a : ℂ) * t) /
        (weightedDerivative s g a).eval (a : ℂ) =
      ∏ z : p.roots, (1 - (a : ℂ) * t * q z) := by
    rw [harg]
    exact (evalRatio_eq_finiteRootProduct p a (-(a : ℂ) * t) hWa).trans
      (Finset.prod_congr rfl (fun z _ ↦ hfactor t z))
  simp_rw [hratio] at horigin
  have hpolar := weightedDerivative_polarNorm_lower s g a hspos hg ha0 ha1.le hga hroots
  rw [← hcard] at horigin
  exact weightedProductMoments_incompatible s q a hs hn ha0 ha1 ha hq hhalf horigin hpolar

section

-- Route correction: the additional analytic imports change the inferred metric in
-- `Metric.closedBall`; preserve the original additive-group metric in this statement.
-- Local instance justification (elaboration stability): the frozen type uses
-- `SeminormedAddCommGroup.toPseudoMetricSpace` through
-- `NormedAddCommGroup.toSeminormedAddCommGroup` and `Complex.instNormedAddCommGroup`.
-- Prefer exactly this existing path over the newly imported normed-field path.
attribute [local instance 2000] SeminormedAddCommGroup.toPseudoMetricSpace
  NormedAddCommGroup.toSeminormedAddCommGroup Complex.instNormedAddCommGroup

/-- **Theorem 1.2 (§3.3).**
If `s ≥ 2` and `g` has positive degree `r` with all its zeros in
the closed unit disk, then for every `a` in that disk the weighted derivative
`(X - C a) * derivative g + C (s : ℂ) * g` has a zero `ζ` satisfying
`‖a - ζ‖ ≤ 2 * (s : ℝ) / ((s : ℝ) + 1)`. -/
theorem existsRootNearDerivativeCombination (s r : ℕ) (g : ℂ[X]) (a : ℂ)
    (hs : 2 ≤ s) (hr : 0 < r) (hdegree : g.natDegree = r)
    (hroots : g.rootSet ℂ ⊆ Metric.closedBall (0 : ℂ) 1) (ha : ‖a‖ ≤ 1) :
    ∃ ζ : ℂ, ((X - C a) * derivative g + C (s : ℂ) * g).IsRoot ζ ∧
      ‖a - ζ‖ ≤ 2 * (s : ℝ) / ((s : ℝ) + 1) := by
  -- Normalize once; unit rotations preserve the disk and every distance in the conclusion.
  have hg : 0 < g.natDegree := hdegree.symm ▸ hr
  obtain ⟨u, c, h, hu, hc, hau, hmonic, hhdegree, hhroots, hcov⟩ :=
    normalizedWeightedDerivative s g a hg hroots
  have hhpos : 0 < h.natDegree := hhdegree.symm ▸ hg
  have hnormalized : ∃ w : ℂ, (weightedDerivative s h (‖a‖ : ℂ)).IsRoot w ∧
      ‖(‖a‖ : ℂ) - w‖ ≤ 2 * (s : ℝ) / ((s : ℝ) + 1) := by
    by_contra! hfar
    obtain ⟨hlower, hupper, hnonzero⟩ :=
      weightedCounterexampleBounds s h ‖a‖ hs hhpos hhroots (norm_nonneg a) ha hfar
    exact weightedCounterexample_impossible s h ‖a‖ hs hhpos hmonic hhroots
      hlower hupper hnonzero hfar
  -- Transfer the normalized root back through the inverse change of variable.
  obtain ⟨w, hw, hd⟩ := hnormalized
  refine ⟨u * w, ?_, ?_⟩
  · have heval : c * (weightedDerivative s g a).eval (u * w) = 0 :=
      (hcov w).symm.trans hw
    exact (mul_eq_zero.mp heval).resolve_left hc
  · calc
      ‖a - u * w‖ = ‖u * ((‖a‖ : ℂ) - w)‖ := by rw [mul_sub, ← hau]
      _ = ‖(‖a‖ : ℂ) - w‖ := by rw [norm_mul, hu, one_mul]
      _ ≤ 2 * (s : ℝ) / ((s : ℝ) + 1) := hd

end

end Polynomial
