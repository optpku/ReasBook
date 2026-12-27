/-
Copyright (c) 2026 Yankun Wang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yankun Wang
-/
module

public import NumberFields_Keune_2023.Ch8.Corollary_8_98_DirichletDensity
public import Mathlib.Data.Int.ModEq
public import Mathlib.Data.Nat.Totient
public import Mathlib.NumberTheory.LSeries.PrimesInAP
public import Mathlib.RingTheory.Ideal.Maximal
public import Mathlib.RingTheory.Ideal.Norm.AbsNorm
public import Mathlib.Analysis.Complex.RealDeriv
public import Mathlib.Analysis.Calculus.MeanValue
public import Mathlib.Analysis.SpecialFunctions.Log.Deriv
public import Mathlib.Algebra.Ring.Int.Field

/-! # Theorem 9.52 · Keune, *Number Fields* -/

@[expose] public section

noncomputable section

open Filter Set

open scoped Topology NumberField

namespace NumberField

def primesInAP (N : ℕ) (a : ℤ) : Set (Ideal (𝓞 ℚ)) :=
  {I | I.IsMaximal ∧ (Ideal.absNorm I : ℤ) ≡ a [ZMOD N]}

theorem mem_primesInAP {N : ℕ} {a : ℤ} {I : Ideal (𝓞 ℚ)} :
    I ∈ primesInAP N a ↔ I.IsMaximal ∧ (Ideal.absNorm I : ℤ) ≡ a [ZMOD N] :=
  Iff.rfl

private def apPrimeCoeff {N : ℕ} (a : ZMod N) (n : ℕ) : ℂ :=
  if n.Prime ∧ (n : ZMod N) = a then 1 else 0

private theorem apPrimeCoeff_abscissa {N : ℕ} (a : ZMod N) :
    LSeries.abscissaOfAbsConv (apPrimeCoeff a) ≤ 1 := by
  apply LSeries.abscissaOfAbsConv_le_of_forall_lt_LSeriesSummable
  intro y hy
  apply LSeriesSummable_of_bounded_of_one_lt_real (m := 1) _ hy
  intro n _
  unfold apPrimeCoeff
  split_ifs <;> simp

private theorem apPrimeSeries_eventually_bound {N : ℕ} [NeZero N] {a : ZMod N} (ha : IsUnit a) :
    ∃ C : ℝ, ∀ᶠ x : ℝ in 𝓝[>] 1,
      ‖LSeries (apPrimeCoeff a) x + (N.totient : ℂ)⁻¹ * Real.log (x - 1)‖ ≤ C := by
  let κ : ℂ := (N.totient : ℂ)⁻¹
  let F (x : ℝ) := LSeries (apPrimeCoeff a) x + κ * Real.log (x - 1)
  let V (n : ℕ) := ArithmeticFunction.vonMangoldt.residueClass a n
  let c (n : ℕ) := if n.Prime then 0 else V n
  let b (n : ℕ) := c n / n
  have bnonneg (n : ℕ) : 0 ≤ b n := by
    apply div_nonneg _ (Nat.cast_nonneg n)
    unfold c
    split_ifs
    · rfl
    · exact ArithmeticFunction.vonMangoldt.residueClass_nonneg a n
  have hb : Summable b := ArithmeticFunction.vonMangoldt.summable_residueClass_non_primes_div a
  have hcb (x : ℝ) (hx : 1 < x) (n : ℕ) :
      ‖LSeries.term (fun n => (c n : ℂ)) (x : ℂ) n‖ ≤ b n := by
    rcases n.eq_zero_or_pos with rfl | hn
    · simp [b]
    have hc : 0 ≤ c n := by
      unfold c
      split_ifs
      · rfl
      · exact ArithmeticFunction.vonMangoldt.residueClass_nonneg a n
    rw [LSeries.term_of_ne_zero hn.ne', norm_div, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg hc, Complex.norm_natCast_cpow_of_pos hn, Complex.ofReal_re]
    unfold b
    refine div_le_div_of_nonneg_left hc (Nat.cast_pos.mpr hn) ?_
    calc
      (n : ℝ) = (n : ℝ) ^ (1 : ℝ) := (Real.rpow_one _).symm
      _ ≤ _ := Real.rpow_le_rpow_of_exponent_le (Nat.one_le_cast.mpr hn) hx.le
  have hs (x : ℝ) (hx : 1 < x) :
      Summable fun n => ‖LSeries.term (fun n => (c n : ℂ)) (x : ℂ) n‖ :=
    hb.of_nonneg_of_le (fun _ => norm_nonneg _) (hcb x hx)
  have hsmall (x : ℝ) (hx : 1 < x) :
      ‖LSeries (fun n => (c n : ℂ)) (x : ℂ)‖ ≤ ∑' n, b n :=
    (norm_tsum_le_tsum_norm (hs x hx)).trans ((hs x hx).tsum_le_tsum (hcb x hx) hb)
  have hxE (x : ℝ) (hx : 1 < x) : (1 : EReal) < (x : EReal) := by
    exact_mod_cast hx
  have hsplit (x : ℝ) (hx : 1 < x) :
      LSeries (LSeries.logMul (apPrimeCoeff a)) (x : ℂ) =
      LSeries (fun n => (V n : ℂ)) (x : ℂ) - LSeries (fun n => (c n : ℂ)) (x : ℂ) := by
    rw [← LSeries_sub
      (LSeriesSummable_of_abscissaOfAbsConv_lt_re
        ((ArithmeticFunction.vonMangoldt.abscissaOfAbsConv_residueClass_le_one a).trans_lt
          (by simpa using hxE x hx))) (hs x hx).of_norm]
    apply LSeries_congr
    intro n hn
    simp only [Pi.sub_apply]
    by_cases hp : n.Prime
    · by_cases hres : (n : ZMod N) = a
      · simp [LSeries.logMul, apPrimeCoeff, hp, hres, c, V, ArithmeticFunction.vonMangoldt.residueClass,
          ArithmeticFunction.vonMangoldt_apply_prime hp]
      · simp [LSeries.logMul, apPrimeCoeff, hp, hres, c, V, ArithmeticFunction.vonMangoldt.residueClass]
    · simp [LSeries.logMul, apPrimeCoeff, hp, c, V]
  let A (x : ℝ) := ArithmeticFunction.vonMangoldt.LFunctionResidueClassAux a (x : ℂ)
  have hA : ContinuousOn A (Icc (1 : ℝ) 2) :=
    (ArithmeticFunction.vonMangoldt.continuousOn_LFunctionResidueClassAux a).comp
      Complex.continuous_ofReal.continuousOn (fun x hx => by simpa using hx.1)
  obtain ⟨C, hC⟩ := isCompact_Icc.bddAbove_image hA.norm
  have hCe (x : ℝ) (hx : x ∈ Icc (1 : ℝ) 2) : ‖A x‖ ≤ C :=
    hC (mem_image_of_mem (fun x => ‖A x‖) hx)
  let d (x : ℝ) := LSeries (fun n => (c n : ℂ)) (x : ℂ) - A x
  have hd (x : ℝ) (hx : 1 < x) : HasDerivAt F (d x) x := by
    have hp : HasDerivAt (fun x : ℝ => LSeries (apPrimeCoeff a) (x : ℂ))
        (-LSeries (LSeries.logMul (apPrimeCoeff a)) (x : ℂ)) x :=
      (LSeries_hasDerivAt ((apPrimeCoeff_abscissa a).trans_lt (by simpa using hxE x hx))).comp_ofReal
    have hlog : HasDerivAt (fun x : ℝ => Real.log (x - 1)) (x - 1)⁻¹ x := by
      simpa only [id_eq, one_div] using ((hasDerivAt_id x).sub_const (1 : ℝ)).log (sub_ne_zero.mpr hx.ne')
    have htotal := hp.add (hlog.ofReal_comp.const_mul κ)
    rw [hsplit x hx] at htotal
    have heq : d x = -(LSeries (fun n => (V n : ℂ)) (x : ℂ) -
        LSeries (fun n => (c n : ℂ)) (x : ℂ)) + κ * (((x - 1)⁻¹ : ℝ) : ℂ) := by
      change _ - A x = _
      rw [show A x = LSeries (fun n => (V n : ℂ)) (x : ℂ) - κ / ((x : ℂ) - 1) from
        ArithmeticFunction.vonMangoldt.eqOn_LFunctionResidueClassAux ha (by simpa using hx)]
      push_cast
      ring
    rw [heq]
    exact htotal
  let B := (∑' n, b n) + C
  have hd_bound (x : ℝ) (hx : x ∈ Ioc (1 : ℝ) 2) : ‖d x‖ ≤ B :=
    (norm_sub_le _ _).trans (add_le_add (hsmall x hx.1) (hCe x (Ioc_subset_Icc_self hx)))
  have hB : 0 ≤ B := (norm_nonneg (d 2)).trans (hd_bound 2 ⟨by norm_num, le_rfl⟩)
  refine ⟨‖F 2‖ + B, ?_⟩
  have ht : ∀ᶠ x : ℝ in 𝓝[>] 1, x < 2 :=
    mem_of_superset (mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds (by norm_num : (1 : ℝ) < 2)))
      (fun _ h => h)
  filter_upwards [self_mem_nhdsWithin, ht] with x hx hx'
  have hxI : x ∈ Ioc (1 : ℝ) 2 := ⟨hx, hx'.le⟩
  have hdist := (convex_Ioc (1 : ℝ) (2 : ℝ)).norm_image_sub_le_of_norm_hasDerivWithin_le
    (fun y hy => (hd y hy.1).hasDerivWithinAt) hd_bound
    (show (2 : ℝ) ∈ Ioc (1 : ℝ) 2 from ⟨by norm_num, le_rfl⟩) hxI
  have hdist' : ‖x - 2‖ ≤ 1 := by
    rw [Real.norm_eq_abs, abs_of_neg (sub_neg.mpr hx')]
    have hh : 1 < x := hx
    linarith
  change ‖F x‖ ≤ ‖F 2‖ + B
  calc
    _ = ‖F (2 : ℝ) + (F x - F 2)‖ := by ring_nf
    _ ≤ _ := (norm_add_le _ _).trans (add_le_add_right
      (hdist.trans (by simpa using mul_le_mul_of_nonneg_left hdist' hB)) _)

private theorem ratSpanNorm (n : ℕ) : Ideal.absNorm (Ideal.span {(n : 𝓞 ℚ)}) = n := by
  rw [Ideal.absNorm_span_natCast, RingOfIntegers.rank, Module.finrank_self, pow_one]

private theorem ratPrimeSpanMaximal {p : ℕ} (hp : p.Prime) :
    (Ideal.span {(p : 𝓞 ℚ)}).IsMaximal := by
  have hI : (Ideal.span {(p : 𝓞 ℚ)}).IsPrime :=
    Ideal.isPrime_of_irreducible_absNorm (by rw [ratSpanNorm]; exact (Nat.prime_iff.mp hp).irreducible)
  exact hI.isMaximal (by simp [hp.ne_zero])

private theorem intMap_absNorm (I : Ideal (𝓞 ℚ)) :
    Ideal.absNorm (I.map Rat.ringOfIntegersEquiv.toRingHom) = Ideal.absNorm I := by
  rw [Ideal.absNorm_apply, Ideal.absNorm_apply, Submodule.cardQuot_apply, Submodule.cardQuot_apply]
  exact Nat.card_congr
    (Ideal.quotientEquiv I (I.map Rat.ringOfIntegersEquiv.toRingHom) Rat.ringOfIntegersEquiv rfl).toEquiv.symm

private theorem ratIdeal_span_absNorm (I : Ideal (𝓞 ℚ)) :
    Ideal.span {(Ideal.absNorm I : 𝓞 ℚ)} = I := by
  apply (Ideal.relIsoOfBijective Rat.ringOfIntegersEquiv.toRingHom Rat.ringOfIntegersEquiv.bijective).symm.injective
  change Ideal.map Rat.ringOfIntegersEquiv.toRingHom _ = Ideal.map Rat.ringOfIntegersEquiv.toRingHom _
  rw [Ideal.map_span, Set.image_singleton, map_natCast,
    ← intMap_absNorm I, Int.ideal_span_absNorm_eq_self]

private theorem ratIdealNorm_prime {I : Ideal (𝓞 ℚ)} (hI : I.IsMaximal) :
    (Ideal.absNorm I).Prime := by
  rw [← intMap_absNorm I, Int.prime_absNorm]
  let e := Rat.ringOfIntegersEquiv
  have hm : (I.map e.toRingHom).IsMaximal := hI.map_bijective e.toRingHom e.bijective
  exact Ideal.prime_of_isPrime
    (Ring.ne_bot_of_isMaximal_of_not_isField hm Int.not_isField) hm.isPrime

private def ratPrimeEquiv : Nat.Primes ≃ {I : Ideal (𝓞 ℚ) // I.IsMaximal} where
  toFun p := ⟨Ideal.span {(p.1 : 𝓞 ℚ)}, ratPrimeSpanMaximal p.2⟩
  invFun I := ⟨Ideal.absNorm I.1, ratIdealNorm_prime I.2⟩
  left_inv p := Subtype.ext (ratSpanNorm p.1)
  right_inv I := Subtype.ext (ratIdeal_span_absNorm I.1)

private def apPrimeSeries {N : ℕ} (a : ZMod N) (x : ℝ) : ℝ :=
  ∑' p : {p : ℕ // p.Prime ∧ (p : ZMod N) = a}, (p.1 : ℝ) ^ (-x)

private theorem apPrimeSeries_eq_LSeries {N : ℕ} (a : ZMod N) (x : ℝ) :
    (apPrimeSeries a x : ℂ) = LSeries (apPrimeCoeff a) (x : ℂ) := by
  classical
  let S : Set ℕ := {p : ℕ | p.Prime ∧ (p : ZMod N) = a}
  change ((∑' p : S, (p.1 : ℝ) ^ (-x) : ℝ) : ℂ) = _
  rw [_root_.tsum_subtype S (fun n : ℕ => (n : ℝ) ^ (-x)), Complex.ofReal_tsum]
  unfold LSeries
  refine tsum_congr fun n => ?_
  rcases n.eq_zero_or_pos with rfl | hn
  · simp [S, Nat.not_prime_zero]
  by_cases h : n.Prime ∧ (n : ZMod N) = a
  · simp only [Set.indicator_of_mem (show n ∈ S from h),
      LSeries.term_of_ne_zero hn.ne', apPrimeCoeff, h, true_and, if_true]
    rw [Real.rpow_neg (Nat.cast_nonneg _), Complex.ofReal_inv,
      Complex.ofReal_cpow (Nat.cast_nonneg _), Complex.ofReal_natCast, one_div]
  · simp [Set.indicator_of_notMem (show n ∉ S from h), LSeries.term_of_ne_zero hn.ne', apPrimeCoeff, h]

private theorem tendsto_negLogSubOne :
    Tendsto (fun x : ℝ => -Real.log (x - 1)) (𝓝[>] (1 : ℝ)) atTop := by
  have hsub : Tendsto (fun x : ℝ => x - 1) (𝓝[>] (1 : ℝ)) (𝓝[>] 0) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨?_, ?_⟩
    · have h : Tendsto (fun x : ℝ => x - 1) (𝓝 (1 : ℝ)) (𝓝 (1 - 1)) :=
        tendsto_id.sub tendsto_const_nhds
      simpa using h.mono_left nhdsWithin_le_nhds
    · filter_upwards [self_mem_nhdsWithin] with x hx
      exact sub_pos.mpr (show 1 < x from hx)
  exact tendsto_neg_atTop_iff.mpr (Real.tendsto_log_nhdsGT_zero.comp hsub)

private theorem apPrimeSeries_limit {N : ℕ} [NeZero N] {a : ZMod N} (ha : IsUnit a) :
    Tendsto (fun x : ℝ => apPrimeSeries a x / -Real.log (x - 1))
      (𝓝[>] (1 : ℝ)) (𝓝 ((N.totient : ℝ)⁻¹)) := by
  obtain ⟨C, hC⟩ := apPrimeSeries_eventually_bound ha
  let L (x : ℝ) := -Real.log (x - 1)
  let κ := (N.totient : ℝ)⁻¹
  have hL : Tendsto L (𝓝[>] (1 : ℝ)) atTop := tendsto_negLogSubOne
  have hpos := hL.eventually_gt_atTop (0 : ℝ)
  have ht : Tendsto (fun x => (apPrimeSeries a x + κ * Real.log (x - 1)) / L x)
      (𝓝[>] (1 : ℝ)) (𝓝 0) := by
    refine squeeze_zero_norm' ?_ (hL.const_div_atTop C)
    filter_upwards [hC, hpos] with x hx hxpos
    rw [norm_div, Real.norm_eq_abs (L x), abs_of_pos hxpos]
    refine div_le_div_of_nonneg_right ?_ hxpos.le
    simpa only [← apPrimeSeries_eq_LSeries, ← Complex.ofReal_natCast, ← Complex.ofReal_inv,
      ← Complex.ofReal_mul, ← Complex.ofReal_add, Complex.norm_real] using hx
  have htc : Tendsto (fun x => (apPrimeSeries a x + κ * Real.log (x - 1)) / L x + κ)
      (𝓝[>] (1 : ℝ)) (𝓝 κ) := by simpa using ht.add_const κ
  refine htc.congr' ?_
  filter_upwards [hpos] with x hx
  change (apPrimeSeries a x + κ * Real.log (x - 1)) / L x + κ = apPrimeSeries a x / L x
  rw [show Real.log (x - 1) = -L x from (neg_neg _).symm]
  field_simp [hx.ne']
  ring

private theorem ratPrimeSeries_eq_apSeries (N : ℕ) (a : ℤ) (x : ℝ) :
    primeDirichletSeries ℚ (primesInAP N a) x = apPrimeSeries (a : ZMod N) x := by
  let e : {p : ℕ // p.Prime ∧ (p : ZMod N) = (a : ZMod N)} ≃ primesInAP N a := {
    toFun p := ⟨(ratPrimeEquiv ⟨p.1, p.2.1⟩).1,
      ⟨(ratPrimeEquiv ⟨p.1, p.2.1⟩).2, by
        change ((Ideal.absNorm (Ideal.span {(p.1 : 𝓞 ℚ)}) : ℕ) : ℤ) ≡ a [ZMOD N]
        rw [ratSpanNorm, ← ZMod.intCast_eq_intCast_iff, Int.cast_natCast]
        exact p.2.2⟩⟩
    invFun I := ⟨Ideal.absNorm I.1, ratIdealNorm_prime I.2.1, by
      rw [← Int.cast_natCast, ZMod.intCast_eq_intCast_iff]
      exact I.2.2⟩
    left_inv p := Subtype.ext (ratSpanNorm p.1)
    right_inv I := Subtype.ext (ratIdeal_span_absNorm I.1) }
  exact (e.tsum_eq (fun I => (Ideal.absNorm I.1 : ℝ) ^ (-x))).symm.trans
    (tsum_congr (fun p => by
      change (Ideal.absNorm (Ideal.span {(p.1 : 𝓞 ℚ)}) : ℝ) ^ (-x) = _
      rw [ratSpanNorm]))

private theorem ratAllPrimeSeries_eq_apSeries (x : ℝ) :
    primeDirichletSeries ℚ {p : Ideal (𝓞 ℚ) | p.IsMaximal} x = apPrimeSeries (1 : ZMod 1) x := by
  let e : {p : ℕ // p.Prime ∧ (p : ZMod 1) = 1} ≃ Nat.Primes := {
    toFun p := ⟨p.1, p.2.1⟩
    invFun p := ⟨p.1, p.2, Subsingleton.elim _ _⟩
    left_inv p := Subtype.ext rfl
    right_inv p := Subtype.ext rfl }
  exact ((e.trans ratPrimeEquiv).tsum_eq
    (fun I => (Ideal.absNorm I.1 : ℝ) ^ (-x))).symm.trans
      (tsum_congr (fun p => by
        change (Ideal.absNorm (Ideal.span {(p.1 : 𝓞 ℚ)}) : ℝ) ^ (-x) = _
        rw [ratSpanNorm]))

theorem hasDirichletDensity_primesInAP (N : ℕ) [NeZero N] (a : ℤ) (ha : IsCoprime a N) :
    HasDirichletDensity ℚ (primesInAP N a) ((Nat.totient N : ℝ)⁻¹) :=
  by
  have hau : IsUnit (a : ZMod N) := by
    rwa [ZMod.coe_int_isUnit_iff_isCoprime, isCoprime_comm]
  have hnum := apPrimeSeries_limit hau
  have hden : Tendsto
      (fun x : ℝ => apPrimeSeries (1 : ZMod 1) x / -Real.log (x - 1))
      (𝓝[>] (1 : ℝ)) (𝓝 1) := by
    simpa using apPrimeSeries_limit (N := 1) isUnit_one
  unfold HasDirichletDensity
  have hratio : Tendsto
      (fun x : ℝ => (apPrimeSeries (a : ZMod N) x / -Real.log (x - 1)) /
        (apPrimeSeries (1 : ZMod 1) x / -Real.log (x - 1)))
      (𝓝[>] (1 : ℝ)) (𝓝 ((N.totient : ℝ)⁻¹)) := by simpa [Pi.div_def] using hnum.div hden one_ne_zero
  refine hratio.congr' ?_
  filter_upwards [tendsto_negLogSubOne.eventually_gt_atTop (0 : ℝ)] with x hx
  rw [ratPrimeSeries_eq_apSeries, ratAllPrimeSeries_eq_apSeries]
  exact div_div_div_cancel_right₀ hx.ne' _ _

theorem infinite_primesInAP_modEq (N : ℕ) [NeZero N] (a : ℤ) (ha : IsCoprime a N) :
    Set.Infinite {p : ℕ | Nat.Prime p ∧ (p : ℤ) ≡ a [ZMOD N]} :=
  by
  have hau : IsUnit (a : ZMod N) := by
    rwa [ZMod.coe_int_isUnit_iff_isCoprime, isCoprime_comm]
  simpa only [← ZMod.intCast_eq_intCast_iff, Int.cast_natCast] using
    Nat.infinite_setOf_prime_and_eq_mod hau

theorem primesInAP_span_nat_iff {N : ℕ} {a : ℤ} {p : ℕ} (hp : Nat.Prime p) :
    Ideal.span {(p : 𝓞 ℚ)} ∈ primesInAP N a ↔ (p : ℤ) ≡ a [ZMOD N] :=
  by
  rw [mem_primesInAP, ratSpanNorm]
  exact and_iff_right (ratPrimeSpanMaximal hp)

end NumberField
