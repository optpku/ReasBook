/-
Copyright (c) 2026 Yankun Wang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yankun Wang
-/
module

public import NumberFields_Keune_2023.Ch16.Assumption_16_3
public import Mathlib.FieldTheory.IntermediateField.Adjoin.Basic
import Mathlib.Topology.Algebra.Module.FiniteDimension
import Mathlib.Topology.Algebra.Valued.NormedValued
import Mathlib.NumberTheory.Padics.Hensel
import Mathlib.RingTheory.Valuation.Basic
import Mathlib.Algebra.Order.GroupWithZero.Canonical
import Mathlib.Data.Int.Basic

/-! # Lemma 16.2 · Keune, *Number Fields* -/

@[expose] public section

noncomputable section

open scoped NumberField WithZero algebraMap
open IsDedekindDomain Polynomial

universe u

namespace NumberField

variable {p : ℕ} [Fact p.Prime]

/-- Generate a p-adic subfield from a rational subfield of the same algebraic closure. -/
def padicSpan (M : IntermediateField ℚ (PadicAlgCl p)) :
    IntermediateField ℚ_[p] (PadicAlgCl p) :=
  IntermediateField.adjoin ℚ_[p] (M : Set (PadicAlgCl p))

/-- Generating over the p-adic base preserves the compositum of the rational subfields. -/
theorem padicSpan_sup (M N : IntermediateField ℚ (PadicAlgCl p)) :
    padicSpan (M ⊔ N) = padicSpan M ⊔ padicSpan N := by
  apply le_antisymm
  · let T := padicSpan M ⊔ padicSpan N
    have hm : M ≤ T.restrictScalars ℚ := by
      intro x hx
      exact (show padicSpan M ≤ T from le_sup_left)
        (IntermediateField.subset_adjoin ℚ_[p] _ hx)
    have hn : N ≤ T.restrictScalars ℚ := by
      intro x hx
      exact (show padicSpan N ≤ T from le_sup_right)
        (IntermediateField.subset_adjoin ℚ_[p] _ hx)
    exact IntermediateField.adjoin_le_iff.mpr (sup_le hm hn)
  · exact sup_le
      (IntermediateField.adjoin.mono ℚ_[p] _ _ (show M ≤ M ⊔ N from le_sup_left))
      (IntermediateField.adjoin.mono ℚ_[p] _ _ (show N ≤ M ⊔ N from le_sup_right))

private theorem exists_padicInt_pow_eq_one_add_mul_pow {p m : ℕ} [Fact p.Prime]
    (hm : ¬ p ∣ m) (x : ℤ_[p]) : ∃ y : ℤ_[p], y ^ m = 1 + (p : ℤ_[p]) * x ^ m := by
  -- Hensel lifts the root 1 of the reduction of this polynomial.
  let c : ℤ_[p] := 1 + (p : ℤ_[p]) * x ^ m
  let F : Polynomial ℤ_[p] := X ^ m - C c
  have hf : F.aeval (1 : ℤ_[p]) = -(p : ℤ_[p]) * x ^ m := by
    simp [F, c]
  have hd : F.derivative.aeval (1 : ℤ_[p]) = (m : ℤ_[p]) := by
    simp [F, Polynomial.derivative_X_pow]
  have hmnorm : ‖(m : ℤ_[p])‖ = 1 := by
    rw [PadicInt.norm_def, PadicInt.coe_natCast, Padic.norm_natCast_eq_one_iff]
    exact (Fact.out : p.Prime).coprime_iff_not_dvd.mpr hm
  have hpNorm : ‖(p : ℤ_[p])‖ < 1 := by
    rw [PadicInt.norm_def, PadicInt.coe_natCast]
    exact Padic.norm_p_lt_one
  have hclose : ‖F.aeval (1 : ℤ_[p])‖ < ‖F.derivative.aeval (1 : ℤ_[p])‖ ^ 2 := by
    rw [hf, hd, hmnorm, one_pow, norm_mul, norm_neg, norm_pow]
    exact lt_of_le_of_lt (mul_le_of_le_one_right (norm_nonneg _) (pow_le_one₀ (norm_nonneg _) (PadicInt.norm_le_one _))) hpNorm
  obtain ⟨y, hy, -⟩ := hensels_lemma hclose
  exact ⟨y, sub_eq_zero.mp (by simpa [F] using hy)⟩

private theorem padicInt_value_le_one {p : ℕ} [Fact p.Prime] {C : Type*} [Field C]
    (v : Valuation C ℤᵐ⁰) (f : ℚ_[p] →+* C) (hpv : v (f p) < 1) (x : ℤ_[p]) :
    v (f x) ≤ 1 := by
  let a : ℤ := WithZero.log (v (f p))
  have hpv0 : v (f p) ≠ 0 := (v.ne_zero_iff).2 (by
    simpa only [map_zero] using f.injective.ne
      (Nat.cast_ne_zero.mpr (Fact.out : p.Prime).ne_zero : (p : ℚ_[p]) ≠ 0))
  have ha : a < 0 := (WithZero.log_lt_iff_lt_exp hpv0).mpr (by simpa using hpv)
  -- Choose an exponent larger than the ramification of p and prime to p.
  let m : ℕ := a.natAbs * p + 1
  have hm : ¬ p ∣ m := by
    intro h
    have hmod : m % p = 1 := by
      simp [m, Nat.add_mod, Nat.mod_eq_of_lt (Fact.out : p.Prime).one_lt]
    exact (by decide : (0 : ℕ) ≠ 1) ((Nat.mod_eq_zero_of_dvd h).symm.trans hmod)
  have hmp : a.natAbs < m := by
    exact Nat.lt_succ_of_le (Nat.le_mul_of_pos_right _ (Fact.out : p.Prime).pos)
  by_contra! h
  have hxv0 : v (f x) ≠ 0 := (zero_lt_one.trans h).ne'
  let b : ℤ := WithZero.log (v (f x))
  have hb : 0 < b := (WithZero.lt_log_iff_exp_lt hxv0).mpr (by simpa using h)
  have ha' : -(m : ℤ) < a := by
    have habs : (a.natAbs : ℤ) = -a := by omega
    omega
  have hpx : 1 < v (f p * (f x) ^ m) := by
    rw [Valuation.map_mul, Valuation.map_pow]
    apply WithZero.lt_log_iff_exp_lt (mul_ne_zero hpv0 (pow_ne_zero _ hxv0)) |>.mp
    rw [WithZero.log_mul hpv0 (pow_ne_zero _ hxv0), WithZero.log_pow, nsmul_eq_mul]
    change 0 < a + (m : ℤ) * b
    have hb' : 1 ≤ b := by omega
    have hm0 : (0 : ℤ) ≤ m := by positivity
    nlinarith
  obtain ⟨y, hy⟩ := exists_padicInt_pow_eq_one_add_mul_pow hm x
  have hy' : f y ^ m = 1 + f p * (f x) ^ m := by
    simpa only [RingHom.comp_apply, map_pow, map_add, map_mul, map_one, map_natCast, PadicInt.algebraMap_apply] using
      congrArg (f.comp (algebraMap ℤ_[p] ℚ_[p])) hy
  have hv : v (f y) ^ m = v (f p) * v (f x) ^ m := by
    rw [← Valuation.map_pow, hy', v.map_add_eq_of_lt_right (by simpa using hpx),
      Valuation.map_mul, Valuation.map_pow]
  -- The logarithm would force the exponent to divide the nonzero valuation of p.
  have hvlog := congrArg WithZero.log hv
  rw [WithZero.log_pow, WithZero.log_mul hpv0 (pow_ne_zero _ hxv0), WithZero.log_pow,
    nsmul_eq_mul, nsmul_eq_mul] at hvlog
  have hdvd : (m : ℤ) ∣ a := ⟨WithZero.log (v (f y)) - b, by
    change (m : ℤ) * WithZero.log (v (f y)) = a + (m : ℤ) * b at hvlog
    linarith⟩
  exact ha.ne (Int.eq_zero_of_dvd_of_natAbs_lt_natAbs hdvd (by simpa using hmp))

open scoped NNReal in
private theorem continuous_padicMap_of_valuation {p : ℕ} [Fact p.Prime] {C : Type*} [Field C]
    [Valued C ℤᵐ⁰] [Valuation.RankOne (Valued.v : Valuation C ℤᵐ⁰)]
    (f : ℚ_[p] →+* C) (hpv : (Valued.v : Valuation C ℤᵐ⁰) (f p) < 1) : Continuous f := by
  let v : Valuation C ℤᵐ⁰ := Valued.v
  letI : Valuation.RankOne v := inferInstanceAs (Valuation.RankOne (Valued.v : Valuation C ℤᵐ⁰))
  letI : NormedField C := Valued.toNormedField C ℤᵐ⁰
  have hv (x : C) : ‖x‖ = (Valuation.RankOne.hom v (v.restrict x) : ℝ) := rfl
  have hp : ‖f p‖ < 1 := by
    calc
      _ = (Valuation.RankOne.hom v (v.restrict (f p)) : ℝ) := hv _
      _ < (Valuation.RankOne.hom v 1 : ℝ) := NNReal.coe_lt_coe.mpr
        ((Valuation.RankOne.strictMono v) (v.restrict_lt_one_iff.mpr hpv))
      _ = 1 := by simp
  have hbounded (x : ℤ_[p]) : ‖f x‖ ≤ 1 := by
    calc
      _ = (Valuation.RankOne.hom v (v.restrict (f x)) : ℝ) := hv _
      _ ≤ (Valuation.RankOne.hom v 1 : ℝ) := NNReal.coe_le_coe.mpr
        ((Valuation.RankOne.strictMono v).monotone
          (v.restrict_le_one_iff.mpr (padicInt_value_le_one v f hpv x)))
      _ = 1 := by simp
  apply (uniformContinuous_of_continuousAt_zero f ?_).continuous
  rw [Metric.continuousAt_iff, map_zero f]
  intro ε hε
  obtain ⟨n, hn⟩ := exists_pow_lt_of_lt_one hε hp
  -- The units bound controls smaller balls after multiplication by powers of p.
  let a := (p : ℚ_[p]) ^ n
  have ha0 : a ≠ 0 := pow_ne_zero _ (Nat.cast_ne_zero.mpr (Fact.out : p.Prime).ne_zero)
  have ha : 0 < ‖a‖ := norm_pos_iff.mpr ha0
  refine ⟨‖a‖, ha, ?_⟩
  intro x hx
  rw [dist_zero_right] at hx ⊢
  have hx' : ‖x / a‖ ≤ 1 := by rw [norm_div, div_le_one ha]; exact hx.le
  let z : ℤ_[p] := ⟨x / a, hx'⟩
  have hz : ‖f (x / a)‖ ≤ 1 := hbounded z
  calc
    ‖f x‖ = ‖f (x / a)‖ * ‖f a‖ := by rw [← norm_mul, ← map_mul, div_mul_cancel₀ _ ha0]
    _ ≤ 1 * ‖f a‖ := mul_le_mul_of_nonneg_right hz (norm_nonneg _)
    _ < ε := by simpa [a, map_pow, norm_pow] using hn

/-- The image of the actual completion is the subfield generated over the p-adic base by the
rational image of the number field. This uses density of the number field in its completion. -/
theorem completionImage_eq_padicSpan {K : Type u} [Field K] [NumberField K]
    (d : FixedPadicClosure K p) :
    d.completionImage = padicSpan d.numberFieldEmbedding.fieldRange := by
  letI := d.liesOver
  letI := d.completion.algebra
  letI := d.completion.scalarTower
  letI := d.completion.finiteDimensional
  let D := d.prime.adicCompletion K
  have hp : (Valued.v : Valuation D ℤᵐ⁰) (algebraMap ℚ_[p] D p) < 1 := by
    rw [map_natCast]
    have hnat : ((p : K) : D) = (p : D) := by
      simpa only [HeightOneSpectrum.algebraMap_adicCompletion, Function.comp_apply] using
        (map_natCast (algebraMap K D) p)
    have h : (p : ℤ) ∈ Ideal.span {(p : ℤ)} := Ideal.subset_span rfl
    have hpI : (p : 𝓞 K) ∈ d.prime.asIdeal := by
      simpa using ((Ideal.mem_of_liesOver (P := d.prime.asIdeal)
        (p := Ideal.span {(p : ℤ)}) (p : ℤ)).mp h)
    calc
      (Valued.v : Valuation D ℤᵐ⁰) (p : D) =
          (Valued.v : Valuation D ℤᵐ⁰) ((p : K) : D) :=
        congrArg (Valued.v : Valuation D ℤᵐ⁰) hnat.symm
      _ = d.prime.valuation K (p : K) := d.prime.valuedAdicCompletion_eq_valuation' (p : K)
      _ < 1 := by
        simpa only [map_natCast] using
          (d.prime.valuation_lt_one_iff_mem (K := K) (p : 𝓞 K)).mpr hpI
  have halg : Continuous (algebraMap ℚ_[p] D) :=
    continuous_padicMap_of_valuation (algebraMap ℚ_[p] D) hp
  letI : ContinuousSMul ℚ_[p] D := ⟨by
    have hfst : Continuous (fun z : ℚ_[p] × D => algebraMap ℚ_[p] D z.1) :=
      halg.comp continuous_fst
    simpa only [Algebra.smul_def, Function.comp_def] using continuous_mul.comp (hfst.prodMk continuous_snd)⟩
  let e := d.completion.embedding
  let T := padicSpan d.numberFieldEmbedding.fieldRange
  apply le_antisymm
  · rintro x ⟨y, rfl⟩
    let S := T.comap e
    have hS : IsClosed (S : Set (d.prime.adicCompletion K)) :=
      S.toSubmodule.closed_of_finiteDimensional
    exact (d.prime.denseRange_algebraMap K).induction_on
      (p := fun z => z ∈ S) y hS fun z => by
        change e (algebraMap K (d.prime.adicCompletion K) z) ∈ T
        exact IntermediateField.subset_adjoin ℚ_[p] _ ⟨z, rfl⟩
  · exact IntermediateField.adjoin_le_iff.mpr (by
      rintro _ ⟨x, rfl⟩
      exact ⟨algebraMap K (d.prime.adicCompletion K) x, rfl⟩)

/-- If the rational image of `L` is the compositum of the images of `K₁` and `K₂`, the p-adic
image of its completion is the compositum of their completions. -/
theorem completion_compositum_eq {K₁ K₂ L : Type u}
    [Field K₁] [NumberField K₁] [Field K₂] [NumberField K₂] [Field L] [NumberField L]
    (d₁ : FixedPadicClosure K₁ p) (d₂ : FixedPadicClosure K₂ p) (d : FixedPadicClosure L p)
    (h : d.numberFieldEmbedding.fieldRange =
      d₁.numberFieldEmbedding.fieldRange ⊔ d₂.numberFieldEmbedding.fieldRange) :
    d.completionImage = d₁.completionImage ⊔ d₂.completionImage := by
  rw [completionImage_eq_padicSpan d, completionImage_eq_padicSpan d₁,
    completionImage_eq_padicSpan d₂, h, padicSpan_sup]

end NumberField
