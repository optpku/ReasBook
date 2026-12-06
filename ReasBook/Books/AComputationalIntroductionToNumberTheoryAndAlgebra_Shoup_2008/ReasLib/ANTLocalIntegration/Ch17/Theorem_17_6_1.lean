/-
Authors: Yankun Wang
-/

module

public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch17.Theorem_17_6_1_Eea
public import Mathlib.FieldTheory.RatFunc.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
# Theorem 17.6.1 (source Theorem 17.8, §17.5): rational function reconstruction

Source passage (Shoup, §17.5, "Rational function reconstruction and applications",
Theorem 17.8):

> Let `f, h ∈ F[X]` be polynomials, and let `r*, t*` be non-negative integers, such that
> `deg(h) < deg(f)` and `r* + t* ≤ deg(f)`. Further, let
> `EEA(f, h) = {(r i, s i, t i)}_{i = 0}^{λ + 1}`, and let `j` be the smallest index (among
> `0, …, λ + 1`) such that `deg(r j) < r*`, and set `r' := r j`, `s' := s j`, and `t' := t j`.
> Finally, suppose that there exist polynomials `r, s, t ∈ F[X]` such that `r = f s + h t`,
> `deg(r) < r*`, and `0 ≤ deg(t) ≤ t*`. Then for some non-zero polynomial `q ∈ F[X]`, we have
> `r = r' q`, `s = s' q`, `t = t' q`.

This is the polynomial analogue of the integer theorem `Ch4.Theorem_4_6_2` (source Theorem 4.9).
The table `EEA(f, h) = (r i, s i, t i)` is the project's data owner
`PolynomialReconstruction.PolynomialEEA f h` (`Ch17/Theorem_17_6_1_Eea`), the source's "`j` is the
*smallest* index with `deg(r j) < r*`" is the predicate `PolynomialReconstruction.IsThreshold`,
and the read-off `r' := r j`, `s' := s j`, `t' := t j` is the by-product triple
`PolynomialReconstruction.byProducts R j = (R.r j, R.s j, R.t j)`.

This item states the source's conclusion as one main labeled theorem, plus a companion recovering
the source's prose consequence `s / t = s' / t'` used in the §17.5 applications:

* Theorem 17.6.1 `PolynomialReconstruction.reconstruction` — the common non-zero multiple
  conclusion `r = r' q`, `s = s' q`, `t = t' q`;
* `PolynomialReconstruction.reconstruction_ratio` — the companion field-fraction equality
  `s / t = s' / t'`.

-/

public section

open Polynomial

namespace PolynomialReconstruction

universe u

variable {F : Type u} [Field F]

/-- Theorem 17.6.1 (source Theorem 17.8): rational function reconstruction. Let `R` be the table
`EEA(f, h)` for `f, h ∈ F[X]` with `deg(h) < deg(f)`, let `r*, t*` be non-negative integers with
`r* + t* ≤ deg(f)`, and let `j` be the source's smallest index with `deg(r j) < r*`
(`IsThreshold F R rStar j`). If the competing `r, s, t ∈ F[X]` satisfy `r = f * s + h * t`, the
strict degree bound `deg(r) < r*`, and `0 ≤ deg(t) ≤ t*` (the non-negativity `0 ≤ deg(t)` is
`t ≠ 0`), then `(r, s, t)` is a common non-zero polynomial multiple `q` of the by-product
`(r j, s j, t j) = byProducts R j`, i.e. `r = r' q`, `s = s' q`, `t = t' q`. The size hypothesis
`r* + t* ≤ deg(f)` is the source's `(rStar + tStar : ℕ) ≤ f.natDegree`; the thresholds `r*, t*`
are compared with `Polynomial.degree` through the `WithBot ℕ` coercion, matching the source's
`deg` comparisons. -/
theorem reconstruction (R : PolynomialEEA F) {rStar tStar : ℕ} {r s t : F[X]} {j : ℕ}
    (hsum : rStar + tStar ≤ R.f.natDegree) (hj : IsThreshold F R rStar j)
    (hbez : r = R.f * s + R.h * t) (hr : r.degree < (rStar : WithBot ℕ))
    (ht0 : (0 : WithBot ℕ) ≤ t.degree) (ht : t.degree ≤ (tStar : WithBot ℕ)) :
    ∃ q : F[X], q ≠ 0 ∧ r = R.r j * q ∧ s = R.s j * q ∧ t = R.t j * q :=
  by
    classical
    obtain ⟨at_threshold, first⟩ := (isThreshold_iff F R rStar j).mp hj
    have hf : R.f ≠ 0 := by
      intro he
      simpa [he] using R.hdeg
    have hfdeg : R.f.degree = (R.f.natDegree : WithBot ℕ) := degree_eq_natDegree hf
    have hprec (i : ℕ) (hi : i < j) : (rStar : WithBot ℕ) ≤ (R.r i).degree := by
      exact le_of_not_gt fun bad => (Nat.not_le_of_lt hi) (first _ bad)
    have hj1 : 1 ≤ j := by
      by_contra! hzero
      interval_cases j
      rw [R.r_zero,hfdeg] at at_threshold
      have bad : R.f.natDegree < rStar := by exact_mod_cast at_threshold
      omega
    obtain ⟨qs, htrace, hs, htcol⟩ := R.trace
    have hjl : j ≤ R.len+1 := by
      apply first
      rw [htrace.2.2.2.1, degree_zero]
      exact WithBot.bot_lt_coe _
    obtain ⟨_, _, _, det, _, degT, _, _, _⟩ :=
      ANTLocal.Ch17.extended_euclidean_trace_properties R.f R.h hf R.hdeg.le R.len R.r qs htrace
    have balance := degT j hj1 hjl
    rw [← htcol] at balance
    have htj : R.t j ≠ 0 := by
      intro hz
      simp [hz,hfdeg] at balance
    have hprev : R.r (j-1) ≠ 0 := by
      intro hz
      have h := hprec (j-1) (by omega)
      simp [hz] at h
    have bNat : (R.t j).natDegree + (R.r (j-1)).natDegree = R.f.natDegree := by
      rw [degree_eq_natDegree htj,degree_eq_natDegree hprev,hfdeg, ← Nat.cast_add] at balance
      exact WithBot.coe_injective balance
    have prevNat : rStar ≤ (R.r (j-1)).natDegree := by
      have h := hprec (j-1) (by omega)
      rw [degree_eq_natDegree hprev] at h
      exact_mod_cast h
    have htne : t ≠ 0 := by
      intro hz
      simpa [hz] using ht0
    have tNat : t.natDegree ≤ tStar := by
      rw [degree_eq_natDegree htne] at ht
      exact_mod_cast ht
    have small (u v : F[X]) (hu : u.degree < (rStar : WithBot ℕ))
        (hvu : rStar + v.natDegree ≤ R.f.natDegree) :
        (u*v).degree < R.f.degree := by
      by_cases hm : u*v=0
      · simp [hm, hfdeg]
      have hune : u ≠ 0 := left_ne_zero_of_mul hm
      have huN : u.natDegree < rStar := by
        rw [degree_eq_natDegree hune] at hu
        exact_mod_cast hu
      rw [degree_eq_natDegree hm, hfdeg]
      have bound : (u*v).natDegree < R.f.natDegree :=
        natDegree_mul_le.trans_lt (by omega)
      exact_mod_cast bound
    have sts : (r * R.t j).degree < R.f.degree := small _ _ hr (by omega)
    have stt : (R.r j * t).degree < R.f.degree := small _ _ at_threshold (by omega)
    have hsub : (r * R.t j - R.r j * t).degree < R.f.degree :=
      (degree_sub_le _ _).trans_lt (max_lt sts stt)
    have ident : r * R.t j - R.r j * t = R.f * (s * R.t j - R.s j * t) := by
      rw [hbez, ← R.bezout j]
      ring
    have cross : s * R.t j = R.s j * t := by
      apply sub_eq_zero.mp
      by_contra hne
      have hprod : R.f * (s * R.t j - R.s j * t) ≠ 0 := mul_ne_zero hf hne
      have hle := degree_le_of_dvd (dvd_mul_right R.f (s * R.t j - R.s j * t)) hprod
      rw [ident] at hsub
      exact (not_lt_of_ge hle) hsub
    have wit := det (j-1) (by omega)
    rw [← hs, ← htcol, show j-1+1=j by omega] at wit
    have unit : IsUnit ((-1:F[X])^(j-1)) := isUnit_neg_one.pow _
    obtain ⟨u, hu⟩ := unit
    have cop : IsCoprime (R.s j) (R.t j) := by
      refine ⟨-(↑u⁻¹ : F[X]) * R.t (j-1), (↑u⁻¹ : F[X]) * R.s (j-1), ?_⟩
      calc
        _ = (↑u⁻¹ : F[X]) * (R.s (j-1) * R.t j - R.t (j-1) * R.s j) := by ring
        _ = 1 := by rw [wit, ← hu, Units.inv_mul]
    have tdvd : R.t j ∣ t := cop.symm.dvd_of_dvd_mul_left (cross ▸ dvd_mul_left (R.t j) s)
    obtain ⟨q, hq⟩ := tdvd
    have hqn : q ≠ 0 := by
      intro hz
      exact htne (by simp [hq, hz])
    have hsq : s = R.s j * q := by
      apply mul_right_cancel₀ htj
      rw [cross,hq]
      ring
    refine ⟨q,hqn,?_,hsq,hq⟩
    rw [hbez,hsq,hq,←R.bezout j]
    ring

/-- Theorem 17.6.1, source prose form: under the hypotheses of `reconstruction` with `t ≠ 0`, the
competing rational function agrees with the by-product rational function, `s / t = s' / t'`, where
`s' = s j` and `t' = t j`. This is the fractional consequence the §17.5.1 and §17.5.2 applications
of the source read off Theorem 17.8, recovered from `reconstruction` as an equality of field
fractions. -/
theorem reconstruction_ratio (R : PolynomialEEA F) {rStar tStar : ℕ} {r s t : F[X]} {j : ℕ}
    (hsum : rStar + tStar ≤ R.f.natDegree) (hj : IsThreshold F R rStar j)
    (hbez : r = R.f * s + R.h * t) (hr : r.degree < (rStar : WithBot ℕ))
    (ht0 : (0 : WithBot ℕ) ≤ t.degree) (ht : t.degree ≤ (tStar : WithBot ℕ)) (ht_ne : t ≠ 0) :
    s / t = R.s j / R.t j :=
  by
    obtain ⟨q, hqn, _, hs, htq⟩ := reconstruction R hsum hj hbez hr ht0 ht
    have hb : R.t j ≠ 0 := by
      intro hz
      exact ht_ne (by simp [htq, hz])
    let a := R.s j
    let b := R.t j
    let lc := (b*q).leadingCoeff
    have hl : lc ≠ 0 := leadingCoeff_ne_zero.mpr (mul_ne_zero hb hqn)
    have hun : C lc⁻¹ * C lc = (1:F[X]) := by rw [← map_mul, inv_mul_cancel₀ hl, map_one]
    have mo : ((b*q) * C lc⁻¹).Monic := monic_mul_leadingCoeff_inv (mul_ne_zero hb hqn)
    have divEq : (a*q) /ₘ ((b*q)*C lc⁻¹) = (a/b)*C lc := by
      apply (div_modByMonic_unique _ ((a%b)*q) mo ⟨?_, ?_⟩).1
      · calc
          _ = ((a%b) + b*(a/b)) * q := by
            calc
              _ = (a%b)*q + (b*(a/b)*q) * (C lc⁻¹ * C lc) := by ring
              _ = _ := by rw [hun, mul_one]; ring
          _ = _ := by rw [EuclideanDomain.mod_add_div]
      · rw [degree_mul, degree_mul, degree_mul, degree_C (inv_ne_zero hl), add_zero]
        exact WithBot.add_lt_add_right (degree_ne_bot.mpr hqn) (degree_mod_lt a hb)
    rw [hs,htq]
    change (a*q)/(b*q) = a/b
    rw [div_def, divEq]
    change C lc⁻¹ * ((a/b) * C lc) = a/b
    rw [mul_left_comm, hun, mul_one]

/-- The source ratios are equal in the rational function field. -/
theorem reconstruction_ratFunc_ratio (R : PolynomialEEA F)
    {rStar tStar : ℕ} {r s t : F[X]} {j : ℕ}
    (hsum : rStar + tStar ≤ R.f.natDegree) (hj : IsThreshold F R rStar j)
    (hbez : r = R.f*s+R.h*t) (hr : r.degree < (rStar : WithBot ℕ))
    (ht0 : (0 : WithBot ℕ) ≤ t.degree) (ht : t.degree ≤ (tStar : WithBot ℕ)) :
    algebraMap F[X] (RatFunc F) s / algebraMap F[X] (RatFunc F) t =
      algebraMap F[X] (RatFunc F) (R.s j) / algebraMap F[X] (RatFunc F) (R.t j) := by
  obtain ⟨q, hq, _, hs, htq⟩ := reconstruction R hsum hj hbez hr ht0 ht
  rw [hs, htq, map_mul, map_mul]
  exact mul_div_mul_right _ _ (RatFunc.algebraMap_ne_zero hq)

end PolynomialReconstruction

-- Canonical anchors underlying the source's Theorem 17.4 setup but not restated by Theorem 17.8:
-- the polynomial degree vocabulary of the source's `deg`, the field-division step of the extended
-- Euclidean algorithm, and the Bézout/gcd facts it relies on.
#check @Polynomial.degree
#check @Polynomial.natDegree
#check @Polynomial.modByMonic
#check @EuclideanDomain.gcd_eq_gcd_ab
#check @IsCoprime

end
