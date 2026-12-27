/-
Copyright (c) 2026 Yankun Wang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yankun Wang
-/
module

public import NumberFields_Keune_2023.Ch10.Definition_10_18
public import Mathlib.Analysis.Normed.Field.Ultra
public import Mathlib.RingTheory.Valuation.LocalSubring
public import Mathlib.NumberTheory.NumberField.Completion.FinitePlace

/-! # Proposition 10.11 · Keune, *Number Fields* -/

@[expose] public section

universe u

namespace AbsoluteValue

variable {K : Type u} [Field K] [NumberField K]

open IsDedekindDomain NumberField
open scoped NumberField NNReal nonZeroDivisors

theorem exists_isEquiv_adicAbv_of_isNonarchimedean {v : AbsoluteValue K ℝ}
    (hv : v.IsNonarchimedean) :
    ∃ 𝔭 : IsDedekindDomain.HeightOneSpectrum (RingOfIntegers K),
      v.IsEquiv (𝔭.adicAbv (HeightOneSpectrum.one_lt_absNorm_nnreal 𝔭)) := by
  letI : IsUltrametricDist (WithAbs v) :=
    IsUltrametricDist.isUltrametricDist_of_forall_norm_natCast_le_one fun n => by
      rw [WithAbs.norm_eq_apply_ofAbs]
      change v (((WithAbs.equiv v) (n : WithAbs v))) ≤ 1
      rw [map_natCast]
      exact_mod_cast hv.2 (n : ℤ)
  have hna (x y : K) : v (x + y) ≤ max (v x) (v y) := by
    simpa only [WithAbs.norm_eq_apply_ofAbs, WithAbs.ofAbs_add, WithAbs.equiv_symm_apply, WithAbs.ofAbs_toAbs] using
      (IsUltrametricDist.isNonarchimedean_norm (R := WithAbs v)
        ((WithAbs.equiv v).symm x) ((WithAbs.equiv v).symm y))
  let w : Valuation K ℝ≥0 :=
    { toFun := fun x => ⟨v x, v.nonneg x⟩
      map_zero' := NNReal.eq (map_zero v)
      map_one' := NNReal.eq (map_one v)
      map_mul' := fun x y => NNReal.eq (map_mul v x y)
      map_add_le_max' := hna }
  have hw (x : K) : (w x : ℝ) = v x := rfl
  let S := w.valuationSubring
  have hS (x : K) : x ∈ S ↔ v x ≤ 1 := Iff.rfl
  have hi (a : 𝓞 K) : (a : K) ∈ S := by
    apply (Valuation.integer.integers w).isIntegral_iff_v_le_one.mp
    exact a.isIntegral_coe.tower_top
  let j : 𝓞 K →+* S :=
    { toFun := fun a => ⟨a, hi a⟩
      map_zero' := Subtype.ext rfl
      map_one' := Subtype.ext rfl
      map_add' := fun _ _ => Subtype.ext rfl
      map_mul' := fun _ _ => Subtype.ext rfl }
  let m := (IsLocalRing.maximalIdeal S).comap j
  have hm (a : 𝓞 K) : a ∈ m ↔ v (a : K) < 1 := by
    change j a ∈ IsLocalRing.maximalIdeal S ↔ _
    rw [Valuation.mem_maximalIdeal_iff]
    rfl
  have hm0 : m ≠ ⊥ := by
    intro he
    have hunit (a : 𝓞 K) (ha : a ≠ 0) : v (a : K) = 1 := by
      apply le_antisymm ((hS _).mp (hi a))
      apply le_of_not_gt
      rw [← hm, he, Ideal.mem_bot]
      exact ha
    obtain ⟨x, hx0, hx⟩ := hv.1
    obtain ⟨⟨a, b⟩, hfrac⟩ := IsLocalization.surj (nonZeroDivisors (𝓞 K)) x
    change x * (b.1 : K) = (a : K) at hfrac
    have hb : b.1 ≠ 0 := nonZeroDivisors.ne_zero b.2
    have ha : a ≠ 0 := by
      intro ha
      have hab := mul_ne_zero hx0 (RingOfIntegers.coe_ne_zero_iff.mpr hb)
      exact hab (by simpa [ha] using hfrac)
    apply_fun v at hfrac
    rw [map_mul, hunit _ hb, hunit _ ha, mul_one] at hfrac
    exact hx hfrac
  letI : m.IsPrime := Ideal.comap_isPrime j (IsLocalRing.maximalIdeal S)
  let q : HeightOneSpectrum (𝓞 K) := ⟨m, inferInstance, hm0⟩
  have hS_ne_top : S ≠ ⊤ := by
    intro he
    obtain ⟨x, hx0, hx⟩ := hv.1
    have h (y : K) : v y ≤ 1 := (hS _).mp (he ▸ ValuationSubring.mem_top _)
    have h' := h x⁻¹
    rw [map_inv₀, inv_le_one₀ (v.pos hx0)] at h'
    exact hx (le_antisymm (h x) h')
  have hle : q.valuationSubringAtPrime K ≤ S := by
    intro x hx
    rw [q.valuationSubringAtPrime_eq_valuationSubring] at hx
    obtain ⟨a, ⟨b, hb⟩, hx'⟩ := q.exists_primeCompl_mul_eq_of_integer x hx
    have hmb : b ∉ m := hb
    have hb' : v (b : K) = 1 := le_antisymm ((hS _).mp (hi b))
      (le_of_not_gt (fun h => hmb ((hm b).mpr h)))
    change x * (b : K) = (a : K) at hx'
    apply_fun v at hx'
    rw [map_mul, hb', mul_one] at hx'
    exact (hS _).mpr (hx'.trans_le ((hS _).mp (hi a)))
  have hsub : (q.valuation K).valuationSubring = S :=
    (q.valuationSubringAtPrime_eq_valuationSubring).symm.trans
      (ValuationSubring.eq_of_le_of_ne_top _ hle hS_ne_top)
  have he := (Valuation.isEquiv_iff_valuationSubring _ _).mpr hsub
  refine ⟨q, (isEquiv_iff_lt_one_iff).mpr fun x => ?_⟩
  change w x < 1 ↔ (↑(WithZeroMulInt.toNNReal (NumberField.HeightOneSpectrum.absNorm_ne_zero q) (q.valuation K x)) : ℝ) < 1
  rw [NNReal.coe_lt_one, WithZeroMulInt.toNNReal_lt_one_iff (NumberField.HeightOneSpectrum.one_lt_absNorm_nnreal q)]
  exact (Valuation.isEquiv_iff_val_lt_one.mp he).symm

theorem exists_isEquiv_of_isNonarchimedean {v : AbsoluteValue K ℝ} (hv : v.IsNonarchimedean) :
    ∃ w : FinitePlace K, v.IsEquiv w.val := by
  obtain ⟨q, hq⟩ := exists_isEquiv_adicAbv_of_isNonarchimedean hv
  refine ⟨FinitePlace.equivHeightOneSpectrum.symm q, ?_⟩
  convert hq using 1
  ext x
  exact (FinitePlace.equivHeightOneSpectrum_symm_apply q x).trans (FinitePlace.norm_embedding q x)

end AbsoluteValue
