/-
Copyright (c) 2022 Xavier Roblot. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xavier Roblot, Yankun Wang

Adapted in part from Mathlib.NumberTheory.NumberField.CanonicalEmbedding.ConvexBody (mathlib v4.32.0).
The Number Fields development and adaptations are by Yankun Wang.
-/
module

public import Mathlib.NumberTheory.NumberField.ProductFormula
public import Mathlib.NumberTheory.NumberField.Discriminant.Basic
import Mathlib.NumberTheory.NumberField.CanonicalEmbedding.ConvexBody
import Mathlib.RingTheory.DedekindDomain.Factorization

/-! # Proposition 20.18 · Keune, *Number Fields* -/

@[expose] public section

open scoped NumberField nonZeroDivisors BigOperators ENNReal NNReal
open IsDedekindDomain

noncomputable section

universe u

namespace NumberField

variable (K : Type u) [Field K] [NumberField K]

open FractionalIdeal InfinitePlace mixedEmbedding MeasureTheory ZSpan Real Submodule Module Metric

private theorem finitePlace_eq_zpow_count_int (v : FinitePlace K) (x : 𝓞 K) (hx : x ≠ 0) :
    v (x : K) = (v.maximalIdeal.asIdeal.absNorm : ℝ) ^
      (-count K v.maximalIdeal (spanSingleton (𝓞 K)⁰ (x : K))) := by
  classical
  have hn : Ideal.span {x} ≠ (0 : Ideal (𝓞 K)) := mt Submodule.span_singleton_eq_bot.mp hx
  have hc : count K v.maximalIdeal (spanSingleton (𝓞 K)⁰ (x : K)) =
      (multiplicity v.maximalIdeal.asIdeal (Ideal.span {x}) : ℤ) := by
    rw [← FractionalIdeal.coeIdeal_span_singleton, count_coe K _ hn]
    congr 1
    rw [← IsDedekindDomain.HeightOneSpectrum.count_normalizedFactors_eq_multiplicity hn v.maximalIdeal,
      Associates.factors_mk _ hn, Associates.count_some v.maximalIdeal.associates_irreducible,
      ← Multiset.count_map_eq_count' _ _ Subtype.val_injective, Associates.map_subtype_coe_factors',
      ← Multiset.count_map_eq_count' _ _ (Associates.mk_injective (M := Ideal (𝓞 K)))]
    rw [UniqueFactorizationMonoid.factors_eq_normalizedFactors]
  rw [hc, zpow_neg, zpow_natCast]
  exact (mul_eq_one_iff_eq_inv₀ (pow_ne_zero _ (by exact_mod_cast (zero_lt_one.trans (NumberField.HeightOneSpectrum.one_lt_absNorm v.maximalIdeal)).ne'))).mp (v.apply_mul_absNorm_pow_eq_one hx)

private theorem finitePlace_eq_zpow_count (v : FinitePlace K) (a : K) (ha : a ≠ 0) :
    v a = (v.maximalIdeal.asIdeal.absNorm : ℝ) ^
      (-count K v.maximalIdeal (spanSingleton (𝓞 K)⁰ a)) := by
  classical
  obtain ⟨d, ⟨r, hr⟩⟩ := IsLocalization.exists_integer_multiple (𝓞 K)⁰ a
  have hd : ((d : 𝓞 K) : K) ≠ 0 := by exact_mod_cast nonZeroDivisors.coe_ne_zero d
  have hr' : (r : K) = (d : 𝓞 K) • a := hr
  rw [Algebra.smul_def] at hr'
  have hr0 : r ≠ 0 := by
    intro hz
    subst r
    exact mul_ne_zero hd ha (by simpa using hr'.symm)
  have ha' : a = (r : K) / ((d : 𝓞 K) : K) := by
    rw [eq_div_iff hd, hr', mul_comm]
  rw [ha', map_div₀, finitePlace_eq_zpow_count_int K v r hr0,
    finitePlace_eq_zpow_count_int K v (d : 𝓞 K) (nonZeroDivisors.coe_ne_zero d),
    ← spanSingleton_div_spanSingleton, div_eq_mul_inv (spanSingleton (𝓞 K)⁰ (r : K))
      (spanSingleton (𝓞 K)⁰ ((d : 𝓞 K) : K)), count_mul K v.maximalIdeal
      (spanSingleton_ne_zero_iff.mpr (by exact_mod_cast hr0 : (r : K) ≠ 0))
      (inv_ne_zero (spanSingleton_ne_zero_iff.mpr hd)), count_inv]
  have hbase : (v.maximalIdeal.asIdeal.absNorm : ℝ) ≠ 0 := by
    exact_mod_cast (ne_of_gt (zero_lt_one.trans (NumberField.HeightOneSpectrum.one_lt_absNorm v.maximalIdeal)))
  rw [← zpow_sub₀ hbase]
  congr 1
  ring

/-- Minkowski's bound in local coordinates. At the finite places the
bounds must be attainable absolute values. Rounding an arbitrary positive
bound down to the local value group can decrease the product. -/
theorem exists_nonzero_le_place_bounds
    (cArch : InfinitePlace K → ℝ) (cf : FinitePlace K → ℝ)
    (hArch : ∀ w, 0 < cArch w) (hf : ∀ p, ∃ x : Kˣ, p (x : K) = cf p)
    (hs : {p | cf p ≠ 1}.Finite)
    (hprod : (2 / Real.pi) ^ InfinitePlace.nrComplexPlaces K * Real.sqrt |(discr K : ℝ)| ≤
      (∏ w, cArch w) * ∏ᶠ p, cf p) :
    ∃ x : Kˣ,
      (∀ w : InfinitePlace K, w (x : K) ^ w.mult ≤ cArch w) ∧
      ∀ p : FinitePlace K, p (x : K) ≤ cf p := by
  classical
  choose a ha using hf
  let e := FinitePlace.equivHeightOneSpectrum (K := K)
  let k (q : HeightOneSpectrum (𝓞 K)) : ℤ :=
    count K q (spanSingleton (𝓞 K)⁰ ((a (e.symm q) : Kˣ) : K))
  have hval (v : FinitePlace K) : cf v = (v.maximalIdeal.asIdeal.absNorm : ℝ) ^ (-k (e v)) := by
    rw [← ha v, finitePlace_eq_zpow_count K v _ (a v).ne_zero]
    simp only [k, Equiv.symm_apply_apply]
    rfl
  have hcpos (v : FinitePlace K) : 0 < cf v := by
    rw [hval]
    exact zpow_pos (by exact_mod_cast (zero_lt_one.trans (NumberField.HeightOneSpectrum.one_lt_absNorm v.maximalIdeal))) _
  have hk0 (v : FinitePlace K) (h : cf v = 1) : k (e v) = 0 := by
    have h' := (zpow_eq_one_iff_right₀ (Nat.cast_nonneg' _)
      (by exact_mod_cast (ne_of_gt (NumberField.HeightOneSpectrum.one_lt_absNorm v.maximalIdeal)))).mp ((hval v).symm.trans h)
    omega
  let S : Finset (HeightOneSpectrum (𝓞 K)) := hs.toFinset.map e.toEmbedding
  have hS (q : HeightOneSpectrum (𝓞 K)) (hq : q ∉ S) : k q = 0 := by
    have h' : cf (e.symm q) = 1 := by
      by_contra h
      exact hq (Finset.mem_map.mpr ⟨e.symm q, hs.mem_toFinset.mpr h, e.apply_symm_apply _⟩)
    simpa using hk0 (e.symm q) h'
  let J : FractionalIdeal (𝓞 K)⁰ K := ∏ q ∈ S, (q.asIdeal : FractionalIdeal (𝓞 K)⁰ K) ^ k q
  have hJ0 : J ≠ 0 := Finset.prod_ne_zero_iff.mpr fun q _ ↦ zpow_ne_zero _ (coeIdeal_ne_zero.mpr q.ne_bot)
  let I := Units.mk0 J hJ0
  have hfin : ∀ᶠ q in Filter.cofinite, k q = 0 := by
    exact S.eventually_cofinite_notMem.mono hS
  have hJcnt (q : HeightOneSpectrum (𝓞 K)) : count K q J = k q := by
    have h := count_finprod K q k hfin
    rw [finprod_eq_finsetProd_of_mulSupport_subset (fun r : HeightOneSpectrum (𝓞 K) ↦ (r.asIdeal : FractionalIdeal (𝓞 K)⁰ K) ^ k r) (s := S) (by
      intro r hr
      by_contra hno
      exact hr (by simp [hS r hno]))] at h
    exact h
  have hNorm : (FractionalIdeal.absNorm J : ℝ) = (∏ᶠ v, cf v)⁻¹ := by
    unfold J
    rw [map_prod, Rat.cast_prod]
    simp only [map_zpow₀, coeIdeal_absNorm, Rat.cast_zpow, Rat.cast_natCast]
    rw [finprod_eq_finsetProd_of_mulSupport_subset cf (s := hs.toFinset) (by exact fun v hv ↦ hs.mem_toFinset.mpr hv),
      ← Finset.prod_inv_distrib]
    dsimp [S]
    rw [Finset.prod_map]
    apply Finset.prod_congr rfl
    intro v _
    rw [hval v, ← zpow_neg, neg_neg]
    rfl
  let c (w : InfinitePlace K) : ℝ≥0 := ⟨(cArch w) ^ ((w.mult : ℝ)⁻¹), Real.rpow_nonneg (hArch w).le _⟩
  have hcpow (w : InfinitePlace K) : (c w : ℝ) ^ w.mult = cArch w := by
    have hm : (w.mult : ℝ) ≠ 0 := by exact_mod_cast (mult_ne_zero (w := w))
    change ((cArch w) ^ ((w.mult : ℝ)⁻¹)) ^ w.mult = cArch w
    rw [← Real.rpow_natCast, ← Real.rpow_mul (hArch w).le, inv_mul_cancel₀ hm, Real.rpow_one]
  let C : Set (mixedSpace K) :=
    (Set.univ.pi (fun w : {w : InfinitePlace K // IsReal w} ↦ closedBall (0 : ℝ) (c w))) ×ˢ
      (Set.univ.pi (fun w : {w : InfinitePlace K // IsComplex w} ↦ closedBall (0 : ℂ) (c w)))
  have hCompact : IsCompact C :=
    (isCompact_univ_pi fun _ ↦ isCompact_closedBall _ _).prod (isCompact_univ_pi fun _ ↦ isCompact_closedBall _ _)
  have hConvex : Convex ℝ C :=
    Convex.prod (convex_pi fun _ _ ↦ convex_closedBall _ _) (convex_pi fun _ _ ↦ convex_closedBall _ _)
  have hNeg (x : mixedSpace K) (hx : x ∈ C) : -x ∈ C := by
    simp only [C, Set.mem_prod, Prod.fst_neg, Prod.snd_neg, Set.mem_pi, Set.mem_univ, Pi.neg_apply,
      mem_closedBall_zero_iff, norm_neg, forall_true_left] at hx ⊢
    exact hx
  have hSub : convexBodyLT K c ⊆ C := by
    intro x hx
    simp only [convexBodyLT, C, Set.mem_prod, Set.mem_pi, Set.mem_univ, forall_true_left] at hx ⊢
    exact ⟨fun w ↦ ball_subset_closedBall (hx.1 w), fun w ↦ ball_subset_closedBall (hx.2 w)⟩
  have hVol : (volume (convexBodyLT K c)).toReal =
      (2 : ℝ)^nrRealPlaces K * Real.pi ^ nrComplexPlaces K * ∏ w, cArch w := by
    rw [convexBodyLT_volume, ENNReal.toReal_mul]
    simp only [convexBodyLTFactor, ENNReal.coe_toReal, NNReal.coe_mul, NNReal.coe_pow,
      NNReal.coe_ofNat, NNReal.coe_prod, hcpow]
    rfl
  have hBound : (minkowskiBound K I).toReal =
      (FractionalIdeal.absNorm J : ℝ) * (2 : ℝ) ^ (nrRealPlaces K + nrComplexPlaces K) * Real.sqrt |(discr K : ℝ)| := by
    rw [minkowskiBound, volume_fundamentalDomain_fractionalIdealLatticeBasis,
      volume_fundamentalDomain_latticeBasis, ENNReal.toReal_mul, ENNReal.toReal_mul,
      ENNReal.toReal_mul, ENNReal.toReal_pow, ENNReal.toReal_pow, ENNReal.toReal_inv,
      ENNReal.toReal_ofNat, ENNReal.coe_toReal, Real.coe_sqrt, coe_nnnorm, Int.norm_eq_abs,
      ENNReal.toReal_ofReal (Rat.cast_nonneg.mpr (FractionalIdeal.absNorm_nonneg I.val)),
      mixedEmbedding.finrank, ← card_add_two_mul_card_eq_rank]
    have h2pow : (2 : ℝ) ^ (nrRealPlaces K + 2 * nrComplexPlaces K) =
        2 ^ (nrRealPlaces K + nrComplexPlaces K) * 2 ^ nrComplexPlaces K := by
      rw [← pow_add]; congr 1; omega
    rw [h2pow, inv_pow]
    have h2 : (2 : ℝ) ^ nrComplexPlaces K ≠ 0 := pow_ne_zero _ (by norm_num)
    field_simp
    change (FractionalIdeal.absNorm J : ℝ) * _ = _
    ring
  have hpfinpos : 0 < ∏ᶠ v, cf v := by
    rw [finprod_eq_finsetProd_of_mulSupport_subset cf (s := hs.toFinset) (by exact fun v hv ↦ hs.mem_toFinset.mpr hv)]
    exact Finset.prod_pos fun v _ ↦ hcpos v
  have hineq : minkowskiBound K I ≤ volume (convexBodyLT K c) := by
    apply (ENNReal.toReal_le_toReal (ne_of_lt (minkowskiBound_lt_top K I)) (by
      rw [convexBodyLT_volume]
      exact ENNReal.mul_ne_top ENNReal.coe_ne_top ENNReal.coe_ne_top)).mp
    rw [hBound, hNorm, hVol]
    rw [div_pow] at hprod
    have hpi : 0 < Real.pi ^ nrComplexPlaces K := pow_pos Real.pi_pos _
    have h : (2 : ℝ) ^ nrComplexPlaces K * Real.sqrt |(discr K : ℝ)| ≤
        ((∏ w, cArch w) * ∏ᶠ v, cf v) * Real.pi ^ nrComplexPlaces K :=
      (div_le_iff₀ hpi).mp (by simpa [div_mul_eq_mul_div] using hprod)
    apply (mul_le_mul_iff_right₀ hpfinpos).mp
    calc
      _ = (2:ℝ)^nrRealPlaces K * ((2:ℝ)^nrComplexPlaces K * Real.sqrt |(discr K : ℝ)|) := by
        rw [pow_add]; field_simp
      _ ≤ (2:ℝ)^nrRealPlaces K * (((∏ w, cArch w) * ∏ᶠ v, cf v) * Real.pi^nrComplexPlaces K) :=
        mul_le_mul_of_nonneg_left h (by positivity)
      _ = _ := by ring
  have hfund := ZSpan.isAddFundamentalDomain' (fractionalIdealLatticeBasis K I) volume
  have : Countable (span ℤ (Set.range (fractionalIdealLatticeBasis K I))).toAddSubgroup := by
    change Countable (span ℤ (Set.range (fractionalIdealLatticeBasis K I)))
    infer_instance
  obtain ⟨⟨x, hx⟩, h_nz, h_mem⟩ := exists_ne_zero_mem_lattice_of_measure_mul_two_pow_le_measure
    hfund hNeg hConvex hCompact (hineq.trans (measure_mono hSub))
  rw [mem_toAddSubgroup, mem_span_fractionalIdealLatticeBasis] at hx
  obtain ⟨z, hz, rfl⟩ := hx
  have hz0 : z ≠ 0 := by simpa using h_nz
  have harch : ∀ w : InfinitePlace K, w z ≤ c w := by
    simpa only [C, mixedEmbedding, RingHom.prod_apply, Set.mem_prod, Set.mem_pi, Set.mem_univ,
      forall_true_left, mem_closedBall_zero_iff, RingHom.pi_apply, ← Complex.norm_real,
      embedding_of_isReal_apply, Subtype.forall, ← forall₂_or_left, ← not_isReal_iff_isComplex, em,
      forall_true_left, norm_embedding_eq] using h_mem
  refine ⟨Units.mk0 z hz0, ?_, ?_⟩
  · intro w
    change w z ^ w.mult ≤ cArch w
    rw [← hcpow w]
    gcongr
    exact harch w
  · intro v
    have hle : spanSingleton (𝓞 K)⁰ z ≤ J := spanSingleton_le_iff_mem.mpr hz
    have hcnt := count_mono K v.maximalIdeal (spanSingleton_ne_zero_iff.mpr hz0) hle
    rw [hJcnt] at hcnt
    change v z ≤ cf v
    rw [finitePlace_eq_zpow_count K v z hz0, hval v]
    exact zpow_le_zpow_right₀ (by exact_mod_cast (NumberField.HeightOneSpectrum.one_lt_absNorm v.maximalIdeal).le) (by simpa [e] using neg_le_neg hcnt)

end NumberField
