/-
Copyright (c) 2026 Yankun Wang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yankun Wang
-/
module

public import NumberFields_Keune_2023.Ch8.Corollary_8_98_DirichletDensity
public import Mathlib.Topology.Order.Basic
public import Mathlib.NumberTheory.NumberField.DedekindZeta
public import Mathlib.NumberTheory.LSeries.SumCoeff
public import Mathlib.Topology.Algebra.InfiniteSum.Real

/-! # Proposition 8.27 · Keune, *Number Fields* -/

@[expose] public section

noncomputable section

open Filter Finset Asymptotics
open scoped NumberField Topology Asymptotics

universe u

namespace NumberField

theorem summable_inverse_absNorm_rpow (K : Type*) [Field K] [NumberField K] {s : ℝ}
    (hs : 1 < s) :
    Summable fun I : Ideal (𝓞 K) => (Ideal.absNorm I : ℝ) ^ (-s) := by
  classical
  let a (n : ℕ) : ℝ := Nat.card {I : Ideal (𝓞 K) // Ideal.absNorm I = n}
  have ha (n : ℕ) : 0 ≤ a n := Nat.cast_nonneg _
  have hlim : Tendsto (fun n : ℕ => (∑ k ∈ Icc 1 n, a k) / (n : ℝ)) atTop
      (𝓝 (dedekindZeta_residue K)) := by
    refine ((Ideal.tendsto_norm_le_div_atTop₀ K).comp tendsto_natCast_atTop_atTop).congr fun n => ?_
    simp only [a, Function.comp_apply, Nat.cast_le, ← Nat.cast_sum]
    congr
    rw [← add_left_inj 1, ← Ideal.card_norm_le_eq_card_norm_le_add_one,
      show Finset.Icc 1 n = Finset.Ioc 0 n from Finset.Icc_succ_left_eq_Ioc _ _,
      show 1 = Nat.card {I : Ideal (𝓞 K) // Ideal.absNorm I = 0} by
        simp [Ideal.absNorm_eq_zero_iff],
      Finset.sum_Ioc_add_eq_sum_Icc (n.zero_le),
      ← Finset.card_preimage_eq_sum_card_image_eq (fun k _ => Ideal.finite_setOf_absNorm_eq k)]
    simp [Set.coe_eq_subtype]
  have hO : (fun n : ℕ => ∑ k ∈ Icc 1 n, a k) =O[atTop] (fun n => (n : ℝ) ^ (1 : ℝ)) := by
    simp only [Real.rpow_one]
    apply isBigO_of_div_tendsto_nhds _ _ hlim
    filter_upwards [eventually_ne_atTop 0] with n hn
    exact fun h => (hn (Nat.cast_eq_zero.mp h)).elim
  have hL := LSeriesSummable_of_sum_norm_bigO_and_nonneg (s := (s : ℂ)) hO ha
    zero_le_one (by simpa using hs)
  have hA : Summable fun n => a n * (n : ℝ) ^ (-s) := by
    have hn := (show Summable (_root_.LSeries.term (fun n => (a n : ℂ)) (s : ℂ)) from hL).norm
    refine hn.congr fun n => ?_
    by_cases hn0 : n = 0
    · subst n
      simp [_root_.LSeries.term_zero, Real.zero_rpow (by linarith : -s ≠ 0)]
    · rw [_root_.LSeries.term_of_ne_zero hn0, norm_div, Complex.norm_real, Real.norm_eq_abs,
        abs_of_nonneg (ha n), Complex.norm_natCast_cpow_of_pos (Nat.pos_of_ne_zero hn0),
        Complex.ofReal_re, Real.rpow_neg (Nat.cast_nonneg _), div_eq_mul_inv]
  let e := Equiv.sigmaFiberEquiv (Ideal.absNorm : Ideal (𝓞 K) → ℕ)
  apply e.summable_iff.mp
  apply (summable_sigma_of_nonneg (fun z => Real.rpow_nonneg (Nat.cast_nonneg _) _)).2
  constructor
  · intro n
    letI : Finite {I : Ideal (𝓞 K) // Ideal.absNorm I = n} := Ideal.finite_setOf_absNorm_eq n
    exact Summable.of_finite
  · refine hA.congr fun n => ?_
    letI : Finite {I : Ideal (𝓞 K) // Ideal.absNorm I = n} := Ideal.finite_setOf_absNorm_eq n
    letI := Fintype.ofFinite {I : Ideal (𝓞 K) // Ideal.absNorm I = n}
    change a n * (n : ℝ) ^ (-s) =
      ∑' I : {I : Ideal (𝓞 K) // Ideal.absNorm I = n}, (Ideal.absNorm I.1 : ℝ) ^ (-s)
    calc
      _ = ∑' _I : {I : Ideal (𝓞 K) // Ideal.absNorm I = n}, (n : ℝ) ^ (-s) := by
        rw [tsum_fintype, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
        simp only [a, Nat.card_eq_fintype_card]
      _ = _ := tsum_congr (fun I => by rw [I.property])

private theorem primeDirichletSeries_nonneg (K : Type*) [Field K] [NumberField K]
    (P : Set (Ideal (𝓞 K))) (s : ℝ) : 0 ≤ primeDirichletSeries K P s :=
  tsum_nonneg fun _ => Real.rpow_nonneg (Nat.cast_nonneg _) _

private theorem primeDirichletSeries_mono (K : Type*) [Field K] [NumberField K]
    {P Q : Set (Ideal (𝓞 K))} (hPQ : P ⊆ Q) {s : ℝ} (hs : 1 < s) :
    primeDirichletSeries K P s ≤ primeDirichletSeries K Q s := by
  let i : P → Q := Set.inclusion hPQ
  have h := summable_inverse_absNorm_rpow K hs
  exact Summable.tsum_le_tsum_of_inj i (Set.inclusion_injective hPQ)
    (fun _ _ => Real.rpow_nonneg (Nat.cast_nonneg _) _) (fun _ => le_rfl)
    (h.subtype P) (h.subtype Q)

private theorem primeDirichletSeries_pos (K : Type*) [Field K] [NumberField K]
    {s : ℝ} (hs : 1 < s) :
    0 < primeDirichletSeries K {p : Ideal (𝓞 K) | p.IsMaximal} s := by
  obtain ⟨p, hp, _⟩ := Ideal.exists_le_maximal (⊥ : Ideal (𝓞 K)) bot_ne_top
  have hpb : p ≠ ⊥ := Ring.ne_bot_of_isMaximal_of_not_isField hp (RingOfIntegers.not_isField K)
  have hpos : 0 < Ideal.absNorm p := Nat.pos_of_ne_zero (Ideal.absNorm_eq_zero_iff.not.mpr hpb)
  exact ((summable_inverse_absNorm_rpow K hs).subtype _).tsum_pos
    (fun _ => Real.rpow_nonneg (Nat.cast_nonneg _) _) ⟨p, hp⟩
    (Real.rpow_pos_of_pos (Nat.cast_pos.mpr hpos) _)

private theorem primeDirichletSeries_union (K : Type*) [Field K] [NumberField K]
    {P Q : Set (Ideal (𝓞 K))} (hPQ : Disjoint P Q) {s : ℝ} (hs : 1 < s) :
    primeDirichletSeries K (P ∪ Q) s =
      primeDirichletSeries K P s + primeDirichletSeries K Q s := by
  classical
  let f : Ideal (𝓞 K) → ℝ := fun p => (Ideal.absNorm p : ℝ) ^ (-s)
  have h : Summable f := summable_inverse_absNorm_rpow K hs
  change (∑' p : {I : Ideal (𝓞 K) // I ∈ P ∪ Q}, f p) = (∑' p : P, f p) + (∑' p : Q, f p)
  simp_rw [_root_.tsum_subtype]
  rw [Set.indicator_union_of_disjoint hPQ, (h.indicator P).tsum_add (h.indicator Q)]

theorem hasDirichletDensity_maximalIdeals (K : Type u) [Field K] [NumberField K] :
    HasDirichletDensity K {p : Ideal (𝓞 K) | p.IsMaximal} 1 := by
  unfold HasDirichletDensity
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with s hs
  exact (div_self (primeDirichletSeries_pos K hs).ne').symm

theorem hasDirichletDensity_mem_Icc (K : Type u) [Field K] [NumberField K]
    (P : Set (Ideal (𝓞 K))) (δ : ℝ) (hP : ∀ I ∈ P, I.IsMaximal)
    (hδ : HasDirichletDensity K P δ) : δ ∈ Set.Icc 0 1 := by
  refine ⟨le_of_tendsto_of_tendsto tendsto_const_nhds hδ ?_, le_of_tendsto hδ ?_⟩
  · filter_upwards [self_mem_nhdsWithin] with s hs
    exact div_nonneg (primeDirichletSeries_nonneg K P s) (primeDirichletSeries_pos K hs).le
  · filter_upwards [self_mem_nhdsWithin] with s hs
    apply (div_le_iff₀ (primeDirichletSeries_pos K hs)).mpr
    have hsub : P ⊆ {p : Ideal (𝓞 K) | p.IsMaximal} := fun _ h => hP _ h
    simpa using primeDirichletSeries_mono K hsub hs

theorem hasDirichletDensity_union_of_disjoint (K : Type u) [Field K] [NumberField K]
    {P P' : Set (Ideal (𝓞 K))} {δ δ' : ℝ} (hP : ∀ I ∈ P, I.IsMaximal)
    (hP' : ∀ I ∈ P', I.IsMaximal) (hdisj : Disjoint P P')
    (hδ : HasDirichletDensity K P δ) (hδ' : HasDirichletDensity K P' δ') :
    HasDirichletDensity K (P ∪ P') (δ + δ') := by
  unfold HasDirichletDensity at *
  refine (hδ.add hδ').congr' ?_
  filter_upwards [self_mem_nhdsWithin] with s hs
  rw [primeDirichletSeries_union K hdisj hs, add_div]

theorem hasDirichletDensity_mono (K : Type u) [Field K] [NumberField K]
    {P P' : Set (Ideal (𝓞 K))} {δ δ' : ℝ} (hP : ∀ I ∈ P, I.IsMaximal)
    (hP' : ∀ I ∈ P', I.IsMaximal) (hsub : P ⊆ P')
    (hδ : HasDirichletDensity K P δ) (hδ' : HasDirichletDensity K P' δ') : δ ≤ δ' := by
  refine le_of_tendsto_of_tendsto hδ hδ' ?_
  filter_upwards [self_mem_nhdsWithin] with s hs
  exact div_le_div_of_nonneg_right (primeDirichletSeries_mono K hsub hs)
    (primeDirichletSeries_pos K hs).le

end NumberField
