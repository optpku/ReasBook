/-
Copyright (c) 2026 Yankun Wang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yankun Wang
-/
module

public import NumberFields_Keune_2023.Ch8.Proposition_8_86
public import Mathlib.Tactic
public import NumberFields_Keune_2023.Ch8.Corollary_8_98_DirichletDensity
public import Mathlib.Data.Set.Finite.Basic
public import NumberFields_Keune_2023.Ch8.Proposition_8_80
public import Mathlib.NumberTheory.NumberField.DedekindZeta
public import Mathlib.NumberTheory.LSeries.SumCoeff
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.Topology.Algebra.InfiniteSum.Real

/-! # Corollary 8.35 · Keune, *Number Fields* -/

@[expose] public section

noncomputable section

open Finset Filter UniqueFactorizationMonoid
open scoped NumberField nonZeroDivisors Topology

universe u

namespace NumberField

private theorem geometric_sum_le_exp {x : ℝ} (hx : 0 ≤ x) (hx2 : x ≤ 1 / 2) (n : ℕ) :
    (∑ k ∈ range n, x ^ k) ≤ Real.exp (2 * x) := by
  have hx1 : ‖x‖ < 1 := by rw [Real.norm_eq_abs, abs_of_nonneg hx]; linarith
  calc
    _ ≤ ∑' k : ℕ, x ^ k :=
      Summable.sum_le_tsum _ (fun k _ => pow_nonneg hx k) (summable_geometric_of_norm_lt_one hx1)
    _ = (1 - x)⁻¹ := tsum_geometric_of_norm_lt_one hx1
    _ ≤ 1 + 2 * x := by
      apply (inv_le_iff_one_le_mul₀ (by linarith : 0 < 1 - x)).mpr
      have := mul_nonneg hx (show 0 ≤ 1 - 2 * x by linarith)
      nlinarith
    _ ≤ _ := by simpa [add_comm] using Real.add_one_le_exp (2 * x)

private theorem rpow_finset_prod {ι : Type*} (S : Finset ι) (f : ι → ℝ)
    (hf : ∀ i, 0 ≤ f i) (s : ℝ) :
    (∏ i ∈ S, f i) ^ s = ∏ i ∈ S, (f i) ^ s := by
  classical
  induction S using Finset.induction with
  | empty => simp
  | @insert x S h ih =>
    rw [Finset.prod_insert h, Real.mul_rpow (hf x) (Finset.prod_nonneg (fun i _ => hf i)),
      ih, Finset.prod_insert h]

private theorem sum_ideal_norm_le_exp_of_prime_summable (K : Type*) [Field K] [NumberField K]
    (F : Finset (Ideal (𝓞 K))⁰) (s : ℝ) (hs : 1 < s) :
    (∑ a ∈ F, (Ideal.absNorm a.1 : ℝ) ^ (-s)) ≤
      Real.exp (2 * ∑' p : {p : Ideal (𝓞 K) // p.IsMaximal}, (Ideal.absNorm p.1 : ℝ) ^ (-s)) := by
  classical
  let S := F.biUnion (fun a => (normalizedFactors (a : Ideal (𝓞 K))).toFinset)
  let N := F.sup (fun a => (normalizedFactors (a : Ideal (𝓞 K))).card) + 1
  have hmax (p : S) : p.1.IsMaximal := by
    obtain ⟨a, _, ha⟩ := Finset.mem_biUnion.mp p.property
    have hp : Prime (p : Ideal (𝓞 K)) := prime_of_normalized_factor _ (Multiset.mem_toFinset.mp ha)
    exact (Ideal.isPrime_of_prime hp).isMaximal hp.ne_zero
  have hp2 (p : S) : (2 : ℝ) ≤ Ideal.absNorm p.1 := by
    have h0 : Ideal.absNorm p.1 ≠ 0 :=
      Ideal.absNorm_eq_zero_iff.not.mpr (Ring.ne_bot_of_isMaximal_of_not_isField
        (hmax p) (RingOfIntegers.not_isField K))
    have h1 : Ideal.absNorm p.1 ≠ 1 := Ideal.absNorm_eq_one_iff.not.mpr (hmax p).ne_top
    exact_mod_cast (show 2 ≤ Ideal.absNorm p.1 by omega)
  let e (a : F) (p : S) : Fin N := ⟨(normalizedFactors (a.1 : Ideal (𝓞 K))).count p.1, by
    apply Nat.lt_succ_of_le
    exact (Multiset.count_le_card _ _).trans (Finset.le_sup (f := fun b : (Ideal (𝓞 K))⁰ => (normalizedFactors (b : Ideal (𝓞 K))).card) a.property)⟩
  have hfac (a : F) : (a.1 : Ideal (𝓞 K)) = ∏ p : S, p.1 ^ (e a p : ℕ) := by
    have h0 : (a.1 : Ideal (𝓞 K)) ≠ 0 := mem_nonZeroDivisors_iff_ne_zero.mp a.1.property
    have heq : (normalizedFactors (a.1 : Ideal (𝓞 K))).prod = a.1 :=
      associated_iff_eq.mp (prod_normalizedFactors h0)
    rw [← heq]
    rw [Finset.prod_multiset_count_of_subset _ S (fun p hp =>
      Finset.mem_biUnion.mpr ⟨a.1, a.property, hp⟩), Finset.univ_eq_attach]
    exact (Finset.prod_attach S (fun p => p ^ (normalizedFactors (a.1 : Ideal (𝓞 K))).count p)).symm
  have he : Function.Injective e := by
    intro a b h
    apply Subtype.ext
    apply Subtype.ext
    rw [hfac a, hfac b, h]
  let f (p : S) := (Ideal.absNorm p.1 : ℝ) ^ (-s)
  have hf0 (p : S) : 0 ≤ f p := Real.rpow_nonneg (Nat.cast_nonneg _) _
  have hf2 (p : S) : f p ≤ 1 / 2 := by
    have hN : 1 ≤ (Ideal.absNorm p.1 : ℝ) := (by norm_num : (1 : ℝ) ≤ 2).trans (hp2 p)
    have h := Real.rpow_le_rpow_of_exponent_le hN (show -s ≤ (-1 : ℝ) by linarith)
    rw [Real.rpow_neg_one] at h
    exact h.trans (by simpa [one_div] using inv_anti₀ (by positivity : 0 < (2 : ℝ)) (hp2 p))
  have hfdom (a : F) : (Ideal.absNorm (a.1 : Ideal (𝓞 K)) : ℝ) ^ (-s) ≤
      ∏ p : S, f p ^ (e a p : ℕ) := by
    rw [hfac a, map_prod, Nat.cast_prod, rpow_finset_prod _ _ (fun _ => Nat.cast_nonneg _)]
    exact le_of_eq (Finset.prod_congr rfl (fun p _ => by
      rw [map_pow, Nat.cast_pow]
      simp only [f]
      rw [← Real.rpow_natCast_mul (Nat.cast_nonneg _), mul_comm,
        Real.rpow_mul_natCast (Nat.cast_nonneg _)]))
  let inc : S → {p : Ideal (𝓞 K) // p.IsMaximal} := fun p => ⟨p.1, hmax p⟩
  have hinc : Function.Injective inc := fun _ _ h =>
    Subtype.ext (congrArg (fun p : {p : Ideal (𝓞 K) // p.IsMaximal} => p.1) h)
  have hsumprime : ∑ p : S, f p ≤
      ∑' p : {p : Ideal (𝓞 K) // p.IsMaximal}, (Ideal.absNorm p.1 : ℝ) ^ (-s) := by
    classical
    let g (p : {p : Ideal (𝓞 K) // p.IsMaximal}) := (Ideal.absNorm p.1 : ℝ) ^ (-s)
    let emb : S ↪ {p : Ideal (𝓞 K) // p.IsMaximal} := ⟨inc, hinc⟩
    have heq : ∑ p ∈ (univ : Finset S).map emb, g p = ∑ p : S, f p :=
      Finset.sum_map _ emb g
    rw [← heq]
    exact ((summable_inverse_absNorm_rpow K hs).subtype _).sum_le_tsum _
      (fun _ _ => Real.rpow_nonneg (Nat.cast_nonneg _) _)
  calc
    _ = ∑ a : F, (Ideal.absNorm (a.1 : Ideal (𝓞 K)) : ℝ) ^ (-s) := by
      symm
      rw [Finset.univ_eq_attach]
      exact Finset.sum_attach F (fun a : (Ideal (𝓞 K))⁰ => (Ideal.absNorm a.1 : ℝ) ^ (-s))
    _ ≤ ∑ k : S → Fin N, ∏ p : S, f p ^ (k p : ℕ) :=
      by
        calc
          _ ≤ ∑ a : F, ∏ p : S, f p ^ (e a p : ℕ) :=
            Finset.sum_le_sum (fun a _ => hfdom a)
          _ = ∑ k ∈ (univ : Finset F).map (⟨e, he⟩ : F ↪ (S → Fin N)),
                  ∏ p : S, f p ^ (k p : ℕ) := by rw [Finset.sum_map]; rfl
          _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) (fun _ _ _ => by positivity)
    _ = ∏ p : S, ∑ k : Fin N, f p ^ (k : ℕ) :=
      (Fintype.prod_sum (fun p : S => fun k : Fin N => f p ^ (k : ℕ))).symm
    _ ≤ ∏ p : S, Real.exp (2 * f p) := by
      refine Finset.prod_le_prod (fun _ _ => by positivity) (fun p _ => ?_)
      rw [Fin.sum_univ_eq_sum_range]
      exact geometric_sum_le_exp (hf0 p) (hf2 p) N
    _ = Real.exp (2 * ∑ p : S, f p) := by rw [Finset.mul_sum, Real.exp_sum]
    _ ≤ _ := Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hsumprime (by norm_num))

private theorem dedekindZeta_ofReal_eq (K : Type*) [Field K] [NumberField K] {s : ℝ}
    (hs : 1 < s) :
    dedekindZeta K (s : ℂ) =
      ((∑' a : Ideal (𝓞 K), (Ideal.absNorm a : ℝ) ^ (-s) : ℝ) : ℂ) := by
  classical
  let f (a : Ideal (𝓞 K)) := (Ideal.absNorm a : ℝ) ^ (-s)
  let e := Equiv.sigmaFiberEquiv (Ideal.absNorm : Ideal (𝓞 K) → ℕ)
  have h : Summable (f ∘ e) := e.summable_iff.mpr (summable_inverse_absNorm_rpow K hs)
  have hfib (n : ℕ) (a : {a : Ideal (𝓞 K) // Ideal.absNorm a = n}) :
      (f (e ⟨n, a⟩)) = (n : ℝ) ^ (-s) := by
    change (Ideal.absNorm a.1 : ℝ) ^ (-s) = _
    rw [a.property]
  have hfinit (n : ℕ) : Finite {a : Ideal (𝓞 K) // Ideal.absNorm a = n} :=
    Ideal.finite_setOf_absNorm_eq n
  change _ = ((∑' a, f a : ℝ) : ℂ)
  have hh : (∑' a : (Σ n, {x : Ideal (𝓞 K) // Ideal.absNorm x = n}), f (e a)) =
      ∑' n : ℕ, ∑' a : {x : Ideal (𝓞 K) // Ideal.absNorm x = n}, f (e ⟨n, a⟩) :=
    h.tsum_sigma' (fun n => by letI := hfinit n; exact Summable.of_finite)
  rw [← e.tsum_eq f, hh]
  simp_rw [hfib]
  rw [Complex.ofReal_tsum]
  unfold dedekindZeta LSeries
  refine tsum_congr fun n => ?_
  letI := hfinit n
  letI := Fintype.ofFinite {a : Ideal (𝓞 K) // Ideal.absNorm a = n}
  rw [tsum_fintype, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
    ← Nat.card_eq_fintype_card, Complex.ofReal_mul]
  by_cases hn : n = 0
  · subst n
    simp [_root_.LSeries.term_zero, Real.zero_rpow (by linarith : -s ≠ 0)]
  · rw [_root_.LSeries.term_of_ne_zero hn, Complex.ofReal_cpow (Nat.cast_nonneg _),
      Complex.ofReal_neg, Complex.cpow_neg, div_eq_mul_inv,
      Complex.ofReal_natCast, Complex.ofReal_natCast]

private theorem dedekindZeta_re_le_exp_prime (K : Type*) [Field K] [NumberField K] {s : ℝ}
    (hs : 1 < s) :
    (dedekindZeta K (s : ℂ)).re ≤
      Real.exp (2 * primeDirichletSeries K {p : Ideal (𝓞 K) | p.IsMaximal} s) := by
  classical
  rw [dedekindZeta_ofReal_eq K hs, Complex.ofReal_re]
  let f (a : Ideal (𝓞 K)) := (Ideal.absNorm a : ℝ) ^ (-s)
  change (∑' a, f a) ≤ _
  have hf : (∑' a : (Ideal (𝓞 K))⁰, f a.1) = ∑' a, f a := by
    refine (_root_.tsum_subtype (↑(nonZeroDivisors (Ideal (𝓞 K))) : Set (Ideal (𝓞 K))) f).trans ?_
    apply tsum_congr
    intro a
    by_cases h : a = 0
    · subst a
      simp [f, Ideal.absNorm_bot, Real.zero_rpow (by linarith : -s ≠ 0)]
    · exact Set.indicator_of_mem (mem_nonZeroDivisors_iff_ne_zero.mpr h) _
  rw [← hf]
  exact le_of_tendsto ((summable_inverse_absNorm_rpow K hs).subtype _).hasSum <|
    Eventually.of_forall fun F => sum_ideal_norm_le_exp_of_prime_summable K F s hs

theorem primeDirichletSeries_maximal_tendsto_atTop (K : Type*) [Field K] [NumberField K] :
    Tendsto (primeDirichletSeries K {p : Ideal (𝓞 K) | p.IsMaximal}) (𝓝[>] 1) atTop := by
  let D := dedekindZeta_residue K
  have hD : 0 < D := dedekindZeta_residue_pos K
  have hres : Tendsto (fun s : ℝ => (s - 1) * (dedekindZeta K (s : ℂ)).re) (𝓝[>] 1) (𝓝 D) := by
    have h := Complex.continuous_re.continuousAt.tendsto.comp
      (tendsto_sub_one_mul_dedekindZeta_nhdsGT K)
    simpa only [Function.comp_def, Complex.mul_re, Complex.sub_re, Complex.sub_im,
      Complex.ofReal_re, Complex.ofReal_im, Complex.one_re, Complex.one_im, sub_self,
      zero_mul, sub_zero] using h
  apply tendsto_atTop.2
  intro C
  let M := Real.exp (2 * C)
  have hM : 0 < M := Real.exp_pos _
  have h_small : ∀ᶠ s : ℝ in 𝓝[>] 1, s < 1 + D / (2 * M) :=
    mem_nhdsWithin_of_mem_nhds
      (Iio_mem_nhds (lt_add_of_pos_right 1 (div_pos hD (by positivity))))
  have h_large : ∀ᶠ s : ℝ in 𝓝[>] 1, D / 2 < (s - 1) * (dedekindZeta K (s : ℂ)).re :=
    hres.eventually (Ioi_mem_nhds (by linarith))
  filter_upwards [self_mem_nhdsWithin, h_small, h_large] with s hs hs' hres'
  have hs1 : 1 < s := hs
  have hMlt : M < (dedekindZeta K (s : ℂ)).re := by
    by_contra! hz
    have h1 : (s - 1) * (dedekindZeta K (s : ℂ)).re ≤ (s - 1) * M :=
      mul_le_mul_of_nonneg_left hz (by linarith)
    have h2 : (s - 1) * (2 * M) < D :=
      (lt_div_iff₀ (by positivity)).mp (by linarith)
    nlinarith
  have hE := hMlt.trans_le (dedekindZeta_re_le_exp_prime K hs1)
  apply le_of_lt
  have hh := Real.exp_lt_exp.mp hE
  linarith

theorem hasDirichletDensity_zero_of_finite {K : Type u} [Field K] [NumberField K]
    (P : Set (Ideal (𝓞 K))) (hP_max : ∀ p ∈ P, p.IsMaximal) (hP : P.Finite) :
    HasDirichletDensity K P 0 := by
  classical
  letI := hP.fintype
  unfold HasDirichletDensity
  let g := primeDirichletSeries K {p : Ideal (𝓞 K) | p.IsMaximal}
  have hlim : Tendsto (fun s => (Fintype.card P : ℝ) / g s) (𝓝[>] 1) (𝓝 0) :=
    tendsto_const_nhds.div_atTop (primeDirichletSeries_maximal_tendsto_atTop K)
  apply squeeze_zero' _ _ hlim
  · filter_upwards [self_mem_nhdsWithin] with s hs
    exact div_nonneg (tsum_nonneg (fun p : P => Real.rpow_nonneg (Nat.cast_nonneg _) _))
      (tsum_nonneg (fun p : {p : Ideal (𝓞 K) // p.IsMaximal} =>
        Real.rpow_nonneg (Nat.cast_nonneg _) _))
  · filter_upwards [self_mem_nhdsWithin] with s hs
    apply div_le_div_of_nonneg_right _ (tsum_nonneg (fun p : {p : Ideal (𝓞 K) // p.IsMaximal} =>
      Real.rpow_nonneg (Nat.cast_nonneg _) _))
    unfold primeDirichletSeries
    rw [tsum_fintype]
    calc
      _ ≤ ∑ _ : P, (1 : ℝ) := by
        refine Finset.sum_le_sum (fun p _ => ?_)
        have hs' : 1 < s := hs
        apply Real.rpow_le_one_of_one_le_of_nonpos _ (by linarith : -s ≤ 0)
        have hmax := hP_max p.1 p.property
        have hb : p.1 ≠ ⊥ := Ring.ne_bot_of_isMaximal_of_not_isField hmax (RingOfIntegers.not_isField K)
        exact_mod_cast Nat.pos_of_ne_zero (Ideal.absNorm_eq_zero_iff.not.mpr hb)
      _ = _ := by simp

end NumberField

open Filter
open scoped Topology NumberField nonZeroDivisors

namespace NumberField

variable (K : Type*) [Field K] [NumberField K]

set_option maxHeartbeats 1600000 in
private lemma elog_sum_restrict {ι : Type*}
    (v : ι → Ideal (𝓞 K)) (s : ℝ) (hs : 1 < s) :
    (∑' i : {i : ι // v i ∈ (Ideal (𝓞 K))⁰},
      (1 : ℂ) / ((_root_.Ideal.absNorm (v i.val) : ℂ) ^ (s : ℂ))) =
    ((∑' i : ι, (_root_.Ideal.absNorm (v i) : ℝ) ^ (-s) : ℝ) : ℂ) := by
  let S : Set ι := {i : ι | v i ∈ (Ideal (𝓞 K))⁰}
  let f : ι → ℝ := fun i : ι => (_root_.Ideal.absNorm (v i) : ℝ) ^ (-s)
  have hneg : -s ≠ 0 := by linarith
  have hsupp : Function.support f ⊆ S := by
    intro i hi
    change f i ≠ 0 at hi
    change v i ∈ (Ideal (𝓞 K))⁰
    rw [mem_nonZeroDivisors_iff_ne_zero]
    intro hzero
    apply hi
    simp [f, hzero, Real.zero_rpow hneg]
  have hsum : (∑' i : S, f i.val) = ∑' i : ι, f i := by
    exact tsum_subtype_eq_of_support_subset hsupp
  change (∑' i : S,
    (1 : ℂ) / ((_root_.Ideal.absNorm (v i.val) : ℂ) ^ (s : ℂ))) =
    ((∑' i : ι, f i : ℝ) : ℂ)
  rw [← hsum, Complex.ofReal_tsum]
  refine tsum_congr fun i => ?_
  dsimp only [f]
  have hn : 0 ≤ (_root_.Ideal.absNorm (v i.val) : ℝ) := by positivity
  rw [Real.rpow_neg hn, Complex.ofReal_inv, Complex.ofReal_cpow hn,
    Complex.ofReal_natCast, one_div]

set_option maxHeartbeats 1600000 in
private lemma elog_exp_eq_zeta (s : ℝ) (hs : 1 < s) :
    Complex.exp (Ideal.idealCharacterEulerLog
      (fun _ : (Ideal (𝓞 K))⁰ => (1 : ℂ)) (s : ℂ)) =
    dedekindZeta K (s : ℂ) := by
  let χ : (Ideal (𝓞 K))⁰ → ℂ := fun _ => 1
  have hχ : (∀ a b : (Ideal (𝓞 K))⁰, χ (a * b) = χ a * χ b) ∧
      ∀ a : (Ideal (𝓞 K))⁰, ‖χ a‖ = 1 ∨ χ a = 0 := by
    constructor
    · intro a b
      simp [χ]
    · intro a
      exact Or.inl (by simp [χ])
  have hχ₁ : χ 1 = 1 := rfl
  have hs' : 1 < (s : ℂ).re := by simpa using hs
  change Complex.exp (Ideal.idealCharacterEulerLog χ (s : ℂ)) = _
  rw [Ideal.exp_idealCharacterEulerLog χ hχ hχ₁ (s : ℂ) hs',
    dedekindZeta_ofReal_eq K hs]
  exact elog_sum_restrict K (fun a : Ideal (𝓞 K) => a) s hs

set_option maxHeartbeats 1600000 in
private lemma elog_prime_sum_eq (s : ℝ) (hs : 1 < s) :
    (∑' p : {p : (Ideal (𝓞 K))⁰ //
        (p.val : Ideal (𝓞 K)).IsMaximal},
      Ideal.characterPrimeTerm
        (fun _ : (Ideal (𝓞 K))⁰ => (1 : ℂ)) (s : ℂ) p) =
    (primeDirichletSeries K
      {p : Ideal (𝓞 K) | p.IsMaximal} s : ℂ) := by
  let P : Set (Ideal (𝓞 K)) := {p : Ideal (𝓞 K) | p.IsMaximal}
  let B := {p : (Ideal (𝓞 K))⁰ //
    (p.val : Ideal (𝓞 K)).IsMaximal}
  let D := {p : P // p.val ∈ (Ideal (𝓞 K))⁰}
  let e : B ≃ D :=
    { toFun := fun p => ⟨⟨p.val.val, p.property⟩, p.val.property⟩
      invFun := fun p => ⟨⟨p.val.val, p.property⟩, p.val.property⟩
      left_inv := by
        intro p
        rfl
      right_inv := by
        intro p
        rfl }
  let g : D → ℂ := fun p =>
    (1 : ℂ) / ((_root_.Ideal.absNorm p.val.val : ℂ) ^ (s : ℂ))
  calc
    _ = ∑' p : D, g p := by
      exact e.tsum_eq g
    _ = ((∑' p : P,
        (_root_.Ideal.absNorm p.val : ℝ) ^ (-s) : ℝ) : ℂ) := by
      exact elog_sum_restrict K (fun p : P => p.val) s hs
    _ = _ := by rfl

set_option maxHeartbeats 1600000 in
lemma elog_bound :
    ∃ C : ℝ, ∀ᶠ s : ℝ in 𝓝[>] 1,
      |Real.log ‖dedekindZeta K (s : ℂ)‖ -
        primeDirichletSeries K
          {p : Ideal (𝓞 K) | p.IsMaximal} s| ≤ C := by
  let χ : (Ideal (𝓞 K))⁰ → ℂ := fun _ => 1
  let B := {p : (Ideal (𝓞 K))⁰ //
    (p.val : Ideal (𝓞 K)).IsMaximal}
  let F : ℂ → ℂ := Ideal.idealCharacterEulerLog χ
  let G : ℂ → ℂ := fun z : ℂ =>
    ∑' p : B, Ideal.characterPrimeTerm χ z p
  let L : Filter ℂ := 𝓝[{z : ℂ | 1 < z.re}] (1 : ℂ)
  have hχ : (∀ a b : (Ideal (𝓞 K))⁰, χ (a * b) = χ a * χ b) ∧
      ∀ a : (Ideal (𝓞 K))⁰, ‖χ a‖ = 1 ∨ χ a = 0 := by
    constructor
    · intro a b
      simp [χ]
    · intro a
      exact Or.inl (by simp [χ])
  have hχ₁ : χ 1 = 1 := rfl
  have hb : Asymptotics.IsBigO L (F - G) (fun _ : ℂ => (1 : ℂ)) := by
    exact Ideal.idealCharacter_log_boundedDifference χ hχ hχ₁
  obtain ⟨C, hC⟩ := hb.bound
  have ht : Tendsto (fun s : ℝ => (s : ℂ)) (𝓝[>] 1) L := by
    apply tendsto_nhdsWithin_iff.mpr
    constructor
    · have ht' := (Complex.continuous_ofReal.tendsto (1 : ℝ)).mono_left
        (nhdsWithin_le_nhds : 𝓝[>] (1 : ℝ) ≤ 𝓝 (1 : ℝ))
      simpa only [Complex.ofReal_one] using ht'
    · filter_upwards [self_mem_nhdsWithin] with s hs
      change 1 < s at hs
      simpa using hs
  refine ⟨C, ?_⟩
  filter_upwards [ht.eventually hC, self_mem_nhdsWithin] with s hbound hs
  change 1 < s at hs
  have hnorm : ‖F (s : ℂ) - G (s : ℂ)‖ ≤ C := by
    simpa only [Pi.sub_apply, norm_one, mul_one] using hbound
  have hexp : Complex.exp (F (s : ℂ)) = dedekindZeta K (s : ℂ) := by
    exact elog_exp_eq_zeta K s hs
  have hlog : Real.log ‖dedekindZeta K (s : ℂ)‖ =
      (F (s : ℂ)).re := by
    rw [← hexp, Complex.norm_exp, Real.log_exp]
  have hprime : G (s : ℂ) =
      (primeDirichletSeries K
        {p : Ideal (𝓞 K) | p.IsMaximal} s : ℂ) := by
    exact elog_prime_sum_eq K s hs
  have hre := (Complex.abs_re_le_norm
    (F (s : ℂ) - G (s : ℂ))).trans hnorm
  rw [Complex.sub_re, hprime, Complex.ofReal_re] at hre
  rw [hlog]
  exact hre

end NumberField
