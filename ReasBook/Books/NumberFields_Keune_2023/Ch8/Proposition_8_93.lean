/-
Copyright (c) 2026 Yankun Wang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yankun Wang
-/
module

public import NumberFields_Keune_2023.ReasLib.NumberTheory.AbsoluteResidueDegree
public import NumberFields_Keune_2023.Ch8.Proposition_8_93_AbsoluteResidueDegreeAll
public import NumberFields_Keune_2023.Ch8.Corollary_8_98_DirichletDensity
public import NumberFields_Keune_2023.Ch8.Corollary_8_90
public import Mathlib.NumberTheory.RamificationInertia.Basic
public import Mathlib.Analysis.PSeries

/-! # Proposition 8.36 · Keune, *Number Fields* -/

@[expose] public section

noncomputable section

universe u

open Filter Finset
open scoped Topology NumberField

namespace NumberField

variable (K : Type*) [Field K] [NumberField K]

private theorem rationalPrimeUnder (q : Ideal (𝓞 K)) [q.IsMaximal] :
    (q.under ℤ).IsMaximal ∧ (q.under ℤ) ≠ ⊥ ∧ Nat.Prime (Ideal.absNorm (q.under ℤ)) := by
  letI : q.LiesOver (q.under ℤ) := ⟨rfl⟩
  have hp : (q.under ℤ).IsPrime := Ideal.isPrime_of_liesOver q (q.under ℤ)
  have hp0 : (q.under ℤ) ≠ ⊥ := by
    intro h
    haveI : q.LiesOver (⊥ : Ideal ℤ) := h ▸ (inferInstance : q.LiesOver (q.under ℤ))
    exact (NeZero.ne q) (Ideal.eq_bot_of_liesOver_bot ℤ q)
  exact ⟨hp.isMaximal hp0, hp0, (Int.prime_absNorm _).mpr (Ideal.prime_of_isPrime hp0 hp)⟩

private theorem highResidueDegree_sum_le {s : ℝ} (hs : 1 < s) :
    primeDirichletSeries K
      {q : Ideal (𝓞 K) | q.IsMaximal ∧ absoluteResidueDegree K q ≠ 1} s ≤
      (Module.finrank ℚ K : ℝ) * ∑' n : ℕ, (n : ℝ) ^ (-2 : ℝ) := by
  classical
  let A := {q : Ideal (𝓞 K) // q.IsMaximal ∧ absoluteResidueDegree K q ≠ 1}
  let a (q : A) := Ideal.absNorm (q.1.under ℤ)
  let f (q : A) := (Ideal.absNorm q.1 : ℝ) ^ (-s)
  change (∑' q, f q) ≤ _
  have hterm (q : A) : f q ≤ (a q : ℝ) ^ (-2 : ℝ) := by
    letI : q.1.IsMaximal := q.2.1
    letI : q.1.LiesOver (q.1.under ℤ) := ⟨rfl⟩
    let e := q.1.inertiaDeg ℤ
    have hne : e ≠ 1 := q.property.2
    have hep : 0 < e := Ideal.inertiaDeg_pos q.1 ℤ
    have h2 : (2 : ℝ) ≤ e := by exact_mod_cast (show 2 ≤ e by omega)
    have hs1 : (1 : ℝ) ≤ a q := by exact_mod_cast (rationalPrimeUnder K q.1).2.2.pos
    have hn : Ideal.absNorm q.1 = a q ^ e := (Ideal.absNorm_pow_inertiaDeg (q.1.under ℤ) q.1).symm
    rw [show f q = (Ideal.absNorm q.1 : ℝ) ^ (-s) from rfl, hn, Nat.cast_pow,
      ← Real.rpow_natCast_mul (Nat.cast_nonneg _)]
    apply Real.rpow_le_rpow_of_exponent_le hs1
    have hmul : (2 : ℝ) ≤ e * s :=
      h2.trans (by simpa using mul_le_mul_of_nonneg_left hs.le (Nat.cast_nonneg e))
    linarith
  have hsum := (summable_inverse_absNorm_rpow K hs).subtype
    (fun q => q.IsMaximal ∧ absoluteResidueDegree K q ≠ 1)
  apply le_of_tendsto hsum.hasSum
  refine Eventually.of_forall fun F => ?_
  have hcard (n : ℕ) (hn : n ∈ F.image a) : ((F.filter fun q => a q = n).card : ℝ) ≤
      (Module.finrank ℚ K : ℝ) := by
    obtain ⟨q, hq, rfl⟩ := Finset.mem_image.mp hn
    letI : q.1.IsMaximal := q.2.1
    let p := q.1.under ℤ
    letI : p.IsMaximal := (rationalPrimeUnder K q.1).1
    have hp0 : p ≠ ⊥ := (rationalPrimeUnder K q.1).2.1
    have hsubset (q' : A) (hq' : q' ∈ F.filter (fun b => a b = a q)) :
        q'.1 ∈ IsDedekindDomain.primesOverFinset p (𝓞 K) := by
      have heq : q'.1.under ℤ = p := by
        rw [← Int.ideal_span_absNorm_eq_self (q'.1.under ℤ), ← Int.ideal_span_absNorm_eq_self p]
        exact congrArg (fun n : ℕ => Ideal.span ({(n : ℤ)} : Set ℤ)) (Finset.mem_filter.mp hq').2
      exact (IsDedekindDomain.mem_primesOverFinset_iff hp0 _).mpr ⟨q'.2.1.isPrime, ⟨heq.symm⟩⟩
    have hcard0 : (F.filter (fun b => a b = a q)).card ≤
        (IsDedekindDomain.primesOverFinset p (𝓞 K)).card :=
      Finset.card_le_card_of_injOn Subtype.val hsubset Subtype.val_injective.injOn
    exact_mod_cast hcard0.trans (Ideal.card_primesOverFinset_le_finrank (𝓞 K) ℚ K hp0)
  have hrpow : Summable fun n : ℕ => (n : ℝ) ^ (-2 : ℝ) :=
    Real.summable_nat_rpow.mpr (by norm_num)
  calc
    ∑ q ∈ F, f q = ∑ n ∈ F.image a, ∑ q ∈ F.filter (fun b => a b = n), f q :=
      (Finset.sum_fiberwise_of_maps_to (fun _ hq => Finset.mem_image_of_mem a hq) f).symm
    _ ≤ ∑ n ∈ F.image a, (Module.finrank ℚ K : ℝ) * (n : ℝ) ^ (-2 : ℝ) := by
      refine Finset.sum_le_sum fun n hn => ?_
      calc
        _ ≤ ∑ q ∈ F.filter (fun b => a b = n), (n : ℝ) ^ (-2 : ℝ) :=
          Finset.sum_le_sum fun q hq => by simpa [(Finset.mem_filter.mp hq).2] using hterm q
        _ = ((F.filter (fun q => a q = n)).card : ℝ) * (n : ℝ) ^ (-2 : ℝ) := by
          simp [nsmul_eq_mul]
        _ ≤ _ := mul_le_mul_of_nonneg_right (hcard n hn) (Real.rpow_nonneg (Nat.cast_nonneg _) _)
    _ ≤ _ := by
      rw [← Finset.mul_sum]
      exact mul_le_mul_of_nonneg_left (hrpow.sum_le_tsum _
        (fun n _ => Real.rpow_nonneg (Nat.cast_nonneg _) _)) (Nat.cast_nonneg _)

private theorem highResidueDegree_density_zero :
    HasDirichletDensity K
      {q : Ideal (𝓞 K) | q.IsMaximal ∧ absoluteResidueDegree K q ≠ 1} 0 := by
  classical
  let B := {q : Ideal (𝓞 K) | q.IsMaximal ∧ absoluteResidueDegree K q ≠ 1}
  let A := {q : Ideal (𝓞 K) | q.IsMaximal}
  let C := (Module.finrank ℚ K : ℝ) * ∑' n : ℕ, (n : ℝ) ^ (-2 : ℝ)
  change Tendsto (fun s => primeDirichletSeries K B s / primeDirichletSeries K A s)
    (𝓝[>] 1) (𝓝 0)
  have hDA : Tendsto (primeDirichletSeries K A) (𝓝[>] 1) atTop :=
    primeDirichletSeries_maximal_tendsto_atTop K
  have hlim : Tendsto (fun s => C / primeDirichletSeries K A s) (𝓝[>] 1) (𝓝 0) :=
    tendsto_const_nhds.div_atTop hDA
  apply squeeze_zero' _ _ hlim
  · exact Eventually.of_forall fun s => div_nonneg
      (tsum_nonneg (fun q : B => Real.rpow_nonneg (Nat.cast_nonneg _) _))
      (tsum_nonneg (fun q : A => Real.rpow_nonneg (Nat.cast_nonneg _) _))
  · filter_upwards [self_mem_nhdsWithin] with s hs
    exact div_le_div_of_nonneg_right (highResidueDegree_sum_le K hs)
      (tsum_nonneg (fun q : A => Real.rpow_nonneg (Nat.cast_nonneg _) _))

/-- The maximal ideals of absolute residue degree one have Dirichlet density one. -/
theorem hasDirichletDensity_absoluteResidueClassDegree_eq_one :
    HasDirichletDensity K {q : Ideal (𝓞 K) | q.IsMaximal ∧ absoluteResidueDegree K q = 1} 1 := by
  classical
  let G := {q : Ideal (𝓞 K) | q.IsMaximal ∧ absoluteResidueDegree K q = 1}
  let B := {q : Ideal (𝓞 K) | q.IsMaximal ∧ absoluteResidueDegree K q ≠ 1}
  let A := {q : Ideal (𝓞 K) | q.IsMaximal}
  let D := primeDirichletSeries K
  have hDB : Tendsto (fun s => D B s / D A s) (𝓝[>] 1) (𝓝 0) :=
    highResidueDegree_density_zero K
  have hDA : Tendsto (D A) (𝓝[>] 1) atTop :=
    primeDirichletSeries_maximal_tendsto_atTop K
  have hGBA : G ∪ B = A := by
    ext q
    change (q.IsMaximal ∧ absoluteResidueDegree K q = 1) ∨
      (q.IsMaximal ∧ absoluteResidueDegree K q ≠ 1) ↔ q.IsMaximal
    tauto
  have hd : Disjoint G B := Set.disjoint_left.mpr (by
    intro q hG hB
    exact hB.2 hG.2)
  have hsum {s : ℝ} (hs : 1 < s) : D A s = D G s + D B s := by
    let f (q : Ideal (𝓞 K)) := (Ideal.absNorm q : ℝ) ^ (-s)
    have hf : Summable f := summable_inverse_absNorm_rpow K hs
    change (∑' q : A, f q.1) = (∑' q : G, f q.1) + (∑' q : B, f q.1)
    simp_rw [_root_.tsum_subtype, ← hGBA, Set.indicator_union_of_disjoint hd]
    exact (hf.indicator G).tsum_add (hf.indicator B)
  change Tendsto (fun s => D G s / D A s) (𝓝[>] 1) (𝓝 1)
  have hlim : Tendsto (fun s => 1 - D B s / D A s) (𝓝[>] 1) (𝓝 1) := by
    simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub hDB
  refine hlim.congr' ?_
  filter_upwards [self_mem_nhdsWithin, hDA.eventually_ge_atTop 1] with s hs hDA'
  have hne : D A s ≠ 0 := (zero_lt_one.trans_le hDA').ne'
  calc
    1 - D B s / D A s = (D A s - D B s) / D A s := by rw [sub_div, div_self hne]
    _ = _ := by rw [hsum hs, add_sub_cancel_right]

end NumberField
