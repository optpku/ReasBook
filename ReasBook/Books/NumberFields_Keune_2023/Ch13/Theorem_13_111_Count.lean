/-
Copyright (c) 2026 Yankun Wang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yankun Wang
-/
module

public import NumberFields_Keune_2023.Ch13.Theorem_13_101_Density

@[expose] public noncomputable section
universe u
open scoped NumberField nonZeroDivisors Topology
open IsDedekindDomain Filter
namespace NumberField.NFImage
set_option backward.isDefEq.respectTransparency false
variable {K L : Type u} [Field K] [Field L] [NumberField K] [NumberField L]
  [Algebra K L] [FiniteDimensional K L]

set_option maxHeartbeats 1400000 in
lemma count_fiber (p : Ideal (𝓞 K)) [p.IsMaximal]
    (h : ∀ q : Ideal (𝓞 L), q.IsPrime → q.LiesOver p →
      q.ramificationIdx (𝓞 K) = 1 ∧ q.inertiaDeg (𝓞 K) = 1) (s : ℝ) :
    ∑ q ∈ IsDedekindDomain.primesOverFinset p (𝓞 L), (Ideal.absNorm q : ℝ) ^ (-s) =
      (Module.finrank K L : ℝ) * (Ideal.absNorm p : ℝ) ^ (-s) := by
  have hp := NeZero.ne p
  letI : NoZeroSMulDivisors (𝓞 K) (𝓞 L) := ⟨by
    intro r x hr
    rw [Algebra.smul_def, mul_eq_zero] at hr
    exact hr.imp_left (fun e => (IsFractionRing.injective (𝓞 K) K) (by
      apply (algebraMap K L).injective
      rw [← IsScalarTower.algebraMap_apply, IsScalarTower.algebraMap_apply (𝓞 K) (𝓞 L) L,
        e, map_zero, map_zero, map_zero]))⟩
  rw [← Ideal.sum_ramification_inertia (𝓞 L) K L hp, Nat.cast_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun q hq => ?_
  obtain ⟨h₁,h₂⟩ := (IsDedekindDomain.mem_primesOverFinset_iff hp _).mp hq
  letI : q.IsPrime := h₁
  letI : q.LiesOver p := h₂
  letI : q.IsMaximal := Ideal.IsMaximal.of_liesOver_isMaximal q p
  obtain ⟨he,hf⟩ := h q h₁ h₂
  rw [Ideal.ramificationIdx'_eq_ramificationIdx p q hp, Ideal.inertiaDeg'_eq_inertiaDeg p q,
    ← Ideal.absNorm_pow_inertiaDeg p q, he,hf,pow_one,one_mul,Nat.cast_one,one_mul]

set_option maxHeartbeats 1400000 in
lemma upper_series (G : Set (Ideal (𝓞 K))) (hm : ∀ p ∈ G, p.IsMaximal)
    (h : ∀ p ∈ G, ∀ q : Ideal (𝓞 L), q.IsPrime → q.LiesOver p →
      q.ramificationIdx (𝓞 K) = 1 ∧ q.inertiaDeg (𝓞 K) = 1)
    {s : ℝ} (hs : 1 < s) :
    (Module.finrank K L : ℝ) * primeDirichletSeries K G s ≤
      primeDirichletSeries L {q | q.IsMaximal} s := by
  let f := fun q : Ideal (𝓞 L) => (Ideal.absNorm q : ℝ) ^ (-s)
  let A := {q : Ideal (𝓞 L) | q.IsMaximal}
  let d := (Module.finrank K L : ℝ)
  let t := fun p : G => IsDedekindDomain.primesOverFinset p.val (𝓞 L)
  have mem (p : G) (q : Ideal (𝓞 L)) (hq : q ∈ t p) : q.IsPrime ∧ q.LiesOver p.val := by
    letI := hm _ p.property
    exact (IsDedekindDomain.mem_primesOverFinset_iff (NeZero.ne p.val) _).mp hq
  change d * primeDirichletSeries K G s ≤ primeDirichletSeries L A s
  rw [show primeDirichletSeries L A s = _ from _root_.tsum_subtype A f]
  apply le_of_tendsto (((summable_inverse_absNorm_rpow K hs).subtype G).hasSum.mul_left d)
  refine Eventually.of_forall fun F => ?_
  have hd : Set.PairwiseDisjoint {p : G | p ∈ F} t := by
    intro a _ b _ hab
    refine Finset.disjoint_left.mpr fun q hqa hqb => hab (Subtype.ext ?_)
    exact (mem a q hqa).2.over.trans (mem b q hqb).2.over.symm
  calc
    _ = ∑ q ∈ F.biUnion t, A.indicator f q := by
      rw [Finset.sum_biUnion hd]
      refine Finset.sum_congr rfl fun p _ => ?_
      letI := hm _ p.property
      change (Module.finrank K L : ℝ) * (Ideal.absNorm p.val : ℝ) ^ (-s) = _
      rw [← count_fiber (L := L) p.val (h _ p.property) s]
      refine Finset.sum_congr rfl fun q hq => ?_
      letI : q.IsPrime := (mem p q hq).1
      letI : q.LiesOver p.val := (mem p q hq).2
      exact (Set.indicator_of_mem (show q ∈ A from
        Ideal.IsMaximal.of_liesOver_isMaximal q p.val) f).symm
    _ ≤ _ := ((summable_inverse_absNorm_rpow L hs).indicator A).sum_le_tsum _
      (fun q _ => Set.indicator_nonneg (fun _ _ => Real.rpow_nonneg (Nat.cast_nonneg _) _) _)

set_option maxHeartbeats 1400000 in
lemma upper (B : Set (Ideal (𝓞 K))) (hb : B.Finite) (hm : ∀ p ∈ B, p.IsMaximal)
    (h : ∀ p : Ideal (𝓞 K), p.IsMaximal → p ∉ B →
      ∀ q : Ideal (𝓞 L), q.IsPrime → q.LiesOver p →
      q.ramificationIdx (𝓞 K) = 1 ∧ q.inertiaDeg (𝓞 K) = 1) :
    Module.finrank K L ≤ 1 := by
  let A := {p : Ideal (𝓞 K) | p.IsMaximal}
  let G := A \ B
  let D := primeDirichletSeries K
  have ht : Tendsto (fun s => D G s / -Real.log (s - 1)) (𝓝[>] 1) (𝓝 1) := by
    have ht := (tendsto_primeDirichletSeries_maximal_div_neg_log K).sub
      (NFBound.normalized (hasDirichletDensity_zero_of_finite B hm hb))
    rw [sub_zero] at ht
    apply ht.congr'
    filter_upwards [self_mem_nhdsWithin] with s hs
    have h1 : 1 < s := hs
    have hu : G ∪ B = A := Set.sdiff_union_of_subset (show B ⊆ A from fun p hp => hm p hp)
    have hd : Disjoint G B := Set.disjoint_left.mpr (fun _ hg hb => hg.2 hb)
    have he : D A s = D G s + D B s := by
      let f := fun p : Ideal (𝓞 K) => (Ideal.absNorm p : ℝ) ^ (-s)
      have hsumm := summable_inverse_absNorm_rpow K h1
      rw [show D A s = _ from _root_.tsum_subtype A f,
        show D B s = _ from _root_.tsum_subtype B f,
        show D G s = _ from _root_.tsum_subtype G f, ← hu, Set.indicator_union_of_disjoint hd]
      exact (hsumm.indicator G).tsum_add (hsumm.indicator B)
    change D A s / _ - D B s / _ = D G s / _
    rw [← sub_div, he, add_sub_cancel_right]
  have hlim := ht.const_mul (Module.finrank K L : ℝ)
  rw [mul_one] at hlim
  suffices (Module.finrank K L : ℝ) ≤ 1 by exact_mod_cast this
  apply le_of_tendsto_of_tendsto hlim (tendsto_primeDirichletSeries_maximal_div_neg_log L)
  filter_upwards [self_mem_nhdsWithin,tendsto_neg_log_sub_one_nhdsGT_one_atTop.eventually
    (eventually_gt_atTop 0)] with s hs hpos
  rw [← mul_div_assoc]
  exact div_le_div_of_nonneg_right (upper_series G (fun p hp => hp.1)
    (fun p hp => h p hp.1 hp.2) (show 1 < s from hs)) hpos.le

end NumberField.NFImage
