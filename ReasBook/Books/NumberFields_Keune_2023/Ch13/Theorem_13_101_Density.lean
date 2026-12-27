/-
Copyright (c) 2026 Yankun Wang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yankun Wang
-/
module

public import NumberFields_Keune_2023.Ch8.Proposition_8_93
public import NumberFields_Keune_2023.Ch8.Remark_8_89_DirichletDensity

@[expose] public noncomputable section
universe u
open scoped NumberField nonZeroDivisors Topology
open IsDedekindDomain Filter
namespace NumberField.NFBound
set_option backward.isDefEq.respectTransparency false
variable {K L : Type u} [Field K] [Field L] [NumberField K] [NumberField L]
  [Algebra K L] [FiniteDimensional K L]

lemma degree_one (K : Type u) [Field K] [NumberField K] [Algebra K L]
    (q : Ideal (𝓞 L)) [q.IsMaximal] (h : absoluteResidueDegree L q = 1) :
    q.inertiaDeg (𝓞 K) = 1 := by
  change q.inertiaDeg ℤ = 1 at h
  rw [Ideal.inertiaDeg_tower (R := ℤ) (q.under (𝓞 K)) q] at h
  exact Nat.eq_one_of_dvd_one ⟨_, h.symm.trans (Nat.mul_comm _ _)⟩

set_option maxHeartbeats 1400000 in
lemma comparison (P : Set (Ideal (𝓞 K))) (G : Set (Ideal (𝓞 L)))
    (hg : ∀ q ∈ G, q.IsMaximal ∧ absoluteResidueDegree L q = 1 ∧ q.under (𝓞 K) ∈ P)
    {s : ℝ} (hs : 1 < s) :
    primeDirichletSeries L G s ≤
      (Module.finrank K L : ℝ) * primeDirichletSeries K P s := by
  let a (q : G) : P := ⟨q.val.under (𝓞 K), (hg _ q.property).2.2⟩
  let f (q : G) := (Ideal.absNorm q.val : ℝ) ^ (-s)
  let g (p : P) := (Ideal.absNorm p.val : ℝ) ^ (-s)
  have hf (q : G) : f q = g (a q) := by
    letI : q.val.IsMaximal := (hg _ q.property).1
    letI : (a q).val.IsMaximal := (Ideal.comap_isPrime _ q.val).isMaximal
      (Ideal.IsIntegral.comap_ne_bot (𝓞 K) (NeZero.ne q.val))
    letI : q.val.LiesOver (a q).val := ⟨rfl⟩
    have he := Ideal.absNorm_pow_inertiaDeg (a q).val q.val
    rw [degree_one K q.val (hg _ q.property).2.1, pow_one] at he
    unfold f g
    rw [he]
  change (∑' q, f q) ≤ _ * ∑' p, g p
  apply le_of_tendsto ((summable_inverse_absNorm_rpow L hs).subtype G).hasSum
  refine Eventually.of_forall fun F => ?_
  letI : NoZeroSMulDivisors (𝓞 K) (𝓞 L) := ⟨by
    intro r x h
    rw [Algebra.smul_def, mul_eq_zero] at h
    exact h.imp_left (fun e => (IsFractionRing.injective (𝓞 K) K) (by
      apply (algebraMap K L).injective
      rw [← IsScalarTower.algebraMap_apply, IsScalarTower.algebraMap_apply (𝓞 K) (𝓞 L) L, e, map_zero, map_zero, map_zero]))⟩
  have hcard (p : P) (hp : p ∈ F.image a) :
      ((F.filter fun q => a q = p).card : ℝ) ≤ (Module.finrank K L : ℝ) := by
    obtain ⟨q, _, rfl⟩ := Finset.mem_image.mp hp
    letI : q.val.IsMaximal := (hg _ q.property).1
    have h0 : (a q).val ≠ ⊥ := Ideal.IsIntegral.comap_ne_bot (𝓞 K) (NeZero.ne q.val)
    letI : (a q).val.IsMaximal := (Ideal.comap_isPrime _ q.val).isMaximal h0
    have hsub (b : G) (hb : b ∈ F.filter (fun b => a b = a q)) :
        b.val ∈ IsDedekindDomain.primesOverFinset (a q).val (𝓞 L) := by
      exact (IsDedekindDomain.mem_primesOverFinset_iff h0 _).mpr ⟨(hg _ b.property).1.isPrime,
        ⟨congrArg Subtype.val (Finset.mem_filter.mp hb).2.symm⟩⟩
    exact_mod_cast (Finset.card_le_card_of_injOn Subtype.val hsub
      Subtype.val_injective.injOn).trans (Ideal.card_primesOverFinset_le_finrank (𝓞 L) K L h0)
  have hn (p : P) : 0 ≤ g p := Real.rpow_nonneg (Nat.cast_nonneg _) _
  calc
    ∑ q ∈ F, f q = ∑ p ∈ F.image a, ∑ q ∈ F.filter (fun b => a b = p), f q :=
      (Finset.sum_fiberwise_of_maps_to (fun _ hq => Finset.mem_image_of_mem a hq) f).symm
    _ ≤ ∑ p ∈ F.image a, (Module.finrank K L : ℝ) * g p := by
      refine Finset.sum_le_sum fun p hp => ?_
      calc
        _ = ∑ _q ∈ F.filter (fun b => a b = p), g p :=
          Finset.sum_congr rfl fun q hq => by rw [hf, (Finset.mem_filter.mp hq).2]
        _ = ((F.filter (fun q => a q = p)).card : ℝ) * g p := by simp [nsmul_eq_mul]
        _ ≤ _ := mul_le_mul_of_nonneg_right (hcard p hp) (hn p)
    _ ≤ _ := by
      rw [← Finset.mul_sum]
      exact mul_le_mul_of_nonneg_left (((summable_inverse_absNorm_rpow K hs).subtype P).sum_le_tsum
        _ (fun p _ => hn p)) (Nat.cast_nonneg _)

lemma normalized {P : Set (Ideal (𝓞 K))} {δ : ℝ} (h : HasDirichletDensity K P δ) :
    Tendsto (fun s => primeDirichletSeries K P s / -Real.log (s - 1)) (𝓝[>] 1) (𝓝 δ) := by
  unfold HasDirichletDensity at h
  have t := h.mul (tendsto_primeDirichletSeries_maximal_div_neg_log K)
  rw [mul_one] at t
  apply t.congr'
  filter_upwards [(primeDirichletSeries_maximal_tendsto_atTop K).eventually (eventually_gt_atTop 0)]
    with s hs
  exact div_mul_div_cancel₀ hs.ne'

set_option maxHeartbeats 1400000 in
open scoped Classical in
lemma lower (P : Set (Ideal (𝓞 K))) {δ : ℝ} (hd : HasDirichletDensity K P δ)
    (B : Set (Ideal (𝓞 L))) (hb : B.Finite) (hm : ∀ q ∈ B, q.IsMaximal)
    (hg : ∀ q : Ideal (𝓞 L), q.IsMaximal → absoluteResidueDegree L q = 1 →
      q ∉ B → q.under (𝓞 K) ∈ P) :
    1 ≤ (Module.finrank K L : ℝ) * δ := by
  let G := {q : Ideal (𝓞 L) | q.IsMaximal ∧ absoluteResidueDegree L q = 1}
  have t := (normalized (hasDirichletDensity_zero_of_finite B hm hb)).add
    ((normalized hd).const_mul (Module.finrank K L : ℝ))
  rw [zero_add] at t
  apply le_of_tendsto_of_tendsto (normalized
    (hasDirichletDensity_absoluteResidueClassDegree_eq_one L)) t
  filter_upwards [self_mem_nhdsWithin, tendsto_neg_log_sub_one_nhdsGT_one_atTop.eventually
    (eventually_gt_atTop 0)] with s hs hpos
  have h1 : 1 < s := hs
  have he := comparison P (G \ B) (fun q h =>
    ⟨h.1.1,h.1.2,hg q h.1.1 h.1.2 h.2⟩) h1
  have hsumm := summable_inverse_absNorm_rpow L h1
  have hi : primeDirichletSeries L G s ≤ primeDirichletSeries L B s +
      primeDirichletSeries L (G \ B) s := by
    let f := fun q : Ideal (𝓞 L) => (Ideal.absNorm q : ℝ) ^ (-s)
    rw [show primeDirichletSeries L G s = _ from _root_.tsum_subtype G f,
        show primeDirichletSeries L B s = _ from _root_.tsum_subtype B f,
        show primeDirichletSeries L (G \ B) s = _ from _root_.tsum_subtype (G \ B) f]
    unfold f
    rw [← (hsumm.indicator B).tsum_add (hsumm.indicator (G \ B))]
    refine (hsumm.indicator G).tsum_le_tsum (fun q => ?_)
      ((hsumm.indicator B).add (hsumm.indicator (G \ B)))
    have hn : 0 ≤ (Ideal.absNorm q : ℝ) ^ (-s) := Real.rpow_nonneg (Nat.cast_nonneg _) _
    by_cases hq : q ∈ G <;> by_cases h : q ∈ B <;>
      simp [Set.indicator, hq, h, hn]
  rw [← mul_div_assoc, ← add_div]
  exact div_le_div_of_nonneg_right (hi.trans (add_le_add_right he _)) hpos.le

end NumberField.NFBound
