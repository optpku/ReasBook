/-
Copyright (c) 2026 Yankun Wang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yankun Wang
-/
module

public import NumberFields_Keune_2023.Ch15.Theorem_15_48_FiniteChange

@[expose] public noncomputable section
universe u
open scoped NumberField nonZeroDivisors IsMulCommutative Pointwise
open IsDedekindDomain Filter Topology Module
namespace NumberField.NFChebotarev
set_option backward.isDefEq.respectTransparency false
variable {K L : Type u} [Field K] [NumberField K] [Field L] [NumberField L] [Algebra K L]

open Ideal
set_option maxHeartbeats 1800000 in
lemma zero_sub {A B : Set (Ideal (𝓞 K))} (h : A ⊆ B)
    (hb : HasDirichletDensity K B 0) : HasDirichletDensity K A 0 := by
  have hn (P : Set (Ideal (𝓞 K))) (s : ℝ) : 0 ≤ primeDirichletSeries K P s :=
    tsum_nonneg fun _ => Real.rpow_nonneg (Nat.cast_nonneg _) _
  refine squeeze_zero' (Eventually.of_forall (fun s => div_nonneg (hn _ s) (hn _ s))) ?_ hb
  filter_upwards [self_mem_nhdsWithin] with s hs
  apply div_le_div_of_nonneg_right _ (hn _ s)
  have hsum := summable_inverse_absNorm_rpow K (show 1 < s from hs)
  exact Summable.tsum_le_tsum_of_inj (Set.inclusion h) (Set.inclusion_injective h)
    (fun _ _ => Real.rpow_nonneg (Nat.cast_nonneg _) _) (fun _ => le_rfl)
    (hsum.subtype A) (hsum.subtype B)

set_option maxHeartbeats 1800000 in
open scoped Classical in
lemma keep_norm {A : Set (Ideal (𝓞 L))} {d : ℝ} (ha : HasDirichletDensity L A d)
    (hm : ∀ p ∈ A, p.IsMaximal) (K : Type u) [Field K] [NumberField K] [Algebra K L] :
    HasDirichletDensity L {r | r ∈ A ∧ Ideal.absNorm r = Ideal.absNorm (r.under (𝓞 K))} d := by
  let G := {r : Ideal (𝓞 L) | r.IsMaximal ∧ absoluteResidueDegree L r = 1}
  let B := {r : Ideal (𝓞 L) | r.IsMaximal}
  let T := {r | r ∈ A ∧ Ideal.absNorm r = Ideal.absNorm (r.under (𝓞 K))}
  have hz : HasDirichletDensity L (B \ G) 0 := by
    simpa only [sub_self] using CyclicCount.density_diff L (show G ⊆ B from fun _ h => h.1)
      (hasDirichletDensity_maximalIdeals L) (hasDirichletDensity_absoluteResidueClassDegree_eq_one L)
  have hsub : A \ T ⊆ B \ G := by
    rintro r ⟨hr,hn⟩
    letI := hm r hr
    refine ⟨hm r hr,fun h => hn ⟨hr,?_⟩⟩
    letI : (r.under (𝓞 K)).IsMaximal := (Ideal.comap_isPrime _ r).isMaximal
      (Ideal.IsIntegral.comap_ne_bot _ (NeZero.ne r))
    have he := Ideal.absNorm_pow_inertiaDeg (r.under (𝓞 K)) r
    rw [NFBound.degree_one K r h.2,pow_one] at he
    exact he.symm
  have h := CyclicCount.density_diff L (show A \ T ⊆ A from fun _ h => h.1) ha (zero_sub hsub hz)
  rw [sub_zero, show A \ (A \ T) = T by
    ext; simp only [T,Set.mem_setOf_eq,Set.mem_sdiff]; tauto] at h
  exact h

set_option maxHeartbeats 1800000 in
lemma count_series {A : Set (Ideal (𝓞 L))} {B : Set (Ideal (𝓞 K))}
    (π : A → B) (hn : ∀ q : A, Ideal.absNorm q.val = Ideal.absNorm (π q).val)
    (n : ℕ) (hp : 0 < n) (hc : ∀ p, Nat.card {q : A // π q = p} = n)
    {s : ℝ} (hs : 1 < s) :
    primeDirichletSeries L A s = (n:ℝ) * primeDirichletSeries K B s := by
  let e := Equiv.sigmaFiberEquiv π
  let f : A → ℝ := fun q => (Ideal.absNorm q.val : ℝ) ^ (-s)
  have hf : Summable f := (summable_inverse_absNorm_rpow L hs).subtype A
  have he : Summable (fun x => f (e x)) := hf.comp_injective e.injective
  change (∑' q, f q) = (n:ℝ) * ∑' p : B, (Ideal.absNorm p.val : ℝ) ^ (-s)
  rw [← e.tsum_eq f, he.tsum_sigma, ← tsum_mul_left]
  refine tsum_congr fun p => ?_
  letI : Finite {q : A // π q = p} := Nat.finite_of_card_ne_zero ((hc p).trans_ne hp.ne')
  letI : Fintype {q : A // π q = p} := Fintype.ofFinite _
  rw [tsum_fintype]
  have hh := hc p
  rw [Nat.card_eq_fintype_card] at hh
  calc
    _ = ∑ _q : {q : A // π q = p}, (Ideal.absNorm p.val : ℝ) ^ (-s) := by
      refine Finset.sum_congr rfl fun q _ => ?_
      change (Ideal.absNorm q.val.val : ℝ) ^ (-s) = _
      rw [hn q.val,q.property]
    _ = _ := by rw [Finset.sum_const,Finset.card_univ,hh,nsmul_eq_mul]

set_option maxHeartbeats 1800000 in
lemma count_density {A : Set (Ideal (𝓞 L))} {B : Set (Ideal (𝓞 K))}
    (π : A → B) (hn : ∀ q : A, Ideal.absNorm q.val = Ideal.absNorm (π q).val)
    (n : ℕ) (hp : 0 < n) (hc : ∀ p, Nat.card {q : A // π q = p} = n)
    {d : ℝ} (ha : HasDirichletDensity L A d) :
    HasDirichletDensity K B (d / n) := by
  have hl : Tendsto (fun s => primeDirichletSeries K B s / -Real.log (s - 1))
      (𝓝[>] (1:ℝ)) (𝓝 (d / n)) := by
    refine ((NFBound.normalized ha).div_const (n:ℝ)).congr' ?_
    filter_upwards [self_mem_nhdsWithin] with s hs
    rw [count_series π hn n hp hc hs,mul_div_assoc,mul_div_cancel_left₀ _ (by positivity)]
  have he := hl.div (tendsto_primeDirichletSeries_maximal_div_neg_log K) one_ne_zero
  rw [div_one] at he
  refine he.congr' ?_
  filter_upwards [tendsto_neg_log_sub_one_nhdsGT_one_atTop.eventually
    (eventually_gt_atTop (0:ℝ))] with s hs
  exact div_div_div_cancel_right₀ hs.ne' _ _

end NumberField.NFChebotarev
