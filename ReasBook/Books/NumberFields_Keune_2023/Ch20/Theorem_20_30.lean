/-
Copyright (c) 2026 Yankun Wang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yankun Wang
-/
module

public import NumberFields_Keune_2023.Ch20.Notation_20_27
public import NumberFields_Keune_2023.Ch20.Proposition_20_29
public import NumberFields_Keune_2023.Ch17.AdicCompletionLocalField
public import Mathlib.RingTheory.Ideal.Quotient.HasFiniteQuotients
public import Mathlib.Analysis.Normed.Field.ProperSpace
public import Mathlib.Topology.Algebra.RestrictedProduct.TopologicalSpace
public import Mathlib.Data.Int.WithZero

/-! # Theorem 20.19 · Keune, *Number Fields* -/

@[expose] public noncomputable section
open scoped NumberField WithZero RestrictedProduct Topology NNReal
open IsDedekindDomain Filter
universe u
namespace NumberField
namespace IdeleBounds
set_option backward.isDefEq.respectTransparency false
variable (K : Type u) [Field K] [NumberField K]
local notation "V" => HeightOneSpectrum (𝓞 K)
local notation "𝔸" => AdeleRing (𝓞 K) K
local notation "𝔸f" => FiniteAdeleRing (𝓞 K) K
local notation "Mink" => (2 / Real.pi) ^ InfinitePlace.nrComplexPlaces K * Real.sqrt |(discr K : ℝ)|

lemma finite_realize (v : V) (x : v.adicCompletion K) (hx : x ≠ 0) :
    ∃ a : Kˣ, ‖FinitePlace.embedding v (a:K)‖ = ‖x‖ := by
  obtain ⟨a,ha⟩ := HeightOneSpectrum.valuation_surjective K v (Valued.v x)
  have ha0 : a ≠ 0 := fun e => hx ((map_eq_zero _).mp (by rw [← ha,e,map_zero]))
  refine ⟨Units.mk0 a ha0,?_⟩
  rw [Units.val_mk0,FinitePlace.norm_embedding',FinitePlace.norm_def,ha]

set_option maxHeartbeats 800000 in
lemma bound_principal (a : IdeleGroup K) (ha : Mink ≤ (ideleNorm K a : ℝ)) :
    ∃ b : Kˣ, (∀ w : InfinitePlace K, ‖((principalIdele K b : IdeleGroup K) : 𝔸).1 w‖ ^ w.mult ≤
        ‖(a : 𝔸).1 w‖ ^ w.mult) ∧
      ∀ v : V, ‖((principalIdele K b : IdeleGroup K) : 𝔸).2 v‖ ≤ ‖(a : 𝔸).2 v‖ := by
  let e := FinitePlace.equivHeightOneSpectrum (K:=K)
  let c (w : InfinitePlace K) := ‖(a : 𝔸).1 w‖ ^ w.mult
  let f (v : V) := ‖(a : 𝔸).2 v‖
  have ht : {p : FinitePlace K | f (e p) ≠ 1}.Finite :=
    (finite_support K a).preimage e.injective.injOn
  have hp (p : FinitePlace K) : ∃ b : Kˣ, p (b:K) = f (e p) := by
    obtain ⟨b,hb⟩ := finite_realize K (e p) _ (fin_ne K a (e p))
    exact ⟨b,(FinitePlace.norm_embedding_eq p _).symm.trans hb⟩
  have hh : Mink ≤ (∏ w, c w) * ∏ᶠ p, f (e p) := by
    rw [finprod_comp_equiv]
    rw [ideleNorm_apply,InfiniteAdeleRing.norm_def] at ha
    exact ha
  obtain ⟨b,hb,hf⟩ := exists_nonzero_le_place_bounds K c (fun p => f (e p))
    (fun w => pow_pos (norm_pos_iff.mpr (arch_ne K a w)) _) hp ht hh
  refine ⟨b,fun w => ?_,fun v => ?_⟩
  · have he : ‖((principalIdele K b : IdeleGroup K) : 𝔸).1 w‖ = w (b:K) :=
      InfinitePlace.Completion.norm_coe w ((WithAbs.equiv w.1).symm (b:K))
    rw [he]
    exact hb w
  · have h := hf (e.symm v)
    rw [FinitePlace.equivHeightOneSpectrum_symm_apply,e.apply_symm_apply] at h
    exact h

open scoped Classical in
lemma coord_le {ι : Type*} (t : Finset ι) (f : ι → ℝ) (hf : ∀ i, 1 ≤ f i)
    (i : ι) (hi : i ∈ t) : f i ≤ ∏ j ∈ t, f j := by
  rw [← Finset.prod_erase_mul _ _ hi]
  exact le_mul_of_one_le_left (zero_le_one.trans (hf i))
    (Finset.one_le_prod fun j _ => hf j)

set_option maxHeartbeats 800000 in
lemma coord_bounds (a : IdeleGroup K)
    (ha : ∀ w : InfinitePlace K, 1 ≤ ‖(a : 𝔸).1 w‖ ^ w.mult)
    (hf : ∀ v : V, 1 ≤ ‖(a : 𝔸).2 v‖) :
    (∀ w : InfinitePlace K, 1 ≤ ‖(a : 𝔸).1 w‖ ∧ ‖(a : 𝔸).1 w‖ ≤ (ideleNorm K a : ℝ)) ∧
    (∀ v : V, ‖(a : 𝔸).2 v‖ ≤ (ideleNorm K a : ℝ)) := by
  let t := (finite_support K a).toFinset
  let c (w : InfinitePlace K) := ‖(a : 𝔸).1 w‖ ^ w.mult
  let f (v : V) := ‖(a : 𝔸).2 v‖
  have eq : (ideleNorm K a : ℝ) = (∏ w, c w) * ∏ v ∈ t, f v := by
    rw [ideleNorm_apply,InfiniteAdeleRing.norm_def,
      finprod_eq_finsetProd_of_mulSupport_subset _ (s:=t)
        (fun v hv => (finite_support K a).mem_toFinset.mpr hv)]
  have hc1 : 1 ≤ ∏ w, c w := Finset.one_le_prod fun w _ => ha w
  have hf1 : 1 ≤ ∏ v ∈ t, f v := Finset.one_le_prod fun v _ => hf v
  rw [eq]
  constructor
  · intro w
    have h1 : 1 ≤ ‖(a : 𝔸).1 w‖ := by
      apply (pow_le_pow_iff_left₀ zero_le_one (norm_nonneg _) (InfinitePlace.mult_pos (w:=w)).ne').mp
      rw [one_pow]
      exact ha w
    refine ⟨h1,?_⟩
    exact (le_self_pow₀ h1 (InfinitePlace.mult_pos (w:=w)).ne').trans
      ((coord_le Finset.univ c ha w (Finset.mem_univ _)).trans
        (le_mul_of_one_le_right (zero_le_one.trans hc1) hf1))
  · intro v
    apply le_trans _ (le_mul_of_one_le_left (zero_le_one.trans hf1) hc1)
    by_cases h : f v = 1
    · exact h.le.trans hf1
    exact coord_le t f hf v ((finite_support K a).mem_toFinset.mpr h)

set_option maxHeartbeats 800000 in
lemma large_integral (v : V) (x : v.adicCompletion K) {t : ℝ}
    (hx : ‖x‖ ≤ t) (ht : t < (v.asIdeal.absNorm : ℝ)) : ‖x‖ ≤ 1 := by
  by_contra! h
  have hn : Valued.v x ≠ 0 := fun e =>
    (norm_pos_iff.mp (zero_lt_one.trans h)) ((map_eq_zero _).mp e)
  have he : ∃ k : ℤ, ‖x‖ = (v.asIdeal.absNorm : ℝ)^k := by
    rw [FinitePlace.norm_def,WithZeroMulInt.toNNReal_neg_apply _ hn,NNReal.coe_zpow]
    exact ⟨_,rfl⟩
  obtain ⟨k,hk⟩ := he
  have h1 : (1:ℝ) ≤ v.asIdeal.absNorm := by
    exact_mod_cast (NumberField.HeightOneSpectrum.one_lt_absNorm v).le
  rw [hk] at h hx
  have hk1 : 1 ≤ k := by
    by_contra! e
    exact h.not_ge (zpow_le_one_of_nonpos₀ h1 (by omega))
  exact (hx.trans_lt ht).not_ge ((zpow_one _).symm.le.trans (zpow_le_zpow_right₀ h1 hk1))

open Metric
set_option maxHeartbeats 800000 in
lemma compact_arch (w : InfinitePlace K) (r : ℝ) :
    IsCompact (closedBall (0 : w.Completion) r) := by
  obtain ⟨b,hb⟩ := arch_realize K w (t:=2) (by norm_num)
  have h : 1 < ‖b‖ := by
    by_contra! he
    have h' := pow_le_one₀ (norm_nonneg b) he (n:=w.mult)
    rw [hb] at h'
    norm_num at h'
  letI : NontriviallyNormedField w.Completion := ⟨⟨b,h⟩⟩
  letI := ProperSpace.of_nontriviallyNormedField_of_weaklyLocallyCompactSpace w.Completion
  exact isCompact_closedBall _ _

set_option maxHeartbeats 800000 in
lemma compact_fin (v : V) (r : ℝ) :
    IsCompact (closedBall (0 : v.adicCompletion K) r) := by
  letI : LocallyCompactSpace (v.adicCompletion K) := by
    letI : ValuativeRel (v.adicCompletion K) := ValuativeRel.ofValuation
      (Valued.v : Valuation (v.adicCompletion K) ℤᵐ⁰)
    letI := Ramification.adicCompletion_isNonarchimedeanLocalField v
    infer_instance
  letI := Valued.toNontriviallyNormedField (v.adicCompletion K) ℤᵐ⁰
  letI := ProperSpace.of_nontriviallyNormedField_of_weaklyLocallyCompactSpace (v.adicCompletion K)
  exact isCompact_closedBall _ _

set_option maxHeartbeats 800000 in
/-- Only finitely many finite places can require radii greater than one.
We use the principal stage of the restricted product for this compact box. -/
lemma compact_finite_box (t : ℝ) :
    ∃ B : Set 𝔸f, IsCompact B ∧ ∀ a : 𝔸f, (∀ v : V, ‖a v‖ ≤ t) → a ∈ B := by
  obtain ⟨N,hN⟩ := exists_nat_gt t
  let S := {v : V | v.asIdeal.absNorm ≤ N}ᶜ
  have hs : cofinite ≤ 𝓟 S := le_principal_iff.mpr
    (Ring.HasFiniteQuotients.finite_absNorm_heightOneSpectrum_le N).compl_mem_cofinite
  let r (v : V) : ℝ := if v ∈ S then 1 else t
  let E (v : V) := v.adicCompletion K
  let A (v : V) : Set (E v) := v.adicCompletionIntegers K
  let B := Set.univ.pi (fun v : V => closedBall (0 : v.adicCompletion K) (r v))
  have hb : IsCompact B := isCompact_univ_pi (fun v => compact_fin K v _)
  let f : B → (Πʳ v : V, [E v, A v]_[𝓟 S]) := fun x => ⟨x.1,by
    rw [eventually_principal]
    intro v hv
    apply (fin_le K v _).mp
    have h := mem_closedBall_zero_iff.mp (x.2 v (Set.mem_univ v))
    simpa only [r,if_pos hv] using h⟩
  have hf : Continuous f := by
    apply RestrictedProduct.continuous_rng_of_principal_iff_forall.mpr
    exact fun v => (continuous_apply v).comp continuous_subtype_val
  let g : B → 𝔸f := (RestrictedProduct.inclusion E A hs) ∘ f
  have hg : Continuous g := (RestrictedProduct.continuous_inclusion hs).comp hf
  letI : CompactSpace B := isCompact_iff_compactSpace.mp hb
  refine ⟨Set.range g,isCompact_range hg,?_⟩
  intro a ha
  have hB : (fun v => a v) ∈ B := by
    intro v _
    apply mem_closedBall_zero_iff.mpr
    dsimp only [r]
    split_ifs with hv
    · have hne : ¬ v.asIdeal.absNorm ≤ N := hv
      exact large_integral K v _ (ha v) (hN.trans (by exact_mod_cast lt_of_not_ge hne))
    · exact ha v
  exact ⟨⟨_,hB⟩,rfl⟩

lemma compact_adele_box (t : ℝ) :
    ∃ B : Set 𝔸, IsCompact B ∧ ∀ a : 𝔸, (∀ w, ‖a.1 w‖ ≤ t) → (∀ v, ‖a.2 v‖ ≤ t) → a ∈ B := by
  obtain ⟨B,hb,hf⟩ := compact_finite_box K t
  have hu : IsCompact (X:=InfiniteAdeleRing K)
      (Set.univ.pi fun w : InfinitePlace K => closedBall (0:w.Completion) t) :=
    isCompact_univ_pi (fun w => compact_arch K w _)
  exact ⟨_,hu.prod hb,fun a ha hc => ⟨fun w _ => mem_closedBall_zero_iff.mpr (ha w),hf _ hc⟩⟩

set_option maxHeartbeats 800000 in
lemma compact_idele_box (t : ℝ) (ht : 1 ≤ t) :
    ∃ B : Set (IdeleGroup K), IsCompact B ∧
      ∀ a : IdeleGroup K, (ideleNorm K a : ℝ) = t →
        (∀ w : InfinitePlace K, 1 ≤ ‖(a : 𝔸).1 w‖ ^ w.mult) →
        (∀ v : V, 1 ≤ ‖(a : 𝔸).2 v‖) → a ∈ B := by
  letI : T2Space 𝔸 := by
    unfold AdeleRing InfiniteAdeleRing FiniteAdeleRing
    infer_instance
  obtain ⟨B,hb,hc⟩ := compact_adele_box K t
  have he : IsCompact (B ×ˢ (MulOpposite.unop ⁻¹' B)) :=
    hb.prod (MulOpposite.opHomeomorph.symm.isCompact_preimage.mpr hb)
  refine ⟨_,Units.isClosedEmbedding_embedProduct.isCompact_preimage he,?_⟩
  intro a h ha hf
  obtain ⟨h1,h2⟩ := coord_bounds K a ha hf
  rw [h] at h1 h2
  refine ⟨hc _ (fun w => (h1 w).2) h2,hc ((a⁻¹ : IdeleGroup K) : 𝔸) ?_ ?_⟩
  · intro w
    rw [arch_inv,norm_inv]
    exact (inv_le_one_of_one_le₀ (h1 w).1).trans ht
  · intro v
    rw [fin_inv,norm_inv]
    exact (inv_le_one_of_one_le₀ (hf v)).trans ht

set_option maxHeartbeats 800000 in
lemma bounded_representative (a : IdeleGroup K) (ha : Mink ≤ (ideleNorm K a : ℝ)) :
    ∃ z : IdeleGroup K, IdeleClassGroup.mk K z = IdeleClassGroup.mk K a ∧
      (∀ w : InfinitePlace K, 1 ≤ ‖(z : 𝔸).1 w‖ ^ w.mult) ∧
      (∀ v : V, 1 ≤ ‖(z : 𝔸).2 v‖) := by
  obtain ⟨b,hb,hf⟩ := bound_principal K a ha
  refine ⟨a * (principalIdele K b)⁻¹,?_,?_,?_⟩
  · rw [map_mul,map_inv,IdeleClassGroup.mk_principalIdele,inv_one,mul_one]
  · intro w
    rw [arch_mul,arch_inv,norm_mul,norm_inv,mul_pow,inv_pow,← div_eq_mul_inv]
    exact (one_le_div (pow_pos (norm_pos_iff.mpr (arch_ne K _ w)) _)).mpr (hb w)
  · intro v
    rw [fin_mul,fin_inv,norm_mul,norm_inv,← div_eq_mul_inv]
    exact (one_le_div (norm_pos_iff.mpr (fin_ne K _ v))).mpr (hf v)

set_option maxHeartbeats 800000 in
lemma compact_fiber (t : {r : ℝ // 0 < r}) (h1 : 1 ≤ t.val) (h2 : Mink ≤ t.val) :
    IsCompact {x : IdeleClassGroup K | ideleClassGroupNorm K x = t} := by
  obtain ⟨B,hB,h⟩ := compact_idele_box K t.val h1
  have hi : IsCompact (IdeleClassGroup.mk K '' B) :=
    hB.image (show Continuous (IdeleClassGroup.mk K) from QuotientGroup.continuous_mk)
  apply hi.of_isClosed_subset (isClosed_eq (ideleClassGroupNorm_continuous K) continuous_const)
  intro x hx
  obtain ⟨a,rfl⟩ := IdeleClassGroup.mk_surjective K x
  change ideleNorm K a = t at hx
  obtain ⟨z,hz,harch,hfin⟩ := bounded_representative K a (by rwa [hx])
  exact ⟨z,h z (by rw [← ideleClassGroupNorm_mk,hz,ideleClassGroupNorm_mk,hx]) harch hfin,hz⟩

end IdeleBounds

variable (K : Type u) [Field K] [NumberField K]

set_option maxHeartbeats 800000 in
theorem compactSpace_ideleClassGroupNormKernel :
    CompactSpace (ideleClassGroupNormKernel K) := by
  let B := (2 / Real.pi) ^ InfinitePlace.nrComplexPlaces K * Real.sqrt |(discr K : ℝ)|
  let t : {r : ℝ // 0 < r} := ⟨max 1 B,lt_of_lt_of_le zero_lt_one (le_max_left _ _)⟩
  obtain ⟨a,ha⟩ := ideleClassGroupNorm_surjective K t
  have ht := IdeleBounds.compact_fiber K t (le_max_left 1 B) (le_max_right 1 B)
  have he : (ideleClassGroupNormKernel K : Set (IdeleClassGroup K)) =
      (Homeomorph.mulLeft a) ⁻¹' {x | ideleClassGroupNorm K x = t} := by
    ext x
    change ideleClassGroupNorm K x = 1 ↔ ideleClassGroupNorm K (a*x) = t
    rw [map_mul,ha,mul_eq_left]
  apply isCompact_iff_compactSpace.mp
  rw [he]
  exact (Homeomorph.mulLeft a).isCompact_preimage.mpr ht

end NumberField
