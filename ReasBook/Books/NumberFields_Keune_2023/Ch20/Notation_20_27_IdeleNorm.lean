/-
Copyright (c) 2026 Yankun Wang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yankun Wang
-/
module

public import NumberFields_Keune_2023.Ch20.Proposition_20_19_Idele
public import Mathlib.NumberTheory.NumberField.ProductFormula
public import Mathlib.Algebra.Order.Positive.Field
public import Mathlib.Tactic.Positivity

@[expose] public section

open scoped NumberField WithZero RestrictedProduct Topology

open IsDedekindDomain Filter

noncomputable section

universe u

namespace NumberField

variable (K : Type u) [Field K] [NumberField K]

set_option backward.isDefEq.respectTransparency false

namespace IdeleBounds
local notation "V" => HeightOneSpectrum (𝓞 K)
local notation "𝔸" => AdeleRing (𝓞 K) K

lemma arch_ne (a : IdeleGroup K) (w : InfinitePlace K) : (a : 𝔸).1 w ≠ 0 := by
  have e : (a : 𝔸).1 w * ((a⁻¹ : IdeleGroup K) : 𝔸).1 w = 1 :=
    congrArg (fun y : 𝔸 => y.1 w) a.val_inv
  exact left_ne_zero_of_mul_eq_one e

lemma fin_ne (a : IdeleGroup K) (v : V) : (a : 𝔸).2 v ≠ 0 := by
  have e : (a : 𝔸).2 v * ((a⁻¹ : IdeleGroup K) : 𝔸).2 v = 1 :=
    congrArg (fun y : 𝔸 => y.2 v) a.val_inv
  exact left_ne_zero_of_mul_eq_one e

lemma arch_mul (a b : IdeleGroup K) (w : InfinitePlace K) :
    ((a*b : IdeleGroup K) : 𝔸).1 w = (a : 𝔸).1 w * (b : 𝔸).1 w := rfl

lemma fin_mul (a b : IdeleGroup K) (v : V) :
    ((a*b : IdeleGroup K) : 𝔸).2 v = (a : 𝔸).2 v * (b : 𝔸).2 v := rfl

lemma arch_inv (a : IdeleGroup K) (w : InfinitePlace K) :
    ((a⁻¹ : IdeleGroup K) : 𝔸).1 w = ((a : 𝔸).1 w)⁻¹ :=
  eq_inv_of_mul_eq_one_left (congrArg (fun y : 𝔸 => y.1 w) a.inv_val)

lemma fin_inv (a : IdeleGroup K) (v : V) :
    ((a⁻¹ : IdeleGroup K) : 𝔸).2 v = ((a : 𝔸).2 v)⁻¹ :=
  eq_inv_of_mul_eq_one_left (congrArg (fun y : 𝔸 => y.2 v) a.inv_val)

lemma fin_le (v : V) (x : v.adicCompletion K) :
    ‖x‖ ≤ 1 ↔ x ∈ v.adicCompletionIntegers K :=
  Valued.toNormedField.norm_le_one_iff (x:=x)

lemma finite_support (a : IdeleGroup K) :
    (fun v : V => ‖(a : 𝔸).2 v‖).HasFiniteMulSupport := by
  change {v : V | ‖(a : 𝔸).2 v‖ ≠ 1}.Finite
  rw [← eventually_cofinite]
  filter_upwards [(a : 𝔸).2.2, ((a⁻¹ : IdeleGroup K) : 𝔸).2.2] with v h h'
  have hi : ‖((a⁻¹ : IdeleGroup K) : 𝔸).2 v‖ ≤ 1 := (fin_le K v _).mpr h'
  rw [fin_inv,norm_inv] at hi
  exact le_antisymm ((fin_le K v _).mpr h)
    ((inv_le_one₀ (norm_pos_iff.mpr (fin_ne K a v))).mp hi)

lemma inf_pos (a : IdeleGroup K) : 0 < ‖(a : 𝔸).1‖ := by
  rw [InfiniteAdeleRing.norm_def]
  exact Finset.prod_pos fun w _ => pow_pos (norm_pos_iff.mpr (arch_ne K a w)) _

lemma fin_pos (a : IdeleGroup K) : 0 < ∏ᶠ v : V, ‖(a : 𝔸).2 v‖ := by
  let t := (finite_support K a).toFinset
  rw [finprod_eq_finsetProd_of_mulSupport_subset _ (s:=t)
    (fun v hv => (finite_support K a).mem_toFinset.mpr hv)]
  exact Finset.prod_pos fun v _ => norm_pos_iff.mpr (fin_ne K a v)

end IdeleBounds
open IdeleBounds

set_option maxHeartbeats 670000 in
def ideleNorm : IdeleGroup K →* {x : ℝ // 0 < x} where
  toFun α :=
    ⟨‖(α : AdeleRing (𝓞 K) K).1‖ *
        ∏ᶠ v : HeightOneSpectrum (𝓞 K), ‖(α : AdeleRing (𝓞 K) K).2 v‖, mul_pos (inf_pos K α) (fin_pos K α)⟩
  map_one' := by
    apply Subtype.ext
    change ‖(1 : InfiniteAdeleRing K)‖ *
      (∏ᶠ v : HeightOneSpectrum (𝓞 K), ‖(1 : v.adicCompletion K)‖) = (1:ℝ)
    rw [InfiniteAdeleRing.norm_def]
    simp [show ∀ w, (1 : InfiniteAdeleRing K) w = 1 from fun _ => rfl]
  map_mul' a b := by
    apply Subtype.ext
    dsimp only
    simp only [InfiniteAdeleRing.norm_def,arch_mul,fin_mul,norm_mul,mul_pow,
      Finset.prod_mul_distrib,finprod_mul_distrib (finite_support K a) (finite_support K b)]
    exact mul_mul_mul_comm _ _ _ _

lemma ideleNorm_apply (α : IdeleGroup K) :
    (ideleNorm K α : ℝ) =
      ‖(α : AdeleRing (𝓞 K) K).1‖ *
        ∏ᶠ v : HeightOneSpectrum (𝓞 K), ‖(α : AdeleRing (𝓞 K) K).2 v‖ :=
  rfl

set_option maxHeartbeats 670000 in
/-- The content of a principal idèle is `1`: this is the product formula `∏_𝔭 ‖x‖_𝔭 = 1` in the
form `ideleNorm K (principalIdele K x) = 1` for `x ∈ Kˣ`. -/
theorem ideleNorm_principalIdele (x : Kˣ) : ideleNorm K (principalIdele K x) = 1 :=
  by
    apply Subtype.ext
    change ‖algebraMap K (InfiniteAdeleRing K) (x:K)‖ *
      (∏ᶠ v : HeightOneSpectrum (𝓞 K), ‖FinitePlace.embedding v (x:K)‖) = (1:ℝ)
    rw [InfiniteAdeleRing.coe_norm_eq_abs_norm,← InfinitePlace.prod_eq_abs_norm]
    have he := prod_abs_eq_one x.ne_zero
    rw [← finprod_comp_equiv FinitePlace.equivHeightOneSpectrum.symm] at he
    simpa only [FinitePlace.equivHeightOneSpectrum_symm_apply] using he

namespace IdeleBounds
open InfinitePlace
set_option maxHeartbeats 670000 in
lemma arch_realize (w : InfinitePlace K) {t : ℝ} (ht : 0 < t) :
    ∃ b : w.Completion, ‖b‖ ^ w.mult = t := by
  rcases w.isReal_or_isComplex with h|h
  · let e := Completion.ringEquivRealOfIsReal h
    have hi : Isometry e := (Completion.isometryEquivRealOfIsReal h).isometry
    obtain ⟨x,hx⟩ := e.surjective t
    exact ⟨x,by rw [← hi.norm_map_of_map_zero (map_zero e),hx,Real.norm_eq_abs,
      abs_of_pos ht,show w.mult = 1 from mult_isReal ⟨w,h⟩,pow_one]⟩
  · let e := Completion.ringEquivComplexOfIsComplex h
    have hi : Isometry e := (Completion.isometryEquivComplexOfIsComplex h).isometry
    obtain ⟨x,hx⟩ := e.surjective (Real.sqrt t)
    exact ⟨x,by rw [← hi.norm_map_of_map_zero (map_zero e),hx,Complex.norm_real,
      Real.norm_eq_abs,abs_of_nonneg (Real.sqrt_nonneg _),
      show w.mult = 2 from mult_isComplex ⟨w,h⟩,Real.sq_sqrt ht.le]⟩
end IdeleBounds

set_option maxHeartbeats 670000 in
/-- The content homomorphism is surjective by concentration at one infinite place. -/
theorem ideleNorm_surjective : Function.Surjective (ideleNorm K) := by
  classical
  intro t
  let w : InfinitePlace K := Classical.arbitrary _
  obtain ⟨b,hb⟩ := arch_realize K w t.2
  let x : InfiniteAdeleRing K := Function.update (fun v : InfinitePlace K => (1:v.Completion)) w b
  have hx : ‖x‖ = t.val := by
    rw [InfiniteAdeleRing.norm_def,Finset.prod_eq_single_of_mem w (Finset.mem_univ _)]
    · simpa only [x,Function.update_self] using hb
    · intro v _ hv
      simp [x,Function.update_of_ne hv]
  have hu : IsUnit x := by
    by_contra h
    exact t.2.ne' (hx.symm.trans (InfiniteAdeleRing.norm_eq_zero_of_not_isUnit h))
  let a : IdeleGroup K :=
    ⟨(x,1),((↑(hu.unit⁻¹) : InfiniteAdeleRing K),1),
      Prod.ext hu.unit.val_inv (one_mul _),Prod.ext hu.unit.inv_val (one_mul _)⟩
  refine ⟨a,Subtype.ext ?_⟩
  change ‖x‖ * (∏ᶠ v : HeightOneSpectrum (𝓞 K), ‖(1 : v.adicCompletion K)‖) = t.val
  simp [hx]

namespace IdeleBounds
local notation "V" => HeightOneSpectrum (𝓞 K)
local notation "𝔸" => AdeleRing (𝓞 K) K

set_option maxHeartbeats 670000 in
lemma near_one :
    ∀ᶠ a : IdeleGroup K in 𝓝 1, ∀ v : V, ‖(a : 𝔸).2 v‖ = 1 := by
  let S : Set (FiniteAdeleRing (𝓞 K) K) := {y | ∀ v : V, y v ∈ v.adicCompletionIntegers K}
  have ho : IsOpen S := RestrictedProduct.isOpen_forall_mem
    (A:=fun v : V => (v.adicCompletionIntegers K : Set (v.adicCompletion K)))
    (fun _ => Valued.isOpen_valuationSubring _)
  have hc : Continuous (fun a : IdeleGroup K => (a : 𝔸).2) := continuous_snd.comp Units.continuous_val
  have hi : Continuous (fun a : IdeleGroup K => ((a⁻¹ : IdeleGroup K) : 𝔸).2) :=
    continuous_snd.comp Units.continuous_coe_inv
  have h1 : (1 : FiniteAdeleRing (𝓞 K) K) ∈ S := fun v => (v.adicCompletionIntegers K).one_mem
  filter_upwards [(ho.preimage hc).mem_nhds (x:=(1:IdeleGroup K)) h1,
    (ho.preimage hi).mem_nhds (x:=(1:IdeleGroup K)) (by simp only [Set.mem_preimage,inv_one];exact h1)]
    with a ha ha' v
  have h : ‖((a⁻¹ : IdeleGroup K) : 𝔸).2 v‖ ≤ 1 := (fin_le K v _).mpr (ha' v)
  rw [fin_inv,norm_inv] at h
  exact le_antisymm ((fin_le K v _).mpr (ha v))
    ((inv_le_one₀ (norm_pos_iff.mpr (fin_ne K a v))).mp h)

lemma arch_continuous : Continuous (fun a : IdeleGroup K => ‖(a : 𝔸).1‖) := by
  simp only [InfiniteAdeleRing.norm_def]
  refine continuous_finsetProd _ fun w _ => Continuous.pow (Continuous.norm ?_) _
  exact (continuous_apply w).comp (continuous_fst.comp Units.continuous_val)

end IdeleBounds

set_option maxHeartbeats 670000 in
/-- Near the identity the finite components are all units, so only the infinite factors vary. -/
theorem ideleNorm_continuous : Continuous (ideleNorm K) := by
  letI : ContinuousMul {x : ℝ // 0 < x} :=
    ⟨(continuous_subtype_val.comp continuous_fst |>.mul
      (continuous_subtype_val.comp continuous_snd)).subtype_mk fun p => mul_pos p.1.2 p.2.2⟩
  apply continuous_of_continuousAt_one
  have h : ContinuousAt (fun a : IdeleGroup K => (ideleNorm K a : ℝ)) 1 := by
    apply (arch_continuous K).continuousAt.congr
    filter_upwards [near_one K] with a ha
    rw [ideleNorm_apply,finprod_eq_one_of_forall_eq_one ha,mul_one]
  exact Topology.IsInducing.subtypeVal.continuousAt_iff.mpr h

end NumberField
