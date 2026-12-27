/-
Copyright (c) 2026 Yankun Wang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yankun Wang
-/
module

public import NumberFields_Keune_2023.Ch11.Lemma_11_39
public import Mathlib.Algebra.Group.TypeTags.Basic
import Mathlib.RingTheory.Ideal.IsPrincipal

/-! # Lemma 11.26 · Keune, *Number Fields* -/

@[expose] public section

noncomputable section

open Filter Topology MonoidWithZeroHom.ValueGroup₀
open scoped WithZero

universe u

namespace ValuationSubring

variable {F : Type u} [Field F] [ValuativeRel F] [UniformSpace F] [IsUniformAddGroup F]
  [IsNonarchimedeanLocalField F]
variable (v : Valuation F ℤᵐ⁰) [v.Compatible] {p : ℕ} [Fact p.Prime]
  [CharP (IsLocalRing.ResidueField v.valuationSubring) p]

/-- A higher principal unit, regarded as a principal unit. -/
def principalUnitOfHigher (m : ℕ) (hm : m ≠ 0)
    (α : v.valuationSubring.higherPrincipalUnitGroup m) : v.valuationSubring.principalUnitGroup :=
  ⟨α.val, higherPrincipalUnitGroup_le_principalUnitGroup v.valuationSubring
    (Nat.one_le_iff_ne_zero.mpr hm) α.property⟩

set_option maxHeartbeats 1400000 in
private theorem isClosed_ideal_image (I : Ideal v.valuationSubring) :
    IsClosed {x : F | ∃ a ∈ I, (a : F) = x} := by
  have he := (Valuation.isEquiv_iff_valuationSubring v (ValuativeRel.valuation F)).mp
    (ValuativeRel.isEquiv v (ValuativeRel.valuation F))
  letI : IsDiscreteValuationRing v.valuationSubring := by
    rw [he]
    change IsDiscreteValuationRing (Valuation.integer (ValuativeRel.valuation F))
    infer_instance
  have hcomp : IsCompact (v.valuationSubring : Set F) := by
    rw [he]
    exact IsNonarchimedeanLocalField.isCompact_closedBall F 1
  let b := Submodule.IsPrincipal.generator I
  have hb : Ideal.span {b} = I := Ideal.span_singleton_generator I
  have hset : {x : F | ∃ a ∈ I, (a : F) = x} =
      (fun x : F => x * (b : F)) '' (v.valuationSubring : Set F) := by
    ext x
    constructor
    · rintro ⟨a,ha,rfl⟩
      rw [← hb] at ha
      obtain ⟨c,hc⟩ := Ideal.mem_span_singleton'.mp ha
      exact ⟨c,c.property,by exact congrArg Subtype.val hc⟩
    · rintro ⟨c,hc,rfl⟩
      let c' : v.valuationSubring := ⟨c,hc⟩
      refine ⟨c' * b, ?_, rfl⟩
      rw [← hb]
      exact Ideal.mem_span_singleton'.mpr ⟨c', rfl⟩
  rw [hset]
  exact (hcomp.image (continuous_id.mul continuous_const)).isClosed

set_option maxHeartbeats 1400000 in
/-- Taking a p-adic power preserves the fixed higher principal unit group. -/
theorem principalUnitPadicPow_mem_higher (m : ℕ) (hm : m ≠ 0) (z : ℤ_[p])
    (α : v.valuationSubring.higherPrincipalUnitGroup m) :
    (principalUnitGroup.zpow v z (principalUnitOfHigher v m hm α) : Fˣ) ∈
      v.valuationSubring.higherPrincipalUnitGroup m := by
  let β := principalUnitGroup.zpow v z (principalUnitOfHigher v m hm α)
  have hclosed := isClosed_ideal_image v (IsLocalRing.maximalIdeal v.valuationSubring ^ m)
  have hlim := principalUnitGroup.zpow_spec_tendsto v z (principalUnitOfHigher v m hm α)
  have hlim' := hlim.sub (tendsto_const_nhds (x := (1 : F)))
  have hmemb : ∀ᶠ n in atTop,
      ((α : Fˣ) : F) ^ (z.appr n : ℤ) - 1 ∈
        {x : F | ∃ a ∈ IsLocalRing.maximalIdeal v.valuationSubring ^ m, (a : F) = x} := by
    apply Eventually.of_forall
    intro n
    have h := (α ^ (z.appr n : ℤ)).property
    obtain ⟨_,a,ha,he⟩ := h
    refine ⟨a,ha,?_⟩
    have he' : (a : F) = (((α ^ (z.appr n : ℤ) :
          v.valuationSubring.higherPrincipalUnitGroup m) : Fˣ) : F) - 1 := by rw [he, add_sub_cancel_left]
    simpa only [Subgroup.coe_zpow, Units.val_zpow_eq_zpow_val] using he'
  have hfinal := hclosed.mem_of_tendsto hlim' (by simpa only [principalUnitOfHigher] using hmemb)
  obtain ⟨a,ha,he⟩ := hfinal
  refine ⟨v.valuationSubring.principal_units_le_units β.property,a,ha,?_⟩
  exact (sub_eq_iff_eq_add.mp he.symm).trans (add_comm _ _)

def higherPrincipalUnitGroupPadicPow (m : ℕ) (hm : m ≠ 0) (z : ℤ_[p])
    (α : v.valuationSubring.higherPrincipalUnitGroup m) :
    v.valuationSubring.higherPrincipalUnitGroup m :=
  ⟨(principalUnitGroup.zpow v z (principalUnitOfHigher v m hm α) : Fˣ),
    principalUnitPadicPow_mem_higher v m hm z α⟩

set_option maxHeartbeats 1400000 in
private theorem val_zpow_sub_zpow_le (x y : F) (hx : v x = 1) (hy : v y = 1) (n : ℤ) :
    v (x ^ n - y ^ n) ≤ v (x - y) := by
  have hy0 : y ≠ 0 := fun h => by simp [h] at hy
  have hxy : v (x / y) = 1 := by rw [map_div₀, hx, hy, div_one]
  have h₁ : x ^ n - y ^ n = ((x / y) ^ n - 1) * y ^ n := by
    rw [sub_mul, one_mul, div_zpow, div_mul_cancel₀ _ (zpow_ne_zero _ hy0)]
  have h₂ : x / y - 1 = (x-y)/y := by field_simp
  rw [h₁,map_mul,map_zpow₀,hy,one_zpow,mul_one]
  have h := valuation_zpow_sub_one_le v _ hxy n
  rwa [h₂,map_div₀,hy,div_one] at h

set_option maxHeartbeats 1400000 in
private theorem tendsto_mixed_pow_error
    {a : ℕ → v.valuationSubring.principalUnitGroup}
    {b : v.valuationSubring.principalUnitGroup} (hb : Tendsto a atTop (𝓝 b))
    (k : ℕ → ℤ) :
    Tendsto (fun n => (((a n : Fˣ) : F) ^ k n - ((b : Fˣ) : F) ^ k n))
      atTop (𝓝 0) := by
  have hcoe : Continuous (fun x : v.valuationSubring.principalUnitGroup => ((x : Fˣ) : F)) :=
    Units.continuous_val.comp continuous_subtype_val
  have hf := (hcoe.continuousAt.tendsto.comp hb).sub
    (tendsto_const_nhds (x := ((b : Fˣ) : F)))
  have hf' : Tendsto (fun n => ((a n : Fˣ) : F) - ((b : Fˣ) : F)) atTop (𝓝 0) := by
    simpa only [Function.comp_def, sub_self] using hf
  refine (v.hasBasis_nhds_zero).tendsto_right_iff.mpr ?_
  intro γ _
  filter_upwards [(v.hasBasis_nhds_zero).tendsto_right_iff.mp hf' γ trivial] with n hn
  change v.restrict _ < γ.val at hn ⊢
  rw [v.restrict_lt_iff_lt_embedding] at hn ⊢
  apply lt_of_le_of_lt _ hn
  have ha : v ((a n : Fˣ) : F) = 1 :=
    (Valuation.mem_unitGroup_iff F v (a n : Fˣ)).mp
      (v.valuationSubring.principal_units_le_units (a n).property)
  have hb' : v ((b : Fˣ) : F) = 1 :=
    (Valuation.mem_unitGroup_iff F v (b : Fˣ)).mp (v.valuationSubring.principal_units_le_units b.property)
  exact val_zpow_sub_zpow_le v _ _ ha hb' _

set_option maxHeartbeats 1400000 in
private theorem pow_comp_padic (z w : ℤ_[p]) (a : v.valuationSubring.principalUnitGroup) :
    principalUnitGroup.zpow v z (principalUnitGroup.zpow v w a) =
      principalUnitGroup.zpow v (z*w) a := by
  let A := v.valuationSubring.principalUnitGroup
  let b := principalUnitGroup.zpow v w a
  let f : ℕ → A := fun n => a ^ (w.appr n : ℤ)
  have hf : Tendsto f atTop (𝓝 b) :=
    principalUnitGroup_tendsto_zpow v a (tendsto_appr w)
  have hdiff := tendsto_mixed_pow_error v hf (fun n => (z.appr n : ℤ))
  have hlim := principalUnitGroup.zpow_spec_tendsto v z b
  have hmix := hdiff.add hlim
  have hmix' : Tendsto (fun n => ((a : Fˣ) : F) ^ ((w.appr n : ℤ) * (z.appr n : ℤ)))
      atTop (𝓝 (((principalUnitGroup.zpow v z b : A) : Fˣ) : F)) := by
    simpa only [sub_add_cancel, zero_add, f, Subgroup.coe_zpow, Units.val_zpow_eq_zpow_val, ← zpow_mul] using hmix
  have hzw : Tendsto (fun n => (Int.cast ((w.appr n : ℤ) * (z.appr n : ℤ)) : ℤ_[p]))
      atTop (𝓝 (z*w)) := by
    simpa only [Int.cast_mul, mul_comm] using (tendsto_appr w).mul (tendsto_appr z)
  have hp := principalUnitGroup_tendsto_zpow v a
    (zₙ := fun n => (w.appr n : ℤ) * (z.appr n : ℤ)) hzw
  have hfld := (Units.continuous_val.comp
    (continuous_subtype_val : Continuous (fun x : A => (x : Fˣ)))).continuousAt.tendsto.comp hp
  have heq := tendsto_nhds_unique hmix'
    (by simpa only [Function.comp_def, Subgroup.coe_zpow, Units.val_zpow_eq_zpow_val] using hfld :
      Tendsto (fun n => ((a : Fˣ) : F) ^ ((w.appr n : ℤ) * (z.appr n : ℤ)))
        atTop (𝓝 (((principalUnitGroup.zpow v (z*w) a : A) : Fˣ) : F)))
  exact Subtype.ext (Units.ext heq)

private theorem pow_int_padic (k : ℤ) (a : v.valuationSubring.principalUnitGroup) :
    principalUnitGroup.zpow v (k : ℤ_[p]) a = a ^ k :=
  tendsto_nhds_unique (principalUnitGroup_tendsto_zpow v a
    (show Tendsto (fun _ : ℕ => (k : ℤ_[p])) atTop (𝓝 (k : ℤ_[p])) from tendsto_const_nhds)) tendsto_const_nhds

private theorem pow_mul_padic (z : ℤ_[p]) (a b : v.valuationSubring.principalUnitGroup) :
    principalUnitGroup.zpow v z (a*b) = principalUnitGroup.zpow v z a * principalUnitGroup.zpow v z b := by
  have hab := principalUnitGroup_tendsto_zpow v (a*b) (tendsto_appr z)
  have ha := principalUnitGroup_tendsto_zpow v a (tendsto_appr z)
  have hb := principalUnitGroup_tendsto_zpow v b (tendsto_appr z)
  have hprod := ha.mul hb
  exact tendsto_nhds_unique hab (by simpa only [mul_zpow] using hprod)

set_option maxHeartbeats 1400000 in
private theorem pow_add_padic (z w : ℤ_[p]) (a : v.valuationSubring.principalUnitGroup) :
    principalUnitGroup.zpow v (z+w) a = principalUnitGroup.zpow v z a * principalUnitGroup.zpow v w a := by
  have h : Tendsto (fun n => (Int.cast ((z.appr n : ℤ) + (w.appr n : ℤ)) : ℤ_[p])) atTop (𝓝 (z+w)) := by
    simpa only [Int.cast_add] using (tendsto_appr z).add (tendsto_appr w)
  have hsum := principalUnitGroup_tendsto_zpow v a
    (zₙ := fun n => (z.appr n : ℤ) + (w.appr n : ℤ)) h
  have hz := principalUnitGroup_tendsto_zpow v a (tendsto_appr z)
  have hw := principalUnitGroup_tendsto_zpow v a (tendsto_appr w)
  exact tendsto_nhds_unique hsum (by simpa only [zpow_add] using hz.mul hw)

set_option maxHeartbeats 1400000 in
abbrev higherPrincipalUnitGroupModule (m : ℕ) (hm : m ≠ 0) :
    Module ℤ_[p] (Additive (v.valuationSubring.higherPrincipalUnitGroup m)) where
  smul := fun z a ↦ Additive.ofMul (higherPrincipalUnitGroupPadicPow v m hm z a.toMul)
  one_smul := by
    intro a
    change higherPrincipalUnitGroupPadicPow v m hm 1 a.toMul = a.toMul
    apply Subtype.ext
    have h := pow_int_padic v 1 (principalUnitOfHigher v m hm a.toMul)
    simpa only [Int.cast_one, zpow_one, principalUnitOfHigher, higherPrincipalUnitGroupPadicPow] using
      congrArg (fun x : v.valuationSubring.principalUnitGroup => (x : Fˣ)) h
  mul_smul := by
    intro z w a
    change higherPrincipalUnitGroupPadicPow v m hm (z*w) a.toMul =
      higherPrincipalUnitGroupPadicPow v m hm z (higherPrincipalUnitGroupPadicPow v m hm w a.toMul)
    apply Subtype.ext
    change (principalUnitGroup.zpow v (z*w) (principalUnitOfHigher v m hm a.toMul) : Fˣ) =
      (principalUnitGroup.zpow v z
        (principalUnitGroup.zpow v w (principalUnitOfHigher v m hm a.toMul)) : Fˣ)
    exact congrArg (fun x : v.valuationSubring.principalUnitGroup => (x : Fˣ))
      (pow_comp_padic v z w (principalUnitOfHigher v m hm a.toMul)).symm
  smul_zero := by
    intro z
    change higherPrincipalUnitGroupPadicPow v m hm z 1 = 1
    apply Subtype.ext
    have h := principalUnitGroup_tendsto_zpow v (1 : v.valuationSubring.principalUnitGroup) (tendsto_appr z)
    have he : principalUnitGroup.zpow v z (1 : v.valuationSubring.principalUnitGroup) = 1 :=
      tendsto_nhds_unique (by simpa only [one_zpow] using h) tendsto_const_nhds
    change (principalUnitGroup.zpow v z (1 : v.valuationSubring.principalUnitGroup) : Fˣ) = (1 : Fˣ)
    exact congrArg (fun x : v.valuationSubring.principalUnitGroup => (x : Fˣ)) he
  smul_add := by
    intro z a b
    change higherPrincipalUnitGroupPadicPow v m hm z (a.toMul*b.toMul) = _
    apply Subtype.ext
    change (principalUnitGroup.zpow v z
      (principalUnitOfHigher v m hm a.toMul * principalUnitOfHigher v m hm b.toMul) : Fˣ) =
      (principalUnitGroup.zpow v z (principalUnitOfHigher v m hm a.toMul) : Fˣ) *
      (principalUnitGroup.zpow v z (principalUnitOfHigher v m hm b.toMul) : Fˣ)
    exact congrArg (fun x : v.valuationSubring.principalUnitGroup => (x : Fˣ))
      (pow_mul_padic v z (principalUnitOfHigher v m hm a.toMul)
        (principalUnitOfHigher v m hm b.toMul))
  add_smul := by
    intro z w a
    change higherPrincipalUnitGroupPadicPow v m hm (z+w) a.toMul = _
    apply Subtype.ext
    change (principalUnitGroup.zpow v (z+w) (principalUnitOfHigher v m hm a.toMul) : Fˣ) =
      (principalUnitGroup.zpow v z (principalUnitOfHigher v m hm a.toMul) : Fˣ) *
      (principalUnitGroup.zpow v w (principalUnitOfHigher v m hm a.toMul) : Fˣ)
    exact congrArg (fun x : v.valuationSubring.principalUnitGroup => (x : Fˣ))
      (pow_add_padic v z w (principalUnitOfHigher v m hm a.toMul))
  zero_smul := by
    intro a
    change higherPrincipalUnitGroupPadicPow v m hm 0 a.toMul = 1
    apply Subtype.ext
    change (principalUnitGroup.zpow v 0 (principalUnitOfHigher v m hm a.toMul) : Fˣ) = (1 : Fˣ)
    have h : principalUnitGroup.zpow v (0 : ℤ_[p]) (principalUnitOfHigher v m hm a.toMul) = 1 := by
      simpa only [Int.cast_zero, zpow_zero] using pow_int_padic v 0 (principalUnitOfHigher v m hm a.toMul)
    exact congrArg (fun x : v.valuationSubring.principalUnitGroup => (x : Fˣ)) h

/-- The module action is exponentiation. -/
theorem higherPrincipalUnitGroupModule_smul_apply (m : ℕ) (hm : m ≠ 0)
    (z : ℤ_[p]) (α : v.valuationSubring.higherPrincipalUnitGroup m) :
    (higherPrincipalUnitGroupModule (p := p) v m hm).smul z (Additive.ofMul α) =
      Additive.ofMul (higherPrincipalUnitGroupPadicPow v m hm z α) := rfl

set_option maxHeartbeats 1400000 in
/-- The defining limit of the action uses any integer sequence converging in `ℤ_[p]`. -/
theorem higherPrincipalUnitGroupModule_spec (m : ℕ) (hm : m ≠ 0)
    (z : ℤ_[p]) (α : v.valuationSubring.higherPrincipalUnitGroup m) {zₙ : ℕ → ℤ}
    (hz : Tendsto (fun n ↦ (zₙ n : ℤ_[p])) atTop (𝓝 z)) :
    Tendsto (fun n : ℕ ↦ (α : Fˣ) ^ zₙ n) atTop
      (𝓝 (((higherPrincipalUnitGroupModule (p := p) v m hm).smul z
        (Additive.ofMul α)).toMul : Fˣ)) := by
  rw [higherPrincipalUnitGroupModule_smul_apply]
  change Tendsto (fun n : ℕ ↦ (α : Fˣ) ^ zₙ n) atTop
    (𝓝 (principalUnitGroup.zpow v z (principalUnitOfHigher v m hm α) : Fˣ))
  have h := principalUnitGroup_tendsto_zpow v (principalUnitOfHigher v m hm α) hz
  simpa only [Function.comp_def, Subgroup.coe_zpow, principalUnitOfHigher] using
    (continuous_subtype_val.tendsto _).comp h

/-- An ordinary integer acts by the usual integer power. -/
theorem higherPrincipalUnitGroupModule_intCast_smul (m : ℕ) (hm : m ≠ 0)
    (k : ℤ) (α : v.valuationSubring.higherPrincipalUnitGroup m) :
    (((higherPrincipalUnitGroupModule (p := p) v m hm).smul (k : ℤ_[p])
      (Additive.ofMul α)).toMul : Fˣ) = (α : Fˣ) ^ k := by
  rw [higherPrincipalUnitGroupModule_smul_apply]
  exact congrArg Subtype.val (pow_int_padic v k (principalUnitOfHigher v m hm α))

end ValuationSubring
