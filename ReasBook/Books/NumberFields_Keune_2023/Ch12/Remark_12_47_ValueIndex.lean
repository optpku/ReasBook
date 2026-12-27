/-
Copyright (c) 2026 Yankun Wang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yankun Wang
-/
module

public import NumberFields_Keune_2023.Ch12.Remark_12_47_Degree
public import NumberFields_Keune_2023.Ch12.Theorem_12_46_Cyclic
public import Mathlib.Data.ZMod.QuotientGroup

@[expose] public noncomputable section
universe u v w
namespace NFLocal
set_option backward.isDefEq.respectTransparency false

open scoped Pointwise ValuativeRel WithZero
open ValuativeRel
variable {E : Type u} [Field E] {G : Type} [CommGroup G] [Fintype G] [MulSemiringAction G E]

open IsLocalRing IsDedekindDomain Multiplicative WithZero
variable (F : Type v) [Field F] [Algebra F E]
set_option maxHeartbeats 1200000 in
lemma value_index (u : Valuation F ℤᵐ⁰) (v : Valuation E ℤᵐ⁰)
    [u.HasExtension v] [IsDiscreteValuationRing u.valuationSubring]
    [IsDiscreteValuationRing v.valuationSubring] (hv : Function.Surjective v) :
    ((inc F).range.map (degreeVal v)).index =
      (maximalIdeal v.valuationSubring).ramificationIdx u.valuationSubring := by
  let A := u.valuationSubring
  let B := v.valuationSubring
  let r := (maximalIdeal B).ramificationIdx A
  let w := (IsDiscreteValuationRing.maximalIdeal A).valuation F
  haveI : IsFractionRing A F := inferInstanceAs (IsFractionRing u.integer F)
  haveI : IsFractionRing B E := inferInstanceAs (IsFractionRing v.integer E)
  haveI : Module.IsTorsionFree A B :=
    Module.isTorsionFree_iff_algebraMap_injective.mpr (fun x y h => IsFractionRing.injective A F
      ((algebraMap F E).injective (congrArg (fun b : B => (b:E)) h)))
  have h (x : Fˣ) : degreeVal v (inc F x) = ofAdd (r:ℤ) ^ WithZero.log (w x) := by
    have ht : v (algebraMap F E x) = w x ^ r := by
      rw [← NFLift.canonical v hv]
      exact NFLift.power A B F E x
    change ofAdd (WithZero.log (v (algebraMap F E x))) = _
    rw [ht,log_pow,← ofAdd_zsmul,Int.nsmul_eq_mul,smul_eq_mul,mul_comm]
  have he : (inc F).range.map (degreeVal v) = Subgroup.zpowers (ofAdd (r:ℤ)) := by
    apply le_antisymm
    · rintro _ ⟨_,⟨x,rfl⟩,rfl⟩
      exact Subgroup.mem_zpowers_iff.mpr ⟨_,(h x).symm⟩
    · apply Subgroup.zpowers_le.mpr
      obtain ⟨a,ha⟩ := HeightOneSpectrum.valuation_surjective F
        (IsDiscreteValuationRing.maximalIdeal A) (exp 1)
      change w a = exp 1 at ha
      let x := Units.mk0 a (by intro he; rw [he,map_zero] at ha;exact exp_ne_zero ha.symm)
      exact ⟨inc F x,⟨x,rfl⟩,by rw [h,show w x = exp 1 from ha,log_exp,zpow_one]⟩
  rw [he]
  exact (Int.index_zmultiples (r:ℤ)).trans (Int.natAbs_natCast r)

end NFLocal
