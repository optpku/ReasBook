/-
Copyright (c) 2026 Yankun Wang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yankun Wang
-/
module

public import NumberFields_Keune_2023.Ch11.Theorem_11_19_Containment

@[expose] public noncomputable section
open scoped WithZero
open IsLocalRing IsDedekindDomain Module
namespace NFLift
set_option backward.isDefEq.respectTransparency false
variable {F E : Type*} [Field F] [Field E] [Algebra F E]

set_option maxHeartbeats 1400000 in
lemma same_residue (u : Valuation E ℤᵐ⁰) [Finite (ResidueField u.valuationSubring)]
    {z : u.valuationSubring}
    (hr : IsPrimitiveRoot (residue _ z) (Nat.card (ResidueField u.valuationSubring) - 1))
    (K : IntermediateField F E) (hz : (z : E) ∈ K)
    (w : Valuation K ℤᵐ⁰) [w.HasExtension u] :
    finrank (ResidueField w.valuationSubring) (ResidueField u.valuationSubring) = 1 := by
  let B := w.valuationSubring
  let C := u.valuationSubring
  let k := ResidueField B
  let l := ResidueField C
  haveI : Finite k := Finite.of_injective _ (algebraMap k l).injective
  haveI : NeZero (Nat.card l - 1) :=
    ⟨Nat.sub_ne_zero_of_lt (Finite.one_lt_card_iff_nontrivial.mpr inferInstance)⟩
  let y : K := ⟨z,hz⟩
  let b : B := ⟨y,(Valuation.HasExtension.val_map_le_one_iff w u y).mp z.property⟩
  have h : IsPrimitiveRoot (residue B b) (Nat.card l - 1) :=
    IsPrimitiveRoot.of_map_of_injective (f := algebraMap k l) hr (algebraMap k l).injective
  have h1 : 1 < Nat.card k := Finite.one_lt_card_iff_nontrivial.mpr inferInstance
  have h2 : 1 < Nat.card l := Finite.one_lt_card_iff_nontrivial.mpr inferInstance
  have hd := Nat.dvd_antisymm (card_dvd k l) (primitive_dvd h)
  apply pow_right_injective₀ (Nat.card_pos (α := k)) h1.ne'
  change Nat.card k ^ finrank k l = Nat.card k ^ 1
  rw [pow_one,← card_pow k l]
  omega

set_option maxHeartbeats 1400000 in
lemma ramified_top (v : Valuation F ℤᵐ⁰) (u : Valuation E ℤᵐ⁰) [v.HasExtension u]
    [IsDiscreteValuationRing v.valuationSubring] [IsDiscreteValuationRing u.valuationSubring]
    [Module.Finite v.valuationSubring u.valuationSubring]
    [Finite (ResidueField u.valuationSubring)] [FiniteDimensional F E]
    (hv : Function.Surjective v) (hu : Function.Surjective u)
    {z : u.valuationSubring}
    (hr : IsPrimitiveRoot (residue _ z) (Nat.card (ResidueField u.valuationSubring) - 1))
    (K : IntermediateField F E) (hz : (z : E) ∈ K)
    [IsCyclotomicExtension {Nat.card (ResidueField u.valuationSubring)-1} F K] :
    ∃ t : Valuation K ℤᵐ⁰, Function.Surjective t ∧
        (∀ x : F, t (algebraMap F K x) = v x) ∧
        (∀ x : K, u (x : E) = (t x) ^ finrank K E) := by
  let w := u.comap (algebraMap K E)
  let A := v.valuationSubring
  let B := w.valuationSubring
  let C := u.valuationSubring
  haveI : v.HasExtension w := (restrict v u K).1
  haveI : w.HasExtension u := (restrict v u K).2
  haveI := dvr v w hv
  haveI := (finite_sub v w u).1
  haveI := (finite_sub v w u).2
  haveI : Module.IsTorsionFree A B := inferInstanceAs (Module.IsTorsionFree v.integer w.integer)
  haveI : Module.IsTorsionFree B C := inferInstanceAs (Module.IsTorsionFree w.integer u.integer)
  haveI : IsFractionRing A F := inferInstanceAs (IsFractionRing v.integer F)
  haveI : IsFractionRing B K := inferInstanceAs (IsFractionRing w.integer K)
  haveI : IsFractionRing C E := inferInstanceAs (IsFractionRing u.integer E)
  let n := Nat.card (ResidueField C) - 1
  haveI : NeZero n :=
    ⟨Nat.sub_ne_zero_of_lt (Finite.one_lt_card_iff_nontrivial.mpr inferInstance)⟩
  have hn : IsUnit (n : A) := by
    apply (residue_ne_zero_iff_isUnit _).mp
    intro h
    have h' := congrArg (algebraMap (ResidueField A) (ResidueField C)) h
    rw [map_natCast,map_natCast,map_zero] at h'
    exact (unit_card (ResidueField C)).ne_zero h'
  have h1 := (cyclo A B F K n hn).1
  have h2 := ef B C K E
  rw [same_residue u hr K hz w,mul_one] at h2
  refine ⟨(IsDiscreteValuationRing.maximalIdeal B).valuation K,
    HeightOneSpectrum.valuation_surjective _ _,fun x => ?_,fun x => ?_⟩
  · rw [power A B F K,h1,pow_one,canonical v hv]
  · have h := power B C K E x
    rw [canonical u hu,h2] at h
    exact h
end NFLift
