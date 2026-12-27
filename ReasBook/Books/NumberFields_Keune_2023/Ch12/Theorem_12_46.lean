/-
Copyright (c) 2026 Yankun Wang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yankun Wang
-/
module

public import NumberFields_Keune_2023.Ch12.Theorem_12_46_Exact
public import Mathlib.FieldTheory.Galois.Basic
public import Mathlib.RingTheory.Norm.Defs
public import Mathlib.FieldTheory.Galois.IsGaloisGroup
public import Mathlib.NumberTheory.LocalField.Basic

/-! # Theorem 12.22 · Keune, *Number Fields* -/

@[expose] public section

noncomputable section

open scoped ValuativeRel

universe u v

namespace LocalField
open NFLocal ValuativeRel IsNonarchimedeanLocalField
open scoped WithZero
attribute [local instance] Units.mulDistribMulActionRight
set_option backward.isDefEq.respectTransparency false

variable {E : Type u} {F : Type v} {G : Type} [Field E] [ValuativeRel E] [TopologicalSpace E]
  [IsNonarchimedeanLocalField E] [Field F] [Algebra F E] [CommGroup G] [Fintype G]
  [MulSemiringAction G E] [IsGaloisGroup G F E]

set_option maxHeartbeats 2400000 in
theorem norm_index_aux (v : Valuation E ℤᵐ⁰) [v.Compatible] (hv : Function.Surjective v) (σ : G) (hσ : ∀ x : G, x ∈ Subgroup.zpowers σ) :
    Nat.card (Fˣ ⧸ (Units.map (Algebra.norm F) : Eˣ →* Fˣ).range) = Nat.card G := by
  classical
  letI := IsGaloisGroup.finiteDimensional G F E
  have hO := stable v F hv (G := G)
  obtain ⟨H,hH,hi,hD,hN,h₀,h₁⟩ := good_subgroup F hO σ hσ
  rw [unitRange (E := E) v] at hH hi
  obtain ⟨a,ha,ht⟩ := shallow F v hv
  let b := Units.mk0 a (by intro h;rw [h,map_zero,map_zero] at ha;contradiction)
  let y : Eˣ := inc F b
  have hy : degreeVal v y ≠ 1 := by
    change WithZero.log (v (algebraMap F E a)) ≠ 0
    exact ((WithZero.log_lt_iff_lt_exp ha).mpr (by simpa using ht)).ne
  have hfix (g : G) : g • y = y := Units.ext ((IsGaloisGroup.mulEquivAlgEquiv G F E g).commutes a)
  have hd : delta σ y = 1 := div_eq_one.mpr (hfix σ)
  have hn : prodNorm G y = y ^ Nat.card G := by
    change (∏ g : G,g • y) = _
    simp only [hfix,Finset.prod_const,Finset.card_univ,Nat.card_eq_fintype_card]
  have hval : (delta (E := E) σ).range ≤ (degreeVal v).ker := by
    rintro _ ⟨z,rfl⟩
    change degreeVal v ((σ • z)/z) = 1
    rw [map_div,div_eq_one]
    change Multiplicative.ofAdd (WithZero.log (v (σ • (z:E)))) = _
    rw [invariant hO v];rfl
  have hf : (prodNorm (E := E) G).range ≤ (delta σ).ker := by
    rw [← NFLocal.fixed F σ hσ,← norm_inc F (G := G),MonoidHom.range_comp]
    exact Subgroup.map_le_range _ _
  have h := compare_norm_index (delta σ) (prodNorm G) H y (Nat.card G)
    (degreeVal v) (degree_surj v hv) hH hy Nat.card_pos hi hd hn hval
    hD hN h₀ h₁ (hilbert F σ hσ) hf
  rw [← NFLocal.fixed F σ hσ,← norm_inc F (G := G),MonoidHom.range_comp,
    ← Subgroup.index_comap,Subgroup.comap_map_eq_self_of_injective (inc_inj F)] at h
  exact h

set_option maxHeartbeats 2400000 in
theorem card_units_quotient_norm_range (σ : G) (hσ : ∀ x : G, x ∈ Subgroup.zpowers σ) :
    Nat.card (Fˣ ⧸ (Units.map (Algebra.norm F) : Eˣ →* Fˣ).range) = Nat.card G := by
  classical
  letI := IsGaloisGroup.finiteDimensional G F E
  let e := valueGroupWithZeroIsoInt E
  let f : ValueGroupWithZero E →*₀ ℤᵐ⁰ := { e.toMonoidHom with map_zero' := map_zero e }
  let v := Valuation.map f e.strictMono.monotone (valuation E)
  have hv : Function.Surjective v := e.surjective.comp ValuativeRel.valuation_surjective
  haveI : v.Compatible := ⟨fun x y => ((valuation E).vle_iff_le).trans e.strictMono.le_iff_le.symm⟩
  exact norm_index_aux v hv σ hσ

end LocalField
