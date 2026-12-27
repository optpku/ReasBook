/-
Copyright (c) 2026 Yankun Wang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yankun Wang
-/
module

public import NumberFields_Keune_2023.Ch17.Lemma_17_107_Solvable
public import NumberFields_Keune_2023.Ch17.Lemma_17_99_Boundary
public import Mathlib.Data.ZMod.Basic

@[expose] public noncomputable section
universe u
open scoped BigOperators
open IsLocalRing NumberFieldText.Ch17
namespace NumberField.Ramification.NormTower
set_option backward.isDefEq.respectTransparency false
local notation "v₀" => ValuativeRel.valuation
local notation "O[" K "]" => Valuation.valuationSubring (v₀ K)
local notation "P[" K "]" => maximalIdeal O[K]

variable (F E : Type u) [Field F] [Field E] [Algebra F E]
    [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
    [ValuativeRel E] [TopologicalSpace E] [IsNonarchimedeanLocalField E]
    [(v₀ F).HasExtension (v₀ E)]
    [FiniteDimensional F E] [IsGalois F E]
open Restriction
local notation "U[" K "]" => unitFiltration O[K]
local notation "N[" A "," B "]" => normUnitFiltration A B O[B]
local notation "k[" K "]" => ResidueField O[K]
open NormSteps
local notation "V[" A "," B "]" => ramificationFiltration A B
local notation "φ[" A "," B "]" => herbrandPhi A B
local notation "𝓝[" A "," B "]" => Units.map (Algebra.norm A : B →* A)

open _root_.LocalField _root_.LocalField.NFArtin Module
local notation "ν" => _root_.LocalField.valuation

set_option maxHeartbeats 1500000 in
lemma finite_level (i : ℤ) (hi : 0 ≤ i) (D : Subgroup Fˣ) (hd : U[F] (i + 1) ≤ D) :
    D.relIndex (U[F] i) ≠ 0 := by
  let q := QuotientGroup.mk' D
  let V := (U[F] i).map q
  let I := P[F]^(i+1).toNat
  letI := field_dvr F
  letI := finite_quotients F
  letI : Finite (O[F] ⧸ I) := Ring.HasFiniteQuotients.finiteQuotient
    (pow_ne_zero _ (IsDiscreteValuationRing.not_a_field O[F]))
  have reps (x : V) : ∃ a : O[F], ∃ y ∈ O[F].unitGroup, (a:F) = y ∧ q y = x.val := by
    obtain ⟨y,hy,he⟩ := x.property
    have hm := unitFiltration_antitone O[F] hi hy
    rw [unit_at_zero] at hm
    exact ⟨O[F].unitGroupMulEquiv ⟨y,hm⟩,y,hm,rfl,he⟩
  choose a y hy hval he using reps
  have inj : Function.Injective (fun x : V => Ideal.Quotient.mk I (a x)) := by
    intro z z' h
    have hm := unit_difference (i+1).toNat _ _ (hy z) (hy z') (hval z) (hval z')
      (Ideal.Quotient.eq.mp h)
    rw [Int.toNat_of_nonneg (by omega : 0 ≤ i+1)] at hm
    have he' : y z / y z' ∈ q.ker := (QuotientGroup.ker_mk' D).symm ▸ hd hm
    rw [MonoidHom.mem_ker,map_div,div_eq_one,he,he] at he'
    exact Subtype.ext he'
  letI : Finite V := Finite.of_injective _ inj
  rw [← QuotientGroup.ker_mk' D,Subgroup.relIndex_ker]
  exact (Nat.card_pos (α:=V)).ne'

set_option maxHeartbeats 1500000 in
lemma finite_bottom : (U[F] 0 ⊔ N[F,E] (-1)).index ≠ 0 := by
  let f := finrank k[F] k[E]
  have hp : 0 < f := by
    have hd := ef F E
    have h : 0 < finrank F E := finrank_pos
    rw [← hd] at h
    exact Nat.pos_of_mul_pos_left h
  letI : NeZero f := ⟨hp.ne'⟩
  let q : Fˣ →* Multiplicative (ZMod f) :=
    { toFun := fun a => Multiplicative.ofAdd ((ν F a : ℤ) : ZMod f)
      map_one' := by
        have h := (valuation_eq_zero_iff F 1).mpr (Subgroup.one_mem _)
        rw [h,Int.cast_zero];rfl
      map_mul' := fun a b => by rw [valuation_mul,Int.cast_add];rfl }
  have hle : q.ker ≤ U[F] 0 ⊔ N[F,E] (-1) := by
    intro x hx
    change Multiplicative.ofAdd ((ν F x : ℤ) : ZMod f) = Multiplicative.ofAdd 0 at hx
    obtain ⟨z,hz⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp (Multiplicative.ofAdd.injective hx)
    obtain ⟨π,hπ⟩ := uniformizer E
    let y := 𝓝[F,E] (π ^ z)
    have hmem : y ∈ N[F,E] (-1) := by
      rw [norm_all]
      exact ⟨π^z,rfl⟩
    have hu : x/y ∈ U[F] 0 := by
      rw [unit_at_zero,← valuation_eq_zero_iff,NFArithmetic.val_div]
      dsimp only [y]
      rw [NFUnitNorm.norm_valuation,valuation_zpow,hπ,mul_one,hz]
      exact sub_self _
    exact Subgroup.mem_sup.mpr ⟨_,hu,_,hmem,div_mul_cancel _ _⟩
  intro he
  have h := Subgroup.index_dvd_of_le hle
  rw [he,Subgroup.index_ker,zero_dvd_iff] at h
  exact (Nat.card_pos (α:=q.range)).ne' h

end NumberField.Ramification.NormTower
