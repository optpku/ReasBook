/-
Copyright (c) 2026 Yankun Wang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yankun Wang
-/
module

public import NumberFields_Keune_2023.Ch16.Proposition_16_23_Valuation
public import NumberFields_Keune_2023.Ch16.Proposition_16_23_LiftNorm
public import Mathlib.RingTheory.Trace.Basic

@[expose] public noncomputable section
universe u v w
open scoped nonZeroDivisors WithZero
open IntermediateField Topology Filter Module IsLocalRing
namespace LocalField.NFUnitNorm
set_option backward.isDefEq.respectTransparency false
local notation "v₀" => ValuativeRel.valuation
variable {F : Type u} {E : Type v} [Field F] [Field E] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] [ValuativeRel E] [TopologicalSpace E]
    [IsNonarchimedeanLocalField E] [Algebra F E] [FiniteDimensional F E]
    [(v₀ F).HasExtension (v₀ E)]
open scoped Pointwise
local notation "𝒜" => Valuation.valuationSubring (ValuativeRel.valuation F)
local notation "ℬ" => Valuation.valuationSubring (ValuativeRel.valuation E)
local notation "𝒟" => ValuationSubring.decompositionSubgroup F ℬ
local notation "𝓀₁" => IsLocalRing.ResidueField 𝒜
local notation "𝓀₂" => IsLocalRing.ResidueField ℬ

open NFArtin

def integer_action : Gal(E/F) →* RingAut ℬ :=
  (MulSemiringAction.toRingAut 𝒟 ℬ).comp
    ((MonoidHom.id _).codRestrict 𝒟 fun σ => stabilizes σ)

variable [IsGalois F E]

set_option maxHeartbeats 2000000 in
/-- Use the trace-one direction on the residue field to lift the norm through
the principal units, including residue characteristic dividing the degree. -/
lemma unit_norm (h : IsUnramified F E) (u : 𝒜) (hu : IsUnit u) :
    ∃ x : ℬ, Algebra.norm F (x : E) = (u : F) := by
  letI : Finite 𝓀₁ := inferInstanceAs (Finite (ResidueField (v₀ F).integer))
  letI : Finite 𝓀₂ := inferInstanceAs (Finite (ResidueField (v₀ E).integer))
  let ρ := reduceHom (F := F) (E := E)
  have hi : Function.Injective ρ := (MonoidHom.ker_eq_bot_iff ρ).mp (reduce_ker.trans h)
  let e := Equiv.ofBijective ρ ⟨hi,reduce_surjective⟩
  let τ := integer_action (F := F) (E := E)
  letI : HenselianRing ℬ (maximalIdeal ℬ) := by
    letI := IsTopologicalAddGroup.rightUniformSpace E
    letI := isUniformAddGroup_of_addCommGroup (G := E)
    haveI : IsAdicComplete (maximalIdeal ℬ) ℬ :=
      inferInstanceAs (IsAdicComplete (maximalIdeal (v₀ E).integer) (v₀ E).integer)
    infer_instance
  obtain ⟨a,ha⟩ := Algebra.trace_surjective 𝓀₁ 𝓀₂ 1
  obtain ⟨t,ht⟩ := residue_surjective (R := ℬ) a
  have ht' : IsUnit t := (residue_ne_zero_iff_isUnit _).mp (ht.trans_ne (by
    intro h0
    rw [h0,map_zero] at ha
    exact zero_ne_one ha))
  have hs : IsUnit (∑ i, τ i t) := by
    apply (residue_ne_zero_iff_isUnit _).mp
    have hh : residue ℬ (∑ i,τ i t) = algebraMap 𝓀₁ 𝓀₂ (Algebra.trace 𝓀₁ 𝓀₂ a) := by
      rw [map_sum,trace_eq_sum_automorphisms]
      apply Fintype.sum_equiv e
      intro σ
      rw [← ht]
      rfl
    rw [hh,ha,map_one]
    exact one_ne_zero
  obtain ⟨b,hb⟩ := FiniteField.norm_surjective 𝓀₁ 𝓀₂ (residue 𝒜 u)
  obtain ⟨y,hy⟩ := residue_surjective (R := ℬ) b
  let w := algebraMap 𝒜 ℬ u
  have hw : ∀ i, τ i w = w := fun i => Subtype.ext (i.commutes (u : F))
  have hres : residue ℬ (∏ i, τ i y) = residue ℬ w := by
    change _ = algebraMap 𝓀₁ 𝓀₂ (residue 𝒜 u)
    rw [← hb,Algebra.norm_eq_prod_automorphisms,map_prod]
    apply Fintype.prod_equiv e
    intro σ
    rw [← hy]
    rfl
  obtain ⟨x,hx⟩ := lift_norm τ t ht' hs w (hu.map _) hw y hres
  refine ⟨x,(algebraMap F E).injective ?_⟩
  rw [Algebra.norm_eq_prod_automorphisms]
  have h' := congrArg (algebraMap ℬ E) hx
  rw [map_prod] at h'
  exact h'

end LocalField.NFUnitNorm
