/-
Copyright (c) 2026 Yankun Wang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yankun Wang
-/
module

public import NumberFields_Keune_2023.Ch11.Proposition_11_24
public import Mathlib.Analysis.Normed.Unbundled.SpectralNorm
public import Mathlib.Analysis.Normed.Algebra.Ultra
public import Mathlib.Topology.Algebra.Valued.NormedValued
public import Mathlib.Topology.Algebra.Valued.WithVal

@[expose] public noncomputable section
universe u v w
open scoped nonZeroDivisors WithZero
open IntermediateField Topology Filter Module IsLocalRing
namespace LocalField.NFArtin
set_option backward.isDefEq.respectTransparency false
local notation "v₀" => ValuativeRel.valuation

open ValuativeRel

set_option maxHeartbeats 2000000 in
lemma topological_valuation {K : Type*} [Field K] {Γ : Type*}
    [LinearOrderedCommGroupWithZero Γ] [Valued K Γ] [ValuativeRel K]
    [(Valued.v (R := K) (Γ₀ := Γ)).Compatible] : IsValuativeTopology K where
  mem_nhds_iff {s x} := by
    simp only [Set.image_add_left, Set.preimage_setOf_eq, Valued.mem_nhds]
    let e := ValuativeRel.ValueGroupWithZero.orderMonoidIso (Valued.v (R := K))
    apply e.unitsCongr.symm.exists_congr fun a ↦ ?_
    simp [-OrderMonoidIso.val_unitsCongr_symm_apply, OrderMonoidIso.unitsCongr_symm_apply,
      e.lt_symm_apply, e, ← Valuation.restrict_def, sub_eq_neg_add]

set_option maxHeartbeats 2000000 in
/-- Every finite extension can be given the structure of a local field with
a valuation extending the original one. There is no assumption of an
unramified extension here. -/
lemma extend (F E : Type*) [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] [Field E] [Algebra F E] [FiniteDimensional F E] :
    ∃ (v : ValuativeRel E) (t : TopologicalSpace E),
      letI := v
      letI := t
      IsNonarchimedeanLocalField E ∧ (v₀ F).HasExtension (v₀ E) := by
  letI := IsTopologicalAddGroup.rightUniformSpace F
  letI := isUniformAddGroup_of_addCommGroup (G := F)
  letI : (Valued.v (R := F)).RankOne :=
    { hom' := IsRankLeOne.nonempty.some.emb (R := F).comp MonoidWithZeroHom.ValueGroup₀.embedding
      strictMono' := IsRankLeOne.nonempty.some.strictMono.comp
        MonoidWithZeroHom.ValueGroup₀.embedding_strictMono }
  letI := Valued.toNontriviallyNormedField F (ValueGroupWithZero F)
  letI : NontriviallyNormedField E := spectralNorm.nontriviallyNormedField F E
  letI : NormedAlgebra F E := spectralNorm.normedAlgebra F E
  letI : IsUltrametricDist E := IsUltrametricDist.of_normedAlgebra F
  let w := NormedField.valuation (K := E)
  letI : ValuativeRel E := .ofValuation w
  letI : w.Compatible := .ofValuation w
  letI : LocallyCompactSpace E := .of_finiteDimensional_of_complete F E
  have ht : IsValuativeTopology E := by
    letI := NormedField.toValued (K := E)
    exact topological_valuation (Γ := NNReal)
  have he : (v₀ F).HasExtension (v₀ E) := by
    constructor
    rw [Valuation.isEquiv_iff_val_le_one]
    intro x
    change v₀ F x ≤ 1 ↔ v₀ E (algebraMap F E x) ≤ 1
    rw [(ValuativeRel.isEquiv (v₀ E) w).le_one_iff_le_one]
    change Valued.v x ≤ 1 ↔ ‖algebraMap F E x‖₊ ≤ 1
    rw [← NNReal.coe_le_coe, coe_nnnorm,NNReal.coe_one,norm_algebraMap',
      Valued.toNormedField.norm_le_one_iff]
  have hn : ValuativeRel.IsNontrivial E := by
    obtain ⟨x,hx⟩ := NontriviallyNormedField.non_trivial (α := E)
    refine (isNontrivial_iff_isNontrivial w).mpr ⟨x,?_⟩
    have hu : 1 < w x := by exact_mod_cast (show (1 : ℝ) < (‖x‖₊ : ℝ) from hx)
    exact ⟨(zero_lt_one.trans hu).ne',hu.ne'⟩
  exact ⟨inferInstance,inferInstance,{},he⟩

end LocalField.NFArtin
