/-
Copyright (c) 2026 Yankun Wang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yankun Wang
-/
module

public import NumberFields_Keune_2023.Ch16.Lemma_16_7_PadicBase

@[expose] public noncomputable section
universe u v
open scoped NumberField nonZeroDivisors
open NumberField IsDedekindDomain IntermediateField Topology Filter Module
namespace LocalField.NFGlobalize
set_option backward.isDefEq.respectTransparency false

open ValuativeRel

set_option maxHeartbeats 2400000 in
lemma small (F : Type u) [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] :
    ∃ n : ℕ, n ≠ 0 ∧ valuation F (n : F) < 1 := by
  letI : Fintype 𝓀[F] := Fintype.ofFinite _
  let n := Fintype.card 𝓀[F]
  have h : (n : 𝒪[F]) ∈ IsLocalRing.maximalIdeal 𝒪[F] := by
    rw [← IsLocalRing.residue_eq_zero_iff,map_natCast]
    exact Nat.cast_card_eq_zero _
  have hu : ¬IsUnit (n : 𝒪[F]) := by
    rwa [IsLocalRing.mem_maximalIdeal,mem_nonunits_iff] at h
  have hv := (Valuation.Integer.not_isUnit_iff_valuation_lt_one
    (v := valuation F)).mp hu
  refine ⟨n,Fintype.card_pos.ne',?_⟩
  simpa using hv

set_option maxHeartbeats 2400000 in
lemma padic (F : Type u) [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] [CharZero F] :
    ∃ (p : ℕ) (hp : Fact p.Prime) (a : Algebra ℚ_[p] F),
      letI := a
      ContinuousSMul ℚ_[p] F ∧ FiniteDimensional ℚ_[p] F := by
  letI := IsTopologicalAddGroup.rightUniformSpace F
  letI := isUniformAddGroup_of_addCommGroup (G := F)
  letI : (Valued.v (R := F)).RankOne :=
    { hom' := IsRankLeOne.nonempty.some.emb (R := F).comp MonoidWithZeroHom.ValueGroup₀.embedding
      strictMono' := IsRankLeOne.nonempty.some.strictMono.comp
        MonoidWithZeroHom.ValueGroup₀.embedding_strictMono }
  obtain ⟨n,hn,hs⟩ := small F
  letI := Valued.toNormedField F (ValueGroupWithZero F)
  exact padic_base F n hn (Valued.toNormedField.norm_lt_one_iff.mpr hs)

end LocalField.NFGlobalize
