/-
Copyright (c) 2026 Yankun Wang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yankun Wang
-/
module

public import NumberFields_Keune_2023.Ch11.Theorem_11_19_Generation
public import NumberFields_Keune_2023.Ch11.Theorem_11_19_Cyclotomic

@[expose] public noncomputable section
open IsLocalRing Module
open scoped IntermediateField
namespace NFLift
set_option backward.isDefEq.respectTransparency false

lemma card_pow (k l : Type*) [Field k] [Field l] [Algebra k l] [Finite k] [Finite l] :
    Nat.card l = Nat.card k ^ finrank k l := by
  letI := Fintype.ofFinite k
  letI := Fintype.ofFinite l
  rw [Nat.card_eq_fintype_card,Nat.card_eq_fintype_card]
  exact Module.card_eq_pow_finrank

lemma card_dvd (k l : Type*) [Field k] [Field l] [Algebra k l] [Finite k] [Finite l] :
    Nat.card k - 1 ∣ Nat.card l - 1 := by
  rw [← Nat.card_units,← Nat.card_units]
  exact Subgroup.card_dvd_of_injective (Units.map (algebraMap k l).toMonoidHom)
    (Units.map_injective (algebraMap k l).injective)

lemma primitive_dvd {l : Type*} [Field l] [Finite l] {n : ℕ} [NeZero n] {x : l}
    (h : IsPrimitiveRoot x n) : n ∣ Nat.card l - 1 := by
  lift x to lˣ using h.isUnit (NeZero.ne n)
  rw [← Nat.card_units,(IsPrimitiveRoot.coe_units_iff.mp h).eq_orderOf]
  exact orderOf_dvd_natCard _

variable {F E : Type*} [Field F] [Field E] [Algebra F E]
    {n : ℕ} [NeZero n]

set_option maxHeartbeats 1200000 in
lemma root_field {ζ : E} (h : IsPrimitiveRoot ζ n) :
    IntermediateField.adjoin F (Set.range fun z : rootsOfUnity n E => ((z : Eˣ) : E)) =
    F⟮ζ⟯ := by
  apply le_antisymm
  · rw [IntermediateField.adjoin_le_iff]
    rintro _ ⟨z,rfl⟩
    obtain ⟨j,-,hj⟩ := h.eq_pow_of_pow_eq_one ((mem_rootsOfUnity' _ _).mp z.property)
    change ((z : Eˣ) : E) ∈ F⟮ζ⟯
    rw [← hj]
    exact pow_mem (IntermediateField.mem_adjoin_simple_self F ζ) j
  · rw [IntermediateField.adjoin_le_iff]
    apply Set.singleton_subset_iff.mpr
    apply IntermediateField.subset_adjoin
    let u := h.isUnit (NeZero.ne _)
    exact ⟨⟨u.unit,(mem_rootsOfUnity' _ _).mpr (by simpa using h.pow_eq_one)⟩,u.unit_spec⟩

set_option maxHeartbeats 1200000 in
lemma field_gen (K : IntermediateField F E)
    (A B : Type*) [CommRing A] [CommRing B] [IsDomain B] [Algebra A B]
    [Algebra A F] [Algebra B K] [IsFractionRing B K]
    [Algebra A K] [IsScalarTower A B K] [IsScalarTower A F K]
    {x : B} (h : IsPrimitiveRoot x n) (hg : Algebra.adjoin A {x} = ⊤) :
    IsCyclotomicExtension {n} F K := by
  let z := algebraMap B K x
  have hz : IsPrimitiveRoot z n := h.map_of_injective (IsFractionRing.injective B K)
  rw [IntermediateField.isCyclotomicExtension_singleton_iff_eq_adjoin n F E K
    (hz.map_of_injective K.val.injective)]
  let L := F⟮(z:E)⟯
  have hb (b : B) : K.val (algebraMap B K b) ∈ L := by
    have hmem : b ∈ Algebra.adjoin A {x} := by rw [hg];trivial
    induction hmem using Algebra.adjoin_induction with
    | mem y hy =>
      obtain rfl := Set.mem_singleton_iff.mp hy
      exact IntermediateField.mem_adjoin_simple_self F _
    | algebraMap r =>
      rw [← IsScalarTower.algebraMap_apply A B K,IsScalarTower.algebraMap_apply A F K,
        K.val.commutes]
      exact L.algebraMap_mem _
    | add a b _ _ ha hb => rw [map_add,map_add];exact L.add_mem ha hb
    | mul a b _ _ ha hb => rw [map_mul,map_mul];exact L.mul_mem ha hb
  apply le_antisymm
  · intro y hy
    obtain ⟨b,c,-,he⟩ := IsFractionRing.div_surjective B (⟨y,hy⟩ : K)
    change K.val (⟨y,hy⟩ : K) ∈ L
    rw [← he,map_div₀]
    exact L.div_mem (hb b) (hb c)
  · exact IntermediateField.adjoin_le_iff.mpr (Set.singleton_subset_iff.mpr z.property)
end NFLift
