/-
Copyright (c) 2026 Yankun Wang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yankun Wang
-/
module

public import NumberFields_Keune_2023.Ch16.Lemma_16_7_FixedModel
public import NumberFields_Keune_2023.Ch16.Proposition_16_8_Compositum

@[expose] public noncomputable section
universe u v w
open scoped nonZeroDivisors WithZero
open IntermediateField Topology Filter Module IsLocalRing
namespace LocalField.NFNormOrder
set_option backward.isDefEq.respectTransparency false
local notation "v₀" => ValuativeRel.valuation
open scoped NumberField IsMulCommutative
open NumberField IsDedekindDomain NFGlobalize
variable {F : Type u} {E : Type v} [Field F] [Field E] [CharZero F] [CharZero E]
    [Algebra F E] [FiniteDimensional F E] [IsAbelianGalois F E]

set_option maxHeartbeats 2000000 in
/-- A single finite number field model can be used for every subextension:
include in the generating set the conjugates of the chosen algebraic
generators of all the intermediate fields. -/
lemma all_orbits (a : F) (b : E) (c : (J : IntermediateField F E) → J)
    (ha : IsAlgebraic ℚ a) (hb : IsAlgebraic ℚ b)
    (hc : ∀ J, IsAlgebraic ℚ (c J)) :
    ∃ L : IntermediateField ℚ E, FiniteDimensional ℚ L ∧
      algebraMap F E a ∈ L ∧ b ∈ L ∧ (∀ J : IntermediateField F E, J.val (c J) ∈ L) ∧
      ∀ σ : Gal(E/F), ∀ x ∈ L, σ x ∈ L := by
  letI : Finite (IntermediateField F E) :=
    Field.finite_intermediateField_of_exists_primitive_element F E
      (Field.exists_primitive_element F E)
  let T := insert b (Set.range fun J : IntermediateField F E => J.val (c J))
  have hT : T.Finite := (Set.finite_range _).insert _
  letI := hT.to_subtype
  let S := insert (algebraMap F E a) (Set.range fun z : Gal(E/F) × T => z.1 z.2)
  let L := IntermediateField.adjoin ℚ S
  have hS : S.Finite := (Set.finite_range _).insert _
  letI := hS.to_subtype
  have hf : FiniteDimensional ℚ L := by
    apply IntermediateField.finiteDimensional_adjoin
    rintro x (rfl|⟨⟨σ,y⟩,rfl⟩)
    · exact ha.isIntegral.map (IsScalarTower.toAlgHom ℚ F E)
    · have hy : IsIntegral ℚ (y : E) := by
        rcases y.property with he | ⟨J,he⟩
        · rw [show (y:E) = b from he]; exact hb.isIntegral
        · rw [← he]
          exact (hc J).isIntegral.map J.val
      exact hy.map σ
  have hlt : T ⊆ L := fun y hy =>
    subset_adjoin ℚ S (Set.mem_insert_of_mem _ ⟨⟨1,⟨y,hy⟩⟩,rfl⟩)
  refine ⟨L,hf,subset_adjoin ℚ S (Set.mem_insert _ _),hlt (Set.mem_insert _ _),
    fun J => hlt (Set.mem_insert_of_mem _ ⟨J,rfl⟩),?_⟩
  intro σ
  change L ≤ L.comap (σ.restrictScalars ℚ).toAlgHom
  apply adjoin_le_iff.mpr
  rintro x (rfl|⟨⟨τ,y⟩,rfl⟩)
  · change σ (algebraMap F E a) ∈ L
    rw [σ.commutes]
    exact subset_adjoin _ _ (Set.mem_insert _ _)
  · exact subset_adjoin _ _ (Set.mem_insert_of_mem _ ⟨⟨σ*τ,y⟩,rfl⟩)

end LocalField.NFNormOrder
