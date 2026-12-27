/-
Copyright (c) 2026 Yankun Wang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yankun Wang
-/
module

public import NumberFields_Keune_2023.Ch16.Lemma_16_7_AdicModel
public import Mathlib.FieldTheory.IntermediateField.Adjoin.Basic

@[expose] public noncomputable section
universe u v
open scoped NumberField nonZeroDivisors
open NumberField IsDedekindDomain IntermediateField Topology Filter Module
namespace LocalField.NFGlobalize
set_option backward.isDefEq.respectTransparency false
variable {F : Type u} {E : Type v} [Field F] [Field E] [CharZero F] [CharZero E]
  [Algebra F E] [FiniteDimensional F E] [IsGalois F E]

set_option maxHeartbeats 2400000 in
/-- Use the orbit of a rationally algebraic primitive element upstairs,
also adjoining a primitive element of the base to control its completion. -/
lemma orbit_field {a : F} {b : E} (ha : IsAlgebraic ℚ a) (hb : IsAlgebraic ℚ b) :
    ∃ L : IntermediateField ℚ E, FiniteDimensional ℚ L ∧
      algebraMap F E a ∈ L ∧ b ∈ L ∧ ∀ σ : Gal(E/F), ∀ x ∈ L, σ x ∈ L := by
  let S := insert (algebraMap F E a) (Set.range fun σ : Gal(E/F) => σ b)
  let L := IntermediateField.adjoin ℚ S
  have hS : S.Finite := (Set.finite_range _).insert _
  letI := hS.to_subtype
  have hf : FiniteDimensional ℚ L := by
    apply IntermediateField.finiteDimensional_adjoin
    rintro x (rfl|⟨σ,rfl⟩)
    · exact ha.isIntegral.map (IsScalarTower.toAlgHom ℚ F E)
    · exact hb.isIntegral.map σ
  refine ⟨L,hf,subset_adjoin ℚ S (Set.mem_insert _ _),
    subset_adjoin ℚ S (Set.mem_insert_of_mem _ ⟨1,rfl⟩),?_⟩
  intro σ
  change L ≤ L.comap (σ.restrictScalars ℚ).toAlgHom
  apply adjoin_le_iff.mpr
  rintro x (rfl|⟨τ,rfl⟩)
  · change σ (algebraMap F E a) ∈ L
    rw [σ.commutes]
    exact subset_adjoin _ _ (Set.mem_insert _ _)
  · exact subset_adjoin _ _ (Set.mem_insert_of_mem _ ⟨σ*τ,rfl⟩)

set_option maxHeartbeats 2400000 in
def act (L : IntermediateField ℚ E) (h : ∀ σ : Gal(E/F), ∀ x ∈ L, σ x ∈ L) :
    Gal(E/F) →* Gal(L/ℚ) where
  toFun σ :=
    { toFun := fun x => ⟨σ x.val,h σ _ x.property⟩
      invFun := fun x => ⟨σ.symm x.val,h σ.symm _ x.property⟩
      left_inv := fun x => Subtype.ext (σ.symm_apply_apply x.val)
      right_inv := fun x => Subtype.ext (σ.apply_symm_apply x.val)
      map_mul' := fun x y => Subtype.ext (map_mul σ x.val y.val)
      map_add' := fun x y => Subtype.ext (map_add σ x.val y.val)
      commutes' := fun r => Subtype.ext ((σ.restrictScalars ℚ).commutes r) }
  map_one' := by rfl
  map_mul' := by intros; rfl

set_option maxHeartbeats 2400000 in
lemma act_injective {p : ℕ} [Fact p.Prime] [Algebra ℚ_[p] F] [Algebra ℚ_[p] E]
    [IsScalarTower ℚ_[p] F E] (L : IntermediateField ℚ E)
    (h : ∀ σ : Gal(E/F), ∀ x ∈ L, σ x ∈ L)
    {b : E} (hb : b ∈ L) (hgen : ℚ_[p]⟮b⟯ = ⊤) :
    Function.Injective (act L h) := by
  intro σ τ he
  let P := ℚ_[p]
  let T := (⊤ : IntermediateField P E)
  have heq : (σ.restrictScalars P).toAlgHom.comp T.val =
      (τ.restrictScalars P).toAlgHom.comp T.val := by
    apply IntermediateField.algHom_ext_of_eq_adjoin P hgen.symm
    intro x hx
    obtain rfl : x = b := hx
    exact congrArg (fun f : Gal(L/ℚ) => (f ⟨x,hb⟩).val) he
  exact AlgEquiv.ext fun y => DFunLike.congr_fun heq (⟨y,trivial⟩ : T)

end LocalField.NFGlobalize
