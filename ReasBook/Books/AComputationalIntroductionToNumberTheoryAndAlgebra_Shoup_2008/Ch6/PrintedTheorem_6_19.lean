/-
Authors: Yankun Wang
-/

module

public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.ReasLib.ANTLocalIntegration.Ch6.Notation_6_3_2

/-! Shoup, second edition, printed Theorem 6.19 (§6.4, PDF page 163). -/

public section

namespace Ch6

/-- The seven properties of a homomorphism of abelian groups, in the order of the printed theorem.
The image and preimage clauses include the full range and the fiber of zero, respectively.
Congruence modulo the kernel is the relation defined in §6.3. -/
theorem printed_theorem_6_19 {G G' : Type*} [AddCommGroup G] [AddCommGroup G']
    (ρ : G →+ G') :
    ρ 0 = 0 ∧
    (∀ a : G, ρ (-a) = -ρ a) ∧
    (∀ (n : ℤ) (a : G), ρ (n • a) = n • ρ a) ∧
    ((∀ H : AddSubgroup G, ∃ I : AddSubgroup G', (I : Set G') = ρ '' (H : Set G)) ∧
      (∃ I : AddSubgroup G', (I : Set G') = Set.range ρ)) ∧
    ((∀ H : AddSubgroup G', ∃ K : AddSubgroup G, (K : Set G) = ρ ⁻¹' (H : Set G')) ∧
      (∃ K : AddSubgroup G, (K : Set G) = ρ ⁻¹' ({0} : Set G'))) ∧
    (∀ a b : G, ρ a = ρ b ↔ AddCongruentMod ρ.ker a b) ∧
    (Function.Injective ρ ↔ ρ.ker = ⊥) := by
  refine ⟨ρ.map_zero, ρ.map_neg, fun n a ↦ map_zsmul ρ n a, ?_, ?_, ?_,
    (AddMonoidHom.ker_eq_bot_iff ρ).symm⟩
  · exact ⟨fun H ↦ ⟨H.map ρ, AddSubgroup.coe_map ρ H⟩, ⟨ρ.range, AddMonoidHom.coe_range ρ⟩⟩
  · refine ⟨fun H ↦ ⟨H.comap ρ, AddSubgroup.coe_comap H ρ⟩, ⟨ρ.ker, ?_⟩⟩
    ext a
    simp
  · intro a b
    rw [addCongruentMod_iff, AddMonoidHom.mem_ker, map_sub, sub_eq_zero]

end Ch6
