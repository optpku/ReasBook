/-
Copyright (c) 2026 Yankun Wang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yankun Wang
-/
module

public import NumberFields_Keune_2023.Ch16.Lemma_16_7_LocalBase
public import NumberFields_Keune_2023.Ch11.Proposition_11_5
public import Mathlib.FieldTheory.PrimitiveElement
public import Mathlib.Analysis.Normed.Module.FiniteDimension
public import Mathlib.Topology.Algebra.Field
public import Mathlib.FieldTheory.Galois.Basic

@[expose] public noncomputable section
universe u v
open scoped NumberField nonZeroDivisors
open NumberField IsDedekindDomain IntermediateField Topology Filter Module
namespace LocalField.NFGlobalize
set_option backward.isDefEq.respectTransparency false

variable {p : ℕ} [Fact p.Prime]

lemma algebraic_generator (p : ℕ) [Fact p.Prime] (E : Type u) [Field E]
    [Algebra ℚ_[p] E] [FiniteDimensional ℚ_[p] E] [CharZero E] :
    ∃ β : E, IsAlgebraic ℚ β ∧ ℚ_[p]⟮β⟯ = ⊤ := by
  obtain ⟨α, hα⟩ := Field.exists_primitive_element ℚ_[p] E
  obtain ⟨β,hβ,h⟩ := Padic.exists_isAlgebraic_adjoin_eq p α
  exact ⟨β,hβ,h.symm.trans hα⟩

set_option maxHeartbeats 2400000 in
lemma dense {E : Type u} [NormedField E] [NormedAlgebra ℚ_[p] E] [CharZero E]
    {L : Type v} [Field L] [NumberField L] (i : L →ₐ[ℚ] E)
    {β : E} (hb : ℚ_[p]⟮β⟯ = ⊤) (hβ : β ∈ i.fieldRange) : DenseRange i := by
  let P := ℚ_[p]
  let U := i.fieldRange
  let T := U.toSubfield.topologicalClosure
  have hP (x : P) : algebraMap P E x ∈ T := by
    refine (Padic.denseRange_ratCast p).induction_on
      (p := fun z : P => algebraMap P E z ∈ T) x ?_ ?_
    · exact U.toSubfield.isClosed_topologicalClosure.preimage (continuous_algebraMap P E)
    · intro r
      apply U.toSubfield.le_topologicalClosure
      change algebraMap P E (algebraMap ℚ P r) ∈ U
      rw [(algebraMap P E).map_rat_algebraMap]
      exact U.algebraMap_mem r
  let T' : IntermediateField P E := { T with algebraMap_mem' := hP }
  have hmem : β ∈ T' := U.toSubfield.le_topologicalClosure hβ
  have hT : (⊤ : IntermediateField P E) ≤ T' := hb ▸ adjoin_simple_le_iff.mpr hmem
  intro x
  exact hT (show x ∈ (⊤ : IntermediateField P E) from trivial)

end LocalField.NFGlobalize
