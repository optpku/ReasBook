/-
Authors: Yankun Wang
-/

module

public import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
public import Mathlib.LinearAlgebra.Dimension.OrzechProperty

/-! # Shoup, printed Theorem 13.22: bases of prescribed size

In a finite-dimensional vector space, a family indexed by its dimension is linearly independent
if and only if it spans the space, equivalently if it is the underlying family of a basis.
`Fin n` records the ordered family of length `n`, including the zero-dimensional case.
-/

public section

namespace Shoup

/-- The three conditions in printed Theorem 13.22, expressed by two equivalences. -/
theorem linearIndependent_span_basis_iff_of_finrank_eq
    {F V : Type*} [Field F] [AddCommGroup V] [Module F V] [FiniteDimensional F V]
    {n : ℕ} (hdim : Module.finrank F V = n) (v : Fin n → V) :
    (LinearIndependent F v ↔ Submodule.span F (Set.range v) = ⊤) ∧
      (Submodule.span F (Set.range v) = ⊤ ↔
        ∃ b : Module.Basis (Fin n) F V, ⇑b = v) := by
  have hcard : Fintype.card (Fin n) = Module.finrank F V := by simp [hdim]
  have hIndependent : Submodule.span F (Set.range v) = ⊤ → LinearIndependent F v :=
    fun hsp ↦ linearIndependent_of_top_le_span_of_card_eq_finrank hsp.ge hcard
  refine ⟨⟨fun hli ↦ hli.span_eq_top_of_card_eq_finrank' hcard, hIndependent⟩, ?_⟩
  constructor
  · intro hsp
    exact ⟨Module.Basis.mk (hIndependent hsp) hsp.ge, Module.Basis.coe_mk _ _⟩
  · rintro ⟨b, rfl⟩
    exact b.span_eq

end Shoup
