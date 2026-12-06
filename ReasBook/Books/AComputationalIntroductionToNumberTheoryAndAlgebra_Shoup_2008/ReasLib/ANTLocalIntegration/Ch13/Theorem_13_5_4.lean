/-
Authors: Yankun Wang
-/

module

public import Mathlib.LinearAlgebra.Dimension.StrongRankCondition
public import Mathlib.LinearAlgebra.FiniteDimensional.Defs

/-!
# Theorem 13.5.4: all bases of a finitely generated vector space have the same size

Shoup, **Theorem 13.5.4** (Theorem 13.20, section 13.5, "Vector spaces and dimension"): if `V`
is a finitely generated vector space over a field `F`, then any two bases of `V` have the same
size.

Lean spells "finitely generated" as `Module.Finite F V` (definitionally `FiniteDimensional F V`),
and the size of a `Basis ι F V` is `Nat.card ι`. The common size is the canonical invariant
`Module.finrank F V`, and mathlib owns the underlying facts
`Module.finrank_eq_nat_card_basis` and `Module.finrank_eq_card_basis`.
-/

public section

universe u v

open Module

variable {F : Type u} {V : Type v} {ι : Type v} {κ : Type v}
  [Field F] [AddCommGroup V] [Module F V]

/-- Theorem 13.5.4 (Shoup Theorem 13.20): in a finitely generated vector space `V` over a field
`F`, any two bases `b₁ : Basis ι F V` and `b₂ : Basis κ F V` have index types of the same size,
`Nat.card ι = Nat.card κ`. Both basis index types live in the module universe, as required by
`Basis ι F V`; the field universe `u` is independent of `v`.

The common size is `Module.finrank F V` by `Module.finrank_eq_nat_card_basis`; the source proves
this via Theorem 13.5.3 (a list longer than the dimension cannot be linearly independent). -/
theorem same_card_of_basis_of_finiteDimensional [FiniteDimensional F V]
    (b₁ : Basis ι F V) (b₂ : Basis κ F V) : Nat.card ι = Nat.card κ := by
      exact (Module.finrank_eq_nat_card_basis b₁).symm.trans (Module.finrank_eq_nat_card_basis b₂)

/-- The `Module.Finite` spelling of Theorem 13.5.4, matching the source phrase "finitely
generated" (where `Module.Finite F V` is definitionally `FiniteDimensional F V`). -/
theorem same_card_of_basis_of_finitelyGenerated [Module.Finite F V]
    (b₁ : Basis ι F V) (b₂ : Basis κ F V) : Nat.card ι = Nat.card κ := (Module.finrank_eq_nat_card_basis b₁).symm.trans (Module.finrank_eq_nat_card_basis b₂)

/-- Finite-index corollary of Theorem 13.5.4: two bases indexed by finite types have equal
`Fintype.card`, matching `Module.finrank_eq_card_basis`. -/
theorem card_eq_card_of_basis_of_finiteDimensional [FiniteDimensional F V]
    [Fintype ι] [Fintype κ] (b₁ : Basis ι F V) (b₂ : Basis κ F V) :
    Fintype.card ι = Fintype.card κ := (Module.finrank_eq_card_basis b₁).symm.trans (Module.finrank_eq_card_basis b₂)

/-- A single basis has size equal to `Module.finrank F V`, the common-size invariant used in
Theorem 13.5.4. -/
theorem finrank_eq_of_basis_of_finiteDimensional [FiniteDimensional F V]
    (b : Basis ι F V) : Module.finrank F V = Nat.card ι := by
      exact Module.finrank_eq_nat_card_basis b

-- Theorem 13.5.4 is a bridge to the canonical mathlib facts about the size of a basis.
#check @Module.finrank_eq_card_basis
#check @Module.finrank_eq_nat_card_basis
