/-
Authors: Yankun Wang
-/

module

public import Mathlib.LinearAlgebra.Basis.VectorSpace
public import Mathlib.LinearAlgebra.FiniteDimensional.Defs
public import Mathlib.RingTheory.Finiteness.Defs

public section

/-!
# Remark 13.5.1: spanning families contain bases

Shoup, **Remark 13.5.1** (before Theorem 13.18, section 13.5, "Vector spaces and dimension"):
every finitely generated vector space has a basis, and any family spanning a vector space
contains a subfamily that is a basis.

Both clauses are instances of mathlib's `Module.Basis.exists_basis` and the spanning-set
construction `Module.Basis.ofSpan` / `Module.Basis.ofSpan_subset`. The source's finite generating
family is kept explicit as `v : Fin n → V` with `Submodule.span K (Set.range v) = ⊤`; the
set-level clause recovers the family form by taking `s := Set.range v`.
-/

universe u v

namespace Ch13

variable {K : Type u} [Field K] {V : Type v} [AddCommGroup V] [Module K V]

/-- Remark 13.5.1 (1): every finitely generated `K`-vector space has a basis. Finite generation is
the ambient hypothesis `FiniteDimensional K V`; the source's presentation
`V = Submodule.span K (Set.range v)` for a finite family `v` is recovered from
the helper `finiteDimensional_of_finite_spanning`. -/
theorem remark_13_5_1_exists_basis [FiniteDimensional K V] :
    ∃ s : Set V, Nonempty (Module.Basis s K V) := sorry

/-- Finite-family presentation of Remark 13.5.1 (1): if `V` is spanned by the finite family
`v : Fin n → V`, i.e. `V = ⟨v 0, …, v (n - 1)⟩`, then `V` is finitely generated. This bridges the
source's explicit presentation to the `FiniteDimensional K V` hypothesis of
`remark_13_5_1_exists_basis`. -/
theorem finiteDimensional_of_finite_spanning (n : ℕ) (v : Fin n → V)
    (hspan : Submodule.span K (Set.range v) = ⊤) : FiniteDimensional K V := sorry

/-- Remark 13.5.1 (2): any family `s` spanning `V`, i.e. `Submodule.span K s = ⊤`, contains a
subfamily `b ⊆ s` that is a basis of `V`. -/
theorem remark_13_5_1_exists_basis_subset_span (s : Set V)
    (hspan : Submodule.span K s = ⊤) :
    ∃ t : Set V, t ⊆ s ∧ ∃ b : Module.Basis t K V, ∀ i : t, b i = (i : V) := sorry

/-!
Canonical mathlib owners underlying Remark 13.5.1.
-/

#check @Module.Basis.exists_basis
#check @Module.Finite.of_fg
#check @Module.Basis.ofSpan
#check @Module.Basis.ofSpan_subset
#check @Module.Basis.ofSpan_apply_self
#check @Module.Basis.coe_ofSpan

#check @Ch13.remark_13_5_1_exists_basis
#check @Ch13.finiteDimensional_of_finite_spanning
#check @Ch13.remark_13_5_1_exists_basis_subset_span

end Ch13
