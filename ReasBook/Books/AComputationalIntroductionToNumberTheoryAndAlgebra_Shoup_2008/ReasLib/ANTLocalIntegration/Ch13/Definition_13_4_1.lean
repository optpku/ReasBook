/-
Authors: Yankun Wang
-/

module

public import Mathlib.LinearAlgebra.LinearIndependent.Defs
public import Mathlib.LinearAlgebra.Finsupp.LinearCombination
public import Mathlib.LinearAlgebra.Span.Defs
public import Mathlib.LinearAlgebra.Basis.Basic

/-!
# Definition 13.4.1: linear dependence, linear independence, spanning, and bases

Shoup, **Definition 13.4.1** (printed as Definition 13.13, Chapter 13, §13.4 "Linear independence
and bases"): let `M` be an `R`-module and `{α_i}_{i = 1}^n` a family of elements of `M`.

1. The family is linearly dependent over `R` if there are `c_1, …, c_n ∈ R`, not all zero, with
   `c_1 α_1 + ⋯ + c_n α_n = 0_M`.
2. It is linearly independent over `R` if it is not linearly dependent.
3. It spans `M` over `R` if every `α ∈ M` is `c_1 α_1 + ⋯ + c_n α_n` for some coefficients.
4. It is a basis for `M` over `R` if it is linearly independent and spans `M`.

These notions already have canonical owners in mathlib: `LinearIndependent R v` for independence,
its negation `¬ LinearIndependent R v` for dependence,
`∀ α : M, α ∈ Submodule.span R (Set.range v)` (equivalently `Submodule.span R (Set.range v) = ⊤`)
for spanning, and the bundled `Module.Basis ι R M` for a basis. The four atomic labeled statements
below record the textbook clauses as thin characterizations of those owners. Clauses (1)–(3)
concern a family `v : ι → M` at an arbitrary index type `ι`, and the source's sums appear through
`Finsupp.linearCombination`; the canonical finite-sum characterization `linearIndependent_iff'` is
a companion reference from `Mathlib.LinearAlgebra.LinearIndependent.Defs`, not an entry of this
file. Clause (4) is stated for the source's finite ordered tuple `v : Fin n → M`, because the
textbook notion of a basis is a length-`n` assertion. The ambient
`[Semiring R] [AddCommMonoid M] [Module R M]` matches the canonical owners and specializes to the
source's ring-module setting.
-/

public section

universe u v w

variable {R : Type u} {M : Type v} {ι : Type w}
variable [Ring R] [AddCommGroup M] [Module R M]

/-- Definition 13.4.1 (1): the family `{α_i}_{i = 1}^n` is linearly dependent over `R` exactly
when there is a finitely supported coefficient family `l : ι →₀ R` that is not zero and whose
linear combination `∑ i ∈ l.support, l i • v i` vanishes. This is the negation of
`LinearIndependent R v`. -/
theorem linearDependent_iff_exists_ne_zero_linearCombination_eq_zero
    (v : ι → M) :
    ¬ LinearIndependent R v ↔
      ∃ l : ι →₀ R, l ≠ 0 ∧ Finsupp.linearCombination R v l = 0 :=
  sorry

/-- Definition 13.4.1 (2): the family `{α_i}_{i = 1}^n` is linearly independent over `R` exactly
when every finitely supported coefficient family `l : ι →₀ R` with
`∑ i ∈ l.support, l i • v i = 0` is the zero family. -/
theorem linearIndependent_iff_forall_linearCombination_eq_zero_imp_eq_zero
    (v : ι → M) :
    LinearIndependent R v ↔
      ∀ l : ι →₀ R, Finsupp.linearCombination R v l = 0 → l = 0 :=
  sorry

/-- Definition 13.4.1 (3): the family `{α_i}_{i = 1}^n` spans `M` over `R` if and only if every
`α : M` is a finitely supported coefficient combination `∑ i ∈ l.support, l i • v i = c_1 α_1 + ⋯
+ c_n α_n` of the family, which is the pointwise form of membership in
`Submodule.span R (Set.range v)`. -/
theorem spans_iff_forall_exists_finsupp_linearCombination_eq (v : ι → M) :
    (∀ α : M, α ∈ Submodule.span R (Set.range v)) ↔
      ∀ α : M, ∃ l : ι →₀ R, Finsupp.linearCombination R v l = α :=
  sorry

/-- Companion to Definition 13.4.1 (3): the spanning condition `∀ α : M,
α ∈ Submodule.span R (Set.range v)` is equivalent to the canonical range-span equality
`Submodule.span R (Set.range v) = ⊤`. The coefficient form above is then the pointwise
unfolding of this equality. -/
theorem span_range_eq_top_iff_forall_mem (v : ι → M) :
    Submodule.span R (Set.range v) = ⊤ ↔ ∀ α : M, α ∈ Submodule.span R (Set.range v) :=
  sorry

/-- Definition 13.4.1 (4): the family `{α_i}_{i = 1}^n`, listed as the tuple `v : Fin n → M`, is a
basis for `M` over `R` exactly when it is linearly independent and spans `M`. A basis is represented
by the bundled data owner `Module.Basis (Fin n) R M`, and the left side says that a basis with
underlying tuple `v` exists. -/
theorem basis_iff_linearIndependent_and_span_eq_top (n : ℕ) (v : Fin n → M) :
    (∃ b : Module.Basis (Fin n) R M, ⇑b = v) ↔
      LinearIndependent R v ∧ Submodule.span R (Set.range v) = ⊤ :=
  sorry

/-- Construction companion to Definition 13.4.1 (4): a tuple `v : Fin n → M` that is linearly
independent and whose range spans `M` yields the bundled basis `Module.Basis.mk`, whose underlying
map is `v` by `Module.Basis.coe_mk`. -/
theorem basis_mk_of_linearIndependent_and_span_eq_top {n : ℕ} {v : Fin n → M}
    (hli : LinearIndependent R v) (hsp : Submodule.span R (Set.range v) = ⊤) :
    ⇑(Module.Basis.mk hli (le_of_eq hsp.symm)) = v :=
  sorry

end
