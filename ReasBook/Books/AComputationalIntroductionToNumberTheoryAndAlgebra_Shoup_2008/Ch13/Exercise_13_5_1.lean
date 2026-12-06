/-
Authors: Yankun Wang
-/

module

public import Mathlib.LinearAlgebra.Dimension.Constructions
public import Mathlib.LinearAlgebra.FiniteDimensional.Defs

/-!
# Exercise 13.5.1: dimension of a finite product of vector spaces

Shoup, **Exercise 13.5.1** (Exercise 13.18, section 13.5, "Vector spaces and dimension"): if
`V₁, …, Vₙ` are finite dimensional vector spaces over a field `F`, then the product
`V₁ × ⋯ × Vₙ` has dimension `∑_{i = 1}^n dim_F (Vᵢ)`.

Mathlib owns this fact through the canonical `Module.finrank_pi_fintype`, which states the
equality for a finite index type `ι` and a family `M : ι → Type*` of finite modules over a
semiring with the strong rank condition. A field satisfies those hypotheses, so this item is a
pure canonical reuse: the source-facing entry below is a labeled, fully typed `#check` of that
owner, followed by auxiliary checks of the related canonical declarations.
-/

universe u v w

/-
Exercise 13.5.1: if `V₁, …, Vₙ` are finite dimensional vector spaces over a field `F`, then the
product `V₁ × ⋯ × Vₙ` has dimension `∑_{i = 1}^n dim_F (Vᵢ)`.

Formalized with a finite index type `ι` in place of `Fin n` and a family `M : ι → Type w` of
modules over a semiring `R` satisfying the strong rank condition, so `(i : ι) → M i` is the
source's product `V₁ × ⋯ × Vₙ` and `Module.finrank R (M i)` is `dim_F (Vᵢ)`. The source
hypotheses `[Field F]` and finite dimensionality are instances of the semiring, strong rank
condition, `Module.Free`, and `Module.Finite` assumptions, and instantiating `ι := Fin n` recovers
the literal statement for a finite product of finite dimensional vector spaces.
-/
#check (Module.finrank_pi_fintype :
    ∀ (R : Type u) [Semiring R] [StrongRankCondition R] {ι : Type v} [Fintype ι]
      {M : ι → Type w} [∀ i, AddCommMonoid (M i)] [∀ i, Module R (M i)]
      [∀ i, Module.Free R (M i)] [∀ i, Module.Finite R (M i)],
      Module.finrank R ((i : ι) → M i) = ∑ i, Module.finrank R (M i))

-- Auxiliary canonical declarations: the finite dimensional Pi instance, the binary-product
-- companion, and the pointwise-sum-of-functions helper.
#check (FiniteDimensional.finiteDimensional_pi' :
    ∀ (K : Type u) [DivisionRing K] {ι : Type v} [Finite ι] (M : ι → Type w)
      [∀ i, AddCommGroup (M i)] [∀ i, Module K (M i)] [∀ i, FiniteDimensional K (M i)],
      FiniteDimensional K ((i : ι) → M i))
#check (Module.finrank_prod :
    ∀ {R : Type u} {M : Type v} {M' : Type w} [Semiring R]
      [AddCommMonoid M] [AddCommMonoid M'] [Module R M] [Module R M'] [StrongRankCondition R]
      [Module.Free R M] [Module.Free R M'] [Module.Finite R M] [Module.Finite R M'],
      Module.finrank R (M × M') = Module.finrank R M + Module.finrank R M')
#check (Fintype.sum_apply :
    ∀ {ι : Type u} {α : Type v} {M : α → Type w} [Fintype ι]
      [∀ a, AddCommMonoid (M a)] (a : α) (g : ι → (a : α) → M a),
      (∑ c, g c) a = ∑ c, g c a)
