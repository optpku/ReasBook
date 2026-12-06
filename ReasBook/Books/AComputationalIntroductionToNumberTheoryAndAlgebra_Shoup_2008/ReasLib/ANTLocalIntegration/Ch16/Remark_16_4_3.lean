/-
Authors: Yankun Wang
-/

module

public import Mathlib.Algebra.Polynomial.AlgebraMap
public import Mathlib.RingTheory.Adjoin.Polynomial.Basic
public import Mathlib.Algebra.Algebra.Subalgebra.Lattice

/-!
# Remark 16.4.3

*A computational introduction to number theory and algebra*, §16.4 (*Polynomial evaluation*):

> As a special case of Theorem 16.7, if `E = R[α]` for some `α ∈ E`, then every
> element of `E` can be expressed as `g(α)` for some `g ∈ R[X]`, and
> `ρ(g(α)) = g(ρ(α))`; hence, the action of `ρ` is completely determined by its
> action on `α`.

Here `E = R[α]` is `Algebra.adjoin R {α} = ⊤` and `g(α)` is `Polynomial.aeval α g`.
The commutation law is the general evaluation law of Theorem 16.4.1 (printed as
Theorem 16.7 in the source) and does not need the generation hypothesis.
-/

public section

open Polynomial

universe u v w

namespace Ch16

/-- Remark 16.4.3 (1): if `E = R[α]`, then every element of `E` can be expressed as
`g(α)` for some `g ∈ R[X]`, that is, `Polynomial.aeval α` is surjective. -/
theorem remark_16_4_3_surjective_of_adjoin {R : Type u} {E : Type v} [CommSemiring R]
    [Semiring E] [Algebra R E] {α : E} (hα : Algebra.adjoin R ({α} : Set E) = ⊤) :
    Function.Surjective (fun g : Polynomial R ↦ Polynomial.aeval α g) := sorry

/-- Remark 16.4.3 (2): `ρ(g(α)) = g(ρ(α))` for every `R`-algebra homomorphism
`ρ : E → E'`, every `α ∈ E`, and every `g ∈ R[X]`. This is the general evaluation
law of Theorem 16.4.1; no generation hypothesis `E = R[α]` is required. -/
theorem remark_16_4_3_aeval_comm {R : Type u} {E : Type v} {E' : Type w}
    [CommSemiring R] [Semiring E] [Semiring E'] [Algebra R E] [Algebra R E']
    (ρ : E →ₐ[R] E') {α : E} (g : Polynomial R) :
    Polynomial.aeval (ρ α) g = ρ (Polynomial.aeval α g) := sorry

/-- Remark 16.4.3 (3): if `E = R[α]`, the action of an `R`-algebra homomorphism
`ρ : E → E'` is completely determined by its action on `α`: two such homomorphisms
agreeing at `α` are equal. -/
theorem remark_16_4_3_determined_on_generator {R : Type u} {E : Type v} {E' : Type w}
    [CommSemiring R] [Semiring E] [Semiring E'] [Algebra R E] [Algebra R E']
    {α : E} (hα : Algebra.adjoin R ({α} : Set E) = ⊤)
    {ρ σ : E →ₐ[R] E'} (h : ρ α = σ α) : ρ = σ := sorry

end Ch16

/- Remark 16.4.3: with `E = R[α]`, the evaluation map is `Polynomial.aeval α`, the
generated subalgebra `R[α]` is its range, and `g(α)` is `Polynomial.aeval α g`. -/
#check @Algebra.adjoin_singleton_eq_range_aeval
#check @Polynomial.aeval_algHom_apply
#check @AlgHom.ext
#check @AlgHom.ext_of_adjoin_eq_top
#check @AlgHom.range_eq_top
