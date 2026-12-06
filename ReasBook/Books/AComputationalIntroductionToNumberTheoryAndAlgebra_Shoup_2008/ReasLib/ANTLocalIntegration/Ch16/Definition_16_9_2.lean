/-
Authors: Yankun Wang
-/

module

public import Mathlib.FieldTheory.Minpoly.Field
public import Mathlib.RingTheory.AdjoinRoot
public import Mathlib.RingTheory.Adjoin.Polynomial.Basic
public import Mathlib.RingTheory.AlgebraicIndependent.Transcendental
public import Mathlib.RingTheory.Adjoin.Field
public import Mathlib.LinearAlgebra.FiniteDimensional.Basic

/-!
# Definition 16.9.2

"A computational introduction to number theory and algebra", §16.5 (*Minimal polynomials*):

See Shoup, *A Computational Introduction to Number Theory and Algebra* (2008), PDF p. 457.



Here `F` is a field, `E` a commutative `F`-algebra, `α : E`, `ρ` is the evaluation map
`Polynomial.aeval α : F[X] →ₐ[F] E`, `F[α]` is `Algebra.adjoin F {α}`, and `φ = minpoly F α`.

The source hypothesis `φ = 0` is kept verbatim as `minpoly F α = 0`. In a nontrivial `F`-algebra
`E` it is equivalent to `Transcendental F α`, mathlib's canonical owner of the mathematics below:
the bridge `minpoly_eq_zero_iff_transcendental` transfers the source hypothesis to that owner,
and every atomic clause is stated both under the source hypothesis and in `Transcendental` form.

The source notes in this section that `E` is arbitrary; its own remark "unless `E` is trivial,
`φ = 1`" shows that the nontriviality of `E` is a genuine displayed hypothesis of the `φ = 0`
branch, not a technicality.
-/

@[expose] public section

open Polynomial

namespace Ch16

variable {F : Type u} {E : Type v} [Field F] [CommRing E] [Algebra F E]

/-- The image of a polynomial under evaluation at `α` lies in `F[α] = Algebra.adjoin F {α}`. -/
theorem aeval_mem_adjoin_singleton {α : E} (g : F[X]) : aeval α g ∈ Algebra.adjoin F ({α} : Set E) :=
  Algebra.adjoin_singleton_eq_range_aeval F α ▸ AlgHom.mem_range_self (aeval α) g

/-- Definition 16.9.2: in a nontrivial commutative `F`-algebra `E`, the source hypothesis
`φ = minpoly F α = 0` is equivalent to `¬ IsAlgebraic F α`, which for a field of scalars is
exactly `Transcendental F α`. -/
theorem minpoly_eq_zero_iff_not_isAlgebraic [Nontrivial E] (α : E) :
    minpoly F α = 0 ↔ ¬ IsAlgebraic F α :=
  sorry

/-- Definition 16.9.2: in a nontrivial commutative `F`-algebra `E`, the source hypothesis
`φ = minpoly F α = 0` is equivalent to `α` being transcendental over `F`. -/
theorem minpoly_eq_zero_iff_transcendental [Nontrivial E] (α : E) :
    minpoly F α = 0 ↔ Transcendental F α :=
  sorry

/-- Definition 16.9.2 (1), canonical form: for a transcendental `α`, the only polynomial vanishing
at `α` is the zero polynomial, i.e. `Transcendental F α ↔ ∀ g, aeval α g = 0 ↔ g = 0`. -/
theorem transcendental_iff_aeval_eq_zero {α : E} :
    Transcendental F α ↔ ∀ g : F[X], aeval α g = 0 ↔ g = 0 :=
  sorry

/-- Definition 16.9.2 (1): if `φ = minpoly F α = 0`, then no non-zero polynomial vanishes at `α`,
i.e. a polynomial `g` with `g(α) = 0` is zero. -/
theorem aeval_eq_zero_iff_eq_zero_of_minpoly_eq_zero [Nontrivial E] {α : E}
    (h : minpoly F α = 0) (g : F[X]) : aeval α g = 0 ↔ g = 0 :=
  sorry

/-- Definition 16.9.2 (2), canonical form: the evaluation map at a transcendental element is
injective. -/
theorem aeval_injective_of_transcendental {α : E} (h : Transcendental F α) :
    Function.Injective (aeval α : F[X] →ₐ[F] E) :=
  transcendental_iff_injective.mp h

/-- Definition 16.9.2 (2): if `φ = minpoly F α = 0`, then the evaluation map
`ρ = Polynomial.aeval α : F[X] →ₐ[F] E` is injective. -/
theorem aeval_injective_of_minpoly_eq_zero [Nontrivial E] {α : E} (h : minpoly F α = 0) :
    Function.Injective (aeval α : F[X] →ₐ[F] E) :=
  transcendental_iff_injective.mp ((minpoly_eq_zero_iff_transcendental α).mp h)

/-- Definition 16.9.2 (3), canonical form: for transcendental `α`, the subalgebra
`F[α] = Algebra.adjoin F {α}` is isomorphic, as an `F`-algebra, to `F[X]`; the equivalence is the
inverse of evaluation followed by the identification of `F[α]` with the range of `ρ`. -/
noncomputable def adjoinAlgEquivPolynomialOfTranscendental (α : E) (h : Transcendental F α) :
    Algebra.adjoin F ({α} : Set E) ≃ₐ[F] F[X] :=
  ((AlgEquiv.ofInjective (aeval α) (transcendental_iff_injective.mp h)).trans
    (Subalgebra.equivOfEq _ _ (Algebra.adjoin_singleton_eq_range_aeval F α).symm)).symm

/-- Definition 16.9.2 (3): if `φ = minpoly F α = 0`, the subalgebra
`F[α] = Algebra.adjoin F {α}` is isomorphic, as an `F`-algebra, to `F[X]`. -/
noncomputable def adjoinAlgEquivPolynomialOfMinpolyEqZero [Nontrivial E] (α : E)
    (h : minpoly F α = 0) : Algebra.adjoin F ({α} : Set E) ≃ₐ[F] F[X] :=
  adjoinAlgEquivPolynomialOfTranscendental α ((minpoly_eq_zero_iff_transcendental α).mp h)

/-- Definition 16.9.2 (3): the element of `F[α]` corresponding to a polynomial `g` under the
isomorphism `adjoinAlgEquivPolynomialOfTranscendental` evaluates to `g(α)` in `E`. -/
theorem adjoinAlgEquiv_symm_apply {α : E} (h : Transcendental F α) (g : F[X]) :
    (adjoinAlgEquivPolynomialOfTranscendental α h).symm g =
      (⟨aeval α g, aeval_mem_adjoin_singleton g⟩ : Algebra.adjoin F ({α} : Set E)) :=
  sorry

/-- Definition 16.9.2 (3): the forward map of `adjoinAlgEquivPolynomialOfTranscendental` inverts
the restricted evaluation map, i.e. it is a left inverse of `g ↦ g(α)` viewed in `F[α]`. -/
theorem adjoinAlgEquiv_apply {α : E} (h : Transcendental F α)
    (x : Algebra.adjoin F ({α} : Set E)) :
    (⟨aeval α (adjoinAlgEquivPolynomialOfTranscendental α h x),
        aeval_mem_adjoin_singleton (adjoinAlgEquivPolynomialOfTranscendental α h x)⟩ :
        Algebra.adjoin F ({α} : Set E)) = x :=
  sorry

/-- Definition 16.9.2 (3): the source's "`[X]_φ` corresponds to `α`", i.e. the forward map at the
generator `⟨α, _⟩` is the indeterminate `X`. -/
theorem adjoinAlgEquiv_gen {α : E} (h : Transcendental F α) :
    adjoinAlgEquivPolynomialOfTranscendental α h ⟨α, Algebra.subset_adjoin (Set.mem_singleton α)⟩ = X :=
  sorry

/-- Definition 16.9.2 (3): the inverse of the source's correspondence sends `X` to `α` in `F[α]`. -/
theorem adjoinAlgEquiv_symm_X {α : E} (h : Transcendental F α) :
    (adjoinAlgEquivPolynomialOfTranscendental α h).symm X =
      (⟨α, Algebra.subset_adjoin (Set.mem_singleton α)⟩ : Algebra.adjoin F ({α} : Set E)) :=
  sorry

/-- Definition 16.9.2 (3): the source's quotient packaging `F[α] ≃ₐ[F] F[X]/(φ)`, as an
`F`-algebra equivalence `F[α] ≃ₐ[F] AdjoinRoot (minpoly F α)`. -/
noncomputable def adjoinAlgEquivAdjoinRootMinpoly (α : E) :
    Algebra.adjoin F ({α} : Set E) ≃ₐ[F] AdjoinRoot (minpoly F α) :=
  AlgEquiv.adjoinSingletonEquivAdjoinRootMinpoly (F := F) α

/-- Definition 16.9.2 (3): under `φ = minpoly F α = 0`, the quotient `F[X]/(φ)` is `F[X]`, so
`F[α]` is isomorphic as an `F`-algebra to `F[X]` in the source's quotient form. This is the
specialization at `0` of `adjoinAlgEquivAdjoinRootMinpoly`. -/
noncomputable def adjoinAlgEquivAdjoinRoot [Nontrivial E] (α : E) (h : minpoly F α = 0) :
    Algebra.adjoin F ({α} : Set E) ≃ₐ[F] AdjoinRoot (0 : F[X]) :=
  h ▸ adjoinAlgEquivAdjoinRootMinpoly (F := F) (E := E) α

/-- Definition 16.9.2 (4), canonical form: for transcendental `α`, the subalgebra
`F[α]` is not a finite-dimensional `F`-vector space. -/
theorem not_finite_adjoin_of_transcendental {α : E} (h : Transcendental F α) :
    ¬ Module.Finite F (Algebra.adjoin F ({α} : Set E)) :=
  sorry

/-- Definition 16.9.2 (4): if `φ = minpoly F α = 0`, then `F[α]` is not finitely generated as a
vector space over `F`, i.e. `¬ Module.Finite F (Algebra.adjoin F {α})`. -/
theorem not_finite_adjoin_of_minpoly_eq_zero [Nontrivial E] {α : E} (h : minpoly F α = 0) :
    ¬ Module.Finite F (Algebra.adjoin F ({α} : Set E)) :=
  not_finite_adjoin_of_transcendental ((minpoly_eq_zero_iff_transcendental α).mp h)

end Ch16

end
