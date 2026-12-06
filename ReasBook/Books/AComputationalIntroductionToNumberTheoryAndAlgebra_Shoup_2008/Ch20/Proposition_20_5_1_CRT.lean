/-
Authors: Yankun Wang
-/

module

public import Mathlib.RingTheory.Ideal.Quotient.Operations
public import Mathlib.RingTheory.AdjoinRoot

/-!
# The Chinese-remainder `F`-algebra isomorphism `θ : F[X]/(f) ≃ₐ[F] ∏ᵢ F[X]/(fᵢ)`

Reusable foundation for `Ch20/Proposition_20_5_1.lean` (source Proposition 20.5.1, the setup of
§20.4.2 "Equal degree factorization", Shoup, *A Computational Introduction to Number Theory and
Algebra*).

Setup (source §20.4.2). `F` is a finite field, `f ∈ F[X]` is monic of degree `ℓ > 0`, and
`f = f₁ ⋯ f_r` is a product of distinct monic irreducible polynomials `fᵢ`, each of degree `k`. The
source's `E := F[X]/(f)` is the `F`-algebra obtained from `f`, and `Eᵢ := F[X]/(fᵢ)` is the
degree-`k` extension field of `F`. The Chinese remainder theorem gives an `F`-algebra isomorphism

`θ : E ⟶ E₁ × ⋯ × E_r`, `[g]_f ↦ ([g]_{f₁}, …, [g]_{f_r})`.

This module owns the reusable mathematical object: the `F`-algebra isomorphism

`EdFComplexity.crtAlgEquiv F f : F[X] ⧸ ⨅ i, Ideal.span {f i} ≃ₐ[F] ∀ i, F[X] ⧸ Ideal.span {f i}`

promoted from mathlib's Chinese remainder theorem for ideals
`Ideal.quotientInfRingEquivPiQuotient`, which is a `RingEquiv`; the `F`-algebra promotion uses the
canonical `Algebra F (F[X] ⧸ span {g})` instance and `AlgEquiv.ofRingEquiv`. Its companion bundle
exposes the underlying ring equivalence (`crtAlgEquiv_toRingEquiv`), the componentwise reduction
formula of the source (`crtAlgEquiv_apply`, from `Ideal.quotientInfToPiQuotient_mk'`), surjectivity
(`crtAlgEquiv_surjective`), and the degree-`k` reading `finrank F (F[X] ⧸ span {g}) = g.natDegree`
of the extension fields `Eᵢ`. The hypotheses are kept in the weakest form the CRT owner supports:
a field `F`, a finite index type, and pairwise coprime factors.

The subscript pairing `⟨fᵢ : i ∈ ι⟩` is index-generic; the source-facing statement specializes
to `ι = Fin r`. Conversely, for pairwise coprime factors,
`⨅ i, Ideal.span {f i} = Ideal.span {∏ i, f i}` (mathlib's `Ideal.iInf_span_singleton`), so under
the source hypothesis `f = ∏ i, f i` the domain `F[X] ⧸ ⨅ i, span {f i}` is the source's
`E = F[X]/(f)`.
-/

open Polynomial
open scoped Function

public section

universe u v

namespace EdFComplexity

/-- Proposition 20.5.1 (the Chinese-remainder `F`-algebra isomorphism `θ`): for pairwise coprime
factors `f : ι → F[X]`, the Chinese remainder theorem yields an `F`-algebra isomorphism between
`F[X] ⧸ ⨅ i, span {f i}` and the product `∏ i, F[X] ⧸ span {f i}` of component quotients.

Mathlib's `Ideal.quotientInfRingEquivPiQuotient` is a ring equivalence; this packages it as an
`F`-algebra equivalence using the canonical `Algebra F (F[X] ⧸ span {g})` instances. The source's
`θ : E → E₁ × ⋯ × E_r` is the specialization `ι = Fin r`, `f = ∏ i, f i`, via
`Ideal.iInf_span_singleton`. -/
noncomputable def crtAlgEquiv (F : Type u) [Field F] {ι : Type v} [Fintype ι]
    (f : ι → F[X]) (hc : ∀ i j, i ≠ j → IsCoprime (f i) (f j)) :
    (F[X] ⧸ ⨅ i, Ideal.span {f i}) ≃ₐ[F] (∀ i, F[X] ⧸ Ideal.span {f i}) :=
  AlgEquiv.ofRingEquiv
    (f := Ideal.quotientInfRingEquivPiQuotient (fun i => Ideal.span {f i})
      (fun i j hij => (Ideal.isCoprime_span_singleton_iff _ _).mpr (hc i j hij)))
    (fun _ => IsScalarTower.algebraMap_apply F F[X] _ _)

/-- Unfolding companion for `crtAlgEquiv`: its underlying ring equivalence is exactly mathlib's
Chinese remainder `RingEquiv` `Ideal.quotientInfRingEquivPiQuotient` applied to the ideals
`span {f i}`. -/
theorem crtAlgEquiv_toRingEquiv (F : Type u) [Field F] {ι : Type v} [Fintype ι]
    (f : ι → F[X]) (hc : ∀ i j, i ≠ j → IsCoprime (f i) (f j)) :
    (crtAlgEquiv F f hc).toRingEquiv
      = Ideal.quotientInfRingEquivPiQuotient (fun i => Ideal.span {f i})
          (fun i j hij => (Ideal.isCoprime_span_singleton_iff _ _).mpr (hc i j hij)) :=
  sorry

/-- Componentwise reduction formula of Proposition 20.5.1: the isomorphism `θ` sends the
residue class `[g]_f` of `g ∈ F[X]` (represented by `Ideal.Quotient.mk _ g` in the domain
`F[X] ⧸ ⨅ i, span {f i}`) to the tuple `([g]_{f₁}, …, [g]_{f_r})`, so its `i`-th component is the
class `[g]_{fᵢ}` of `g` modulo `fᵢ`. This is the source's explicit map
`[g]_f ↦ ([g]_{f₁}, …, [g]_{f_r})`. -/
theorem crtAlgEquiv_apply (F : Type u) [Field F] {ι : Type v} [Fintype ι]
    (f : ι → F[X]) (hc : ∀ i j, i ≠ j → IsCoprime (f i) (f j)) (g : F[X]) (i : ι) :
    crtAlgEquiv F f hc (Ideal.Quotient.mk _ g) i = Ideal.Quotient.mk _ g :=
  sorry

/-- Surjectivity of `θ`: the Chinese remainder isomorphism is bijective, so every tuple of residue
classes `([gᵢ]_{fᵢ})` has a preimage `[g]_f`. This is the existence API used when a residue
`αᵢ ∈ Eᵢ` is prescribed componentwise. -/
theorem crtAlgEquiv_surjective (F : Type u) [Field F] {ι : Type v} [Fintype ι]
    (f : ι → F[X]) (hc : ∀ i j, i ≠ j → IsCoprime (f i) (f j)) :
    Function.Surjective (crtAlgEquiv F f hc) :=
  sorry

/-- Degree of an extension field `Eᵢ = F[X]/(g)`: for monic `g ∈ F[X]`, the `F`-dimension of the
quotient `F[X] ⧸ span {g}` is `deg g`. For the source's monic irreducible factor `fᵢ` of degree
`k`, this reads `dim_F Eᵢ = k`, the "extension field of degree `k` over `F`" statement of Prop.
20.5.1. -/
theorem finrank_quotient_span (F : Type u) [Field F] (g : F[X]) :
    Module.finrank F (F[X] ⧸ Ideal.span {g}) = g.natDegree :=
  _root_.finrank_quotient_span_eq_natDegree

/-- The principal-ideal identity `⨅ i, span {f i} = span {∏ i, f i}` for pairwise coprime factors.
Combined with the source hypothesis `f = ∏ i, f i`, it identifies the domain
`F[X] ⧸ ⨅ i, span {f i}` of `θ` with the source's `E = F[X]/(f)`. This is mathlib's
`Ideal.iInf_span_singleton`. -/
theorem iInf_span_eq_span_prod (F : Type u) [Field F] {ι : Type v} [Fintype ι]
    (f : ι → F[X]) (hc : ∀ i j, i ≠ j → IsCoprime (f i) (f j)) :
    (⨅ i, Ideal.span {f i}) = Ideal.span {∏ i, f i} :=
  Ideal.iInf_span_singleton hc

end EdFComplexity
