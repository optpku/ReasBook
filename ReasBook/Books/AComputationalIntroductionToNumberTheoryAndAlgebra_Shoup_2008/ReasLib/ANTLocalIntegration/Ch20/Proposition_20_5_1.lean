/-
Authors: Yankun Wang
-/

module

public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch20.Proposition_20_5_1_CRT
public import Mathlib.RingTheory.AdjoinRoot

/-!
# Proposition 20.5.1: the Chinese-remainder isomorphism `θ : E ≃ₐ[F] E₁ × ⋯ × E_r`

Source Proposition 20.5.1, the setup of §20.4.2 "Equal degree factorization" (Shoup, *A
Computational Introduction to Number Theory and Algebra*).

With `f ∈ F[X]` monic of degree `ℓ > 0` factored as `f = f₁ ⋯ f_r` into distinct monic irreducible
polynomials `fᵢ` each of degree `k`, the source defines `E := F[X]/(f)` and `Eᵢ := F[X]/(fᵢ)` (the
degree-`k` extension field of `F`) and states that the Chinese remainder theorem gives an
`F`-algebra isomorphism

`θ : E ⟶ E₁ × ⋯ × E_r`, `[g]_f ↦ ([g]_{f₁}, …, [g]_{f_r})`.

The reusable owner `EdFComplexity.crtAlgEquiv` lives in `Ch20/Proposition_20_5_1_CRT.lean`; this
file records the source-facing statement and its companions (the reduction formula and the
degree-`k` reading of the extension fields). The source's `Eᵢ = F[X]/(fᵢ)` is written as the
mathlib quotient `F[X] ⧸ Ideal.span {f i}`, and the domain `E = F[X]/(f)` is the quotient
`F[X] ⧸ Ideal.span {f}`. For `f = ∏ i, f i`, the intersection `⨅ i, span {f i}` is `span {f}`,
so `crtTheta` is obtained by transporting `crtAlgEquiv` along that ideal equality.
-/

open Polynomial
open scoped Function

public section

universe u

namespace EdFComplexity

/-- Proposition 20.5.1 (1): by the Chinese remainder theorem there is an `F`-algebra isomorphism `θ`
from `E = F[X]/(f)` to the product `E₁ × ⋯ × E_r`, where `f : Fin r → F[X]` are the distinct monic
irreducible factors of `f₀ = f₁ ⋯ f_r` each of degree `k`, `E = F[X] ⧸ span {f₀}` and
`Eᵢ = F[X] ⧸ span {f i}`. The index set is `Fin r` (the source's `i = 1, …, r`). The map is the
CRT equivalence `crtAlgEquiv` transported along the ideal equality `⨅ i, span {f i} = span {f₀}`
coming from `f₀ = ∏ i, f i` and `iInf_span_eq_span_prod`. -/
noncomputable def crtTheta (F : Type u) [Field F] (r : ℕ) (f : Fin r → F[X]) (f₀ : F[X])
    (hfprod : f₀ = ∏ i, f i) (hc : ∀ i j, i ≠ j → IsCoprime (f i) (f j)) :
    (F[X] ⧸ Ideal.span {f₀}) ≃ₐ[F] (∀ i, F[X] ⧸ Ideal.span {f i}) :=
  (Ideal.quotientEquivAlgOfEq F
      ((congrArg (fun q ↦ Ideal.span {q}) hfprod).trans
        (iInf_span_eq_span_prod F f hc).symm)).trans
    (crtAlgEquiv F f hc)

/-- Proposition 20.5.1 (2): `θ` sends the residue class `[g]_{f₀}` of `g ∈ F[X]` to the tuple
`([g]_{f₁}, …, [g]_{f_r})`, i.e. its `i`-th component is `[g]_{fᵢ}`. This is the source's explicit
definition of the map `θ`. -/
theorem crtTheta_apply (F : Type u) [Field F] (r : ℕ) (f : Fin r → F[X]) (f₀ : F[X])
    (hfprod : f₀ = ∏ i, f i) (hc : ∀ i j, i ≠ j → IsCoprime (f i) (f j)) (g : F[X])
    (i : Fin r) :
    crtTheta F r f f₀ hfprod hc (Ideal.Quotient.mk _ g) i = Ideal.Quotient.mk _ g :=
  sorry

/-- Proposition 20.5.1 (3): for each factor `fᵢ` of degree `k`, the extension field
`Eᵢ = F[X]/(fᵢ)` has `F`-dimension `k`, i.e.
`Module.finrank F (F[X] ⧸ Ideal.span {f i}) = (f i).natDegree`. This is the source's statement that
`Eᵢ` is "the extension field `F[X]/(fᵢ)` of degree `k` over `F`". -/
theorem finrank_crtTheta_component (F : Type u) [Field F] (r : ℕ) (f : Fin r → F[X]) (i : Fin r) :
    Module.finrank F (F[X] ⧸ Ideal.span {f i}) = (f i).natDegree :=
  finrank_quotient_span F (f i)

end EdFComplexity
