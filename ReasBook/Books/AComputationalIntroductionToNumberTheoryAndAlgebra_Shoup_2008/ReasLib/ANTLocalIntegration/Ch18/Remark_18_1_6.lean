/-
Authors: Yankun Wang
-/

module

public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch18.Notation_18_1_1_Pairing

/-!
# Remark 18.1.6 (Shoup, §18.1): notation `G(Ψ)` for the generating polynomials

Immediately after introducing generating polynomials (`Definition 18.1.2`), Shoup writes
`G(Ψ)` for the set of all generating polynomials for the sequence `Ψ`:

> Let `G(Ψ)` be the set of all generating polynomials for `Ψ`.

The set is built from the source condition (18.1): `g ∈ G(Ψ)` exactly when
`(Xⁱ * g) ⋆ Ψ = 0` for every `i : ℕ`, using the coefficient pairing `⋆` of `Notation 18.1.1`.
Only the literal source-facing set view together with its membership companion is recorded here.
The ideal structure of `G(Ψ)` is `Theorem 18.1` and is not part of this remark.
-/

public section

open Polynomial

namespace GeneratingPolynomial

universe u v

variable {F : Type u} {V : Type v} [Field F] [AddCommGroup V] [Module F V]

/-- **Remark 18.1.6** (Shoup, §18.1). `G(Ψ)` is the set of all generating polynomials for the
sequence `Ψ`, namely the set of all `g : F[X]` satisfying the source condition (18.1):
`(Xⁱ * g) ⋆ Ψ = 0` for every `i : ℕ`. That `G(Ψ)` is an ideal is `Theorem 18.1`. -/
def generatingPolynomials (Ψ : ℕ → V) : Set F[X] :=
  {g : F[X] | ∀ i : ℕ, (((X : F[X]) ^ i * g) ⋆ Ψ) = (0 : V)}

/-- Membership companion for `G(Ψ)`: `g` lies in `generatingPolynomials Ψ` exactly when `g`
satisfies the source condition (18.1), `(Xⁱ * g) ⋆ Ψ = 0` for every `i : ℕ`. -/
theorem mem_generatingPolynomials_iff (Ψ : ℕ → V) (g : F[X]) :
    g ∈ generatingPolynomials Ψ ↔ ∀ i : ℕ, (((X : F[X]) ^ i * g) ⋆ Ψ) = (0 : V) :=
  sorry

end GeneratingPolynomial

end
