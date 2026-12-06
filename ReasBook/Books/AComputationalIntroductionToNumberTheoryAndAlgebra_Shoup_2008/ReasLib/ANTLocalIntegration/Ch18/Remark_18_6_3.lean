/-
Authors: Yankun Wang
-/

module

public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch18.Definition_18_6_5
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch18.Theorem_18_3_3_AlgorithmMP

/-!
# Remark 18.6.3 (Shoup, §18.6): the orbit sequence of `α` under `τ`

For a fixed `τ` acting on `V` and `α : V`, another characterization of the minimal polynomial
`φ_{τ,α}` of `α` under `τ` is that it is the minimal polynomial of the sequence
`Ψ = {τⁱ(α)}ᵢ₌₀^∞`.

The project owns both sides: `AnnihilatingPolynomial.minimalPolyUnder τ α` (the monic-or-zero
generator of `annIdealUnder τ α`) and `GeneratingPolynomial.IsMinimalPolynomial Ψ φ` (the monic
polynomial of least degree generating the sequence `Ψ`). The orbit sequence `seqOrbit τ α i :=
τⁱ(α)` is fed into the sequence API, and the two owners are bridged: `g` generates the orbit
exactly when `g(τ)(α) = 0`. `GeneratingPolynomial.IsMinimalPolynomial` requires monicity, so the
source's zero-polynomial convention (`φ_{τ,α} = 0` when no non-zero polynomial annihilates `α`)
is handled by stating the minimality as the monic-or-zero characterization `AnnsAllUnder τ α`,
avoiding noncanonical monic unit associates of `φ_{τ,α}`.

As in the rest of §18.6 this is stated at the algebra level `[Field F] [Ring A] [Algebra F A]`
with `[Module F V] [Module A V] [IsScalarTower F A V]` and `τ : A`; the source specialization
`τ ∈ L_F(V)` is `A := Module.End F V`, where `(τ ^ i) • α` is `τⁱ(α)`.
-/

public section

open Polynomial

namespace AnnihilatingPolynomial

universe u v w

variable {F : Type u} {A : Type v} {V : Type w}
  [Field F] [Ring A] [Algebra F A] [AddCommGroup V] [Module F V] [Module A V]
  [IsScalarTower F A V]

/-- Remark 18.6.3, orbit sequence: `Ψ i := τⁱ(α) = (τ ^ i) • α` for `α` under `τ`,
packaged as a sequence `ℕ → V` so that the §18.1–18.3 sequence API applies to it. -/
def seqOrbit (τ : A) (α : V) : ℕ → V :=
  fun i ↦ (τ ^ i) • α

/-- Evaluating the orbit sequence `seqOrbit`, the concrete form of `{τⁱ(α)}ᵢ₌₀^∞`:
`seqOrbit τ α i = τⁱ(α) = (τ ^ i) • α`. -/
@[simp]
theorem seqOrbit_apply (τ : A) (α : V) (i : ℕ) :
    seqOrbit τ α i = (τ ^ i) • α :=
  sorry

/-- Remark 18.6.3, generating polynomials. A polynomial `g : F[X]` is a generating
polynomial of the orbit sequence `{τⁱ(α)}ᵢ₌₀^∞` exactly when `g(τ)(α) = 0`, i.e. `g` lies
in the annihilating ideal
`annIdealUnder τ α` of `α` under `τ`. -/
theorem isGeneratingPolynomial_seqOrbit_iff (τ : A) (α : V) (g : Polynomial F) :
    GeneratingPolynomial.IsGeneratingPolynomialOfSequence (seqOrbit τ α) g ↔
      (aeval τ g : A) • α = 0 :=
  sorry

/-- Remark 18.6.3. The source minimal polynomial `φ_{τ,α} = minimalPolyUnder τ α` is the minimal
polynomial of the orbit sequence `{τⁱ(α)}ᵢ₌₀^∞`: it is monic, generates the orbit sequence, and
has least degree among its non-zero generating polynomials. The non-zero-annihilator hypothesis
is the source's nondegenerate case; in the degenerate case `φ_{τ,α} = 0` is not monic and the
orbit sequence has no generating polynomial at all, so `0` is not a sequence minimal
polynomial. -/
theorem isMinimalPolynomial_seqOrbit_iff_minimalPolyUnder (τ : A) (α : V) (φ : Polynomial F)
    (hne : ∃ q : Polynomial F, q ≠ 0 ∧ (aeval τ q : A) • α = 0) :
    GeneratingPolynomial.IsMinimalPolynomial (seqOrbit τ α) φ ↔
      φ = @minimalPolyUnder F A V _ _ _ _ _ τ α :=
  sorry

/-- Remark 18.6.3, monic-or-zero form. `φ` is the minimal polynomial of the orbit
sequence `{τⁱ(α)}ᵢ₌₀^∞` exactly when `φ` satisfies `AnnsAllUnder τ α`, i.e. is monic,
annihilates `α` under `τ`, and divides every annihilator. -/
theorem isMinimalPolynomial_seqOrbit_iff_annsAllUnder (τ : A) (α : V) (φ : Polynomial F)
    (hφ : φ ≠ 0) :
    GeneratingPolynomial.IsMinimalPolynomial (seqOrbit τ α) φ ↔ AnnsAllUnder τ α φ :=
  sorry

/-- Remark 18.6.3 (1). If `φ` is the minimal polynomial `φ_{τ,α}` of `α` under `τ`
(`IsMinimalPolyUnder τ α φ`) and some non-zero polynomial annihilates `α`, then `φ` is the
minimal polynomial of the orbit sequence `{τⁱ(α)}ᵢ₌₀^∞`: monic, generating, and of least
degree among the non-zero generating polynomials. -/
theorem isMinimalPolynomial_seqOrbit_of_isMinimalPolyUnder (τ : A) (α : V)
    (hne : ∃ q : Polynomial F, q ≠ 0 ∧ (aeval τ q : A) • α = 0)
    (φ : Polynomial F) (h : IsMinimalPolyUnder τ α φ) :
    GeneratingPolynomial.IsMinimalPolynomial (seqOrbit τ α) φ :=
  sorry

/-- Remark 18.6.3 (2). Converse direction: if `φ` is the minimal polynomial of the orbit
sequence `{τⁱ(α)}ᵢ₌₀^∞` and some non-zero polynomial annihilates `α`, then `φ` is the source
representative `φ_{τ,α}` (monic, annihilating, dividing every annihilator), i.e.
`AnnsAllUnder τ α φ`. -/
theorem annsAllUnder_of_isMinimalPolynomial_seqOrbit (τ : A) (α : V) (φ : Polynomial F)
    (hne : ∃ q : Polynomial F, q ≠ 0 ∧ (aeval τ q : A) • α = 0)
    (h : GeneratingPolynomial.IsMinimalPolynomial (seqOrbit τ α) φ) :
    AnnsAllUnder τ α φ :=
  sorry

/-- The zero generator agrees on both sides when no nonzero polynomial annihilates the orbit. -/
theorem seqOrbit_sequenceMinpoly_eq (τ : A) (α : V) :
    ANTLocal.Ch18.sequenceMinpoly (F := F) (seqOrbit τ α) = minimalPolyUnder τ α :=
  sorry

end AnnihilatingPolynomial

end
