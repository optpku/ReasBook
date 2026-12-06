/-
Authors: Yankun Wang
-/

module

public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch18.Definition_18_6_2
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch18.Theorem_18_3_3_AlgorithmMP
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch18.Theorem_18_6_4_Cyclic
public import Mathlib.FieldTheory.Minpoly.Field
public import Mathlib.RingTheory.AdjoinRoot
public import Mathlib.Algebra.Polynomial.Module.AEval

/-!
# Proposition 18.6.3 (Shoup, §18.6): characterizations of the minimal polynomial `φ_τ`

Source (Shoup, *A Computational Introduction to Number Theory and Algebra*, §18.6, following
Theorem 18.7 and Definition 18.6.2). Let `F` be a field, `V` an `F`-vector space and
`τ ∈ L_F(V) = Module.End F V`, with minimal polynomial `φ_τ` over `F`. The source opening
sentence also records that `F[τ]` is isomorphic as an `F`-algebra to `F[X]/(φ_τ)`; this is the
context already formalized by Definition 18.6.2 (`polynomialSubalgebra τ = Algebra.adjoin F {τ}`)
together with the `F[X]`-module isomorphism `⟨1⟩_τ ≃ₗ[F[X]] F[X]/(φ_τ)` of Notation 18.6.2 at
`α = 1`, and is not restated here.

The two characterizations of the source are formalized faithfully using mathlib's
`minpoly F τ` for `φ_τ` (which is `0` exactly when `τ` is transcendental, matching the source's
convention `φ_τ = 0`) and the project owner `GeneratingPolynomial.IsMinimalPolynomial`
(`Ch18/Theorem_18_3_3_AlgorithmMP.lean`) for "the minimal polynomial of a sequence", applied to
the sequence `i ↦ τ ^ i` with `τ ^ 0 = 1 = id`.
-/

@[expose] public section

open Polynomial

namespace AnnihilatingPolynomial

universe u v

variable {F : Type u} {V : Type v} [Field F] [AddCommGroup V] [Module F V]

/-- **Proposition 18.6.3 (1)**: if there exists a non-zero polynomial `g ∈ F[X]` with
`g(τ) = 0`, then `φ_τ = minpoly F τ` is the monic polynomial of least degree with this
property: it is monic and `φ_τ.degree ≤ g.degree` for every non-zero annihilating `g`. -/
theorem minpoly_monic_leastDegree_iff (τ : Module.End F V) :
    (∃ g : F[X], g ≠ 0 ∧ aeval τ g = 0) ↔
      (minpoly F τ).Monic ∧
        ∀ g : F[X], g ≠ 0 → aeval τ g = 0 → (minpoly F τ).degree ≤ g.degree :=
  sorry

/-- **Proposition 18.6.3 (2)**: otherwise, i.e. if no non-zero polynomial `g ∈ F[X]` satisfies
`g(τ) = 0`, then `φ_τ = 0`. -/
theorem minpoly_eq_zero_of_no_annihilator (τ : Module.End F V)
    (h : ¬ ∃ g : F[X], g ≠ 0 ∧ aeval τ g = 0) :
    minpoly F τ = 0 :=
  sorry

/-- **Proposition 18.6.3 (3)**: `φ_τ = minpoly F τ` is the minimal polynomial of the sequence
`{τ ^ i}_{i=0}^{∞}` in the sense of `GeneratingPolynomial.IsMinimalPolynomial`. -/
theorem isMinimalPolynomial_powers (τ : Module.End F V) (h : minpoly F τ ≠ 0) :
    GeneratingPolynomial.IsMinimalPolynomial (fun i : ℕ ↦ τ ^ i) (minpoly F τ) :=
  sorry

/-- Companion of Proposition 18.6.3 (1): if some non-zero polynomial annihilates `τ`, then
`φ_τ = minpoly F τ` is monic. -/
theorem minpoly_monic_of_annihilator (τ : Module.End F V)
    (h : ∃ g : F[X], g ≠ 0 ∧ aeval τ g = 0) :
    (minpoly F τ).Monic :=
  sorry

/-- Companion of Proposition 18.6.3 (1): the minimal polynomial divides every annihilating
polynomial, `minpoly F τ ∣ g` whenever `g(τ) = 0`. -/
theorem minpoly_dvd_of_aeval_eq_zero (τ : Module.End F V) (g : F[X])
    (h : aeval τ g = 0) :
    minpoly F τ ∣ g :=
  sorry

/-- Companion of Proposition 18.6.3 (2) in the positive direction: `φ_τ = minpoly F τ` is
non-zero exactly when some non-zero polynomial annihilates `τ`. -/
theorem minpoly_ne_zero_iff (τ : Module.End F V) :
    minpoly F τ ≠ 0 ↔ ∃ g : F[X], g ≠ 0 ∧ aeval τ g = 0 :=
  sorry

/-- Bridge companion identifying the project's generator `φ_{τ,1} = minimalPolyUnder τ 1` of
the annihilating ideal of the identity endomorphism with mathlib's `minpoly F τ`, i.e. the
source's `φ_τ`. -/
theorem minimalPolyUnder_one_eq_minpoly (τ : Module.End F V) :
    (minimalPolyUnder τ (1 : Module.End F V) : F[X]) = minpoly F τ :=
  sorry

/-- The actual polynomial sequence has the same normalized generator, including the zero case. -/
theorem operator_powers_sequenceMinpoly (τ : Module.End F V) :
    ANTLocal.Ch18.sequenceMinpoly (F := F) (fun i : ℕ => τ ^ i) = minpoly F τ :=
  sorry

/-- Polynomial evaluation identifies the quotient by the minimal polynomial with `F[τ]`. -/
theorem minpoly_quotient_algEquiv (τ : Module.End F V) :
    ∃ e : AdjoinRoot (minpoly F τ) ≃ₐ[F] polynomialSubalgebra τ,
      ∀ g : F[X], (e (AdjoinRoot.mk (minpoly F τ) g) : Module.End F V) = aeval τ g :=
  sorry

end AnnihilatingPolynomial

end
