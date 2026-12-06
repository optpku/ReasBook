/-
Authors: Yankun Wang
-/

module

public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch18.Definition_18_1_1
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch18.Theorem_18_3_3_AlgorithmMP

/-!
# Remark 18.1.4 (Shoup, §18.1): a non-zero generating polynomial gives a recurrence

Let `g = ∑_{j ≤ k} aⱼ Xʲ` be a non-zero polynomial generating a sequence `Ψ` in an
`F`-vector space, with `k := g.natDegree` and `aₖ = g.coeff g.natDegree ≠ 0`. The remark observes
that the scalars `cⱼ := -(aⱼ / aₖ)` for `j < k` are recurrence coefficients for `Ψ`:
`α_{k+i} = ∑_{j<k} cⱼ • α_{j+i}` for every `i ≥ 0`.

The generating-polynomial hypothesis uses the existing owner
`GeneratingPolynomial.IsGeneratingPolynomialOfSequence`, and the recurrence convention is the one
of `LinearlyGenerated.IsLinearlyGenerated` from `Ch18/Definition_18_1_1.lean`.
-/

public section

open Polynomial

namespace GeneratingPolynomial

universe u v

variable {F : Type u} {V : Type v} [Field F] [AddCommGroup V] [Module F V]

/-- **Remark 18.1.4** (1). Let `g ≠ 0` be a generating polynomial for `Ψ : ℕ → V`, let
`k := g.natDegree` and `aₖ := g.coeff g.natDegree`, and set `cⱼ := -(g.coeff j / aₖ)` for
`j : Fin k`. Then `Ψ (k + i) = ∑ j : Fin k, cⱼ • Ψ (j + i)` for every `i : ℕ`. -/
theorem coefficients_of_isGeneratingPolynomialOfSequence (Ψ : ℕ → V) (g : F[X])
    (hg : IsGeneratingPolynomialOfSequence Ψ g) (hg0 : g ≠ 0) :
    ∀ i : ℕ,
      Ψ (g.natDegree + i) =
        ∑ j : Fin g.natDegree, (-(g.coeff j / g.coeff g.natDegree)) • Ψ (j + i) :=
  sorry

/-- **Remark 18.1.4** (2). A sequence with a non-zero generating polynomial `g` is linearly
generated: taking the order `k := g.natDegree` and the coefficients
`cⱼ := -(g.coeff j / g.coeff g.natDegree)` yields the recurrence of
`LinearlyGenerated.IsLinearlyGenerated F Ψ`. -/
theorem isLinearlyGenerated_of_isGeneratingPolynomialOfSequence (Ψ : ℕ → V) (g : F[X])
    (hg : IsGeneratingPolynomialOfSequence Ψ g) (hg0 : g ≠ 0) :
    LinearlyGenerated.IsLinearlyGenerated F Ψ :=
  sorry

end GeneratingPolynomial

end
