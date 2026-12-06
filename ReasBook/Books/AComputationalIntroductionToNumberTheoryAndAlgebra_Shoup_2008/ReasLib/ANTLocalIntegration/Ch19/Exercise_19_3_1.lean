/-
Authors: Yankun Wang
-/

module

public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch19.Exercise_19_3_1_FrobeniusFixed

/-!
# Exercise 19.3.1

Let `F` be a finite field of cardinality `q`, let `ℓ ≥ 1`, and let `E` be a splitting
field for `X ^ (q ^ ℓ) - X` over `F`. Let `σ` be the `q`-power Frobenius map on `E` over
`F`, and let `K` be the subalgebra of `E` fixed by `σ ^ ℓ`. Then `K` is an extension of
`F` of degree `ℓ`.

In Lean, `σ` is `Ch19.Exercise_19_3_1.qFrobenius F E`, the fixed subalgebra `K` is the
explicit intermediate field `Ch19.Exercise_19_3_1.frobeniusFixedSubfield F E ℓ`, and
"degree" is `Module.finrank`.
-/

public section

universe u v

namespace Ch19.Exercise_19_3_1

variable (F : Type u) (E : Type v) [Field F] [Fintype F] [Field E] [Algebra F E]
  [Algebra.IsAlgebraic F E]

/-- Exercise 19.3.1: if `F` is a finite field of cardinality `q` and `ℓ ≥ 1`, and if `E`
is a splitting field over `F` of `X ^ (q ^ ℓ) - X`, then the subalgebra `K` of `E` fixed
by the `ℓ`-th power of the `q`-power Frobenius `σ` is an extension of `F` of degree `ℓ`,
i.e. `Module.finrank F K = ℓ`. -/
theorem exercise_19_3_1 {ℓ : ℕ} (hℓ : 1 ≤ ℓ)
    (hsplit : (Polynomial.X ^ (Fintype.card F ^ ℓ) - Polynomial.X :
      Polynomial F).IsSplittingField F E) :
    Module.finrank F (frobeniusFixedSubfield F E ℓ) = ℓ :=
  sorry

end Ch19.Exercise_19_3_1
