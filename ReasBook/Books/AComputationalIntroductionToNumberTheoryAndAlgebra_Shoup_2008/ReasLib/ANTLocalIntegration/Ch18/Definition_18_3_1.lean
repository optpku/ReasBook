/-
Authors: Yankun Wang
-/

module

public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch18.Theorem_18_3_3_AlgorithmMP
public import Mathlib.Algebra.Polynomial.Degree.Defs
public import Mathlib.LinearAlgebra.LinearIndependent.Basic

/-!
# Definition 18.3.1 (Shoup, §18.3): sequences of full rank

For a sequence `Ψ = {αᵢ} : ℕ → V` in an `F`-vector space `V` with minimal polynomial
`φ ∈ F[X]` of degree `m = φ.natDegree`, the sequence is of *full rank* when the initial segment
the first `m` terms is linearly independent. This is the source's standing hypothesis in §18.3.

The reusable owner `GeneratingPolynomial.FullRank F Ψ m` (linear independence of the first `m`
terms) and the owner `GeneratingPolynomial.IsMinimalPolynomial Ψ φ` (the monic generating
polynomial of least degree, `g ⋆ Ψ = 0` if and only if `φ ∣ g`) already live in
`Ch18/Theorem_18_3_3_AlgorithmMP.lean`. This file records the source definition as a thin bridge
specializing `FullRank` to `m = φ.natDegree` under the minimal-polynomial hypothesis; the source's
remark that this property characterizes `φ` as the monic polynomial of least degree annihilating
`Ψ` is exposed there by `IsMinimalPolynomial.monic`, `IsMinimalPolynomial.isGenerating` and
`IsMinimalPolynomial.dvd_of_isGenerating`.
-/

public section

open Polynomial

namespace GeneratingPolynomial

universe u v

variable {F : Type u} {V : Type v} [Field F] [AddCommGroup V] [Module F V]

/-- **Definition 18.3.1** (Shoup, §18.3). Let `F` be a field, `V` an `F`-vector space, and
`Ψ : ℕ → V` a sequence with minimal polynomial `φ ∈ F[X]` over `F` of degree `m = φ.natDegree`.
Then `Ψ` has full rank in the sense of the source, i.e. `FullRank F Ψ φ.natDegree`, exactly when
the initial segment `(Ψ i)ᵢ₌₀^{m-1}` is linearly independent:
`LinearIndependent F (fun i : Fin φ.natDegree ↦ Ψ i)`. -/
theorem isFullRank_iff_linearIndependent_init {Ψ : ℕ → V} {φ : F[X]}
    (hφ : IsMinimalPolynomial Ψ φ) :
    FullRank F Ψ φ.natDegree ↔ LinearIndependent F (fun i : Fin φ.natDegree ↦ Ψ i) :=
  sorry

end GeneratingPolynomial

end
