/-
Authors: Yankun Wang
-/

module

public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch18.Remark_18_4_4
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch18.Notation_18_1_1_Pairing
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch18.Definition_18_1_2_Annihilating
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch18.Definition_18_1_3
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch18.Example_18_1_2_PowerSequence
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch18.Theorem_18_3_3_AlgorithmMP
public import Mathlib.Algebra.Polynomial.AlgebraMap
public import Mathlib.RingTheory.PrincipalIdealDomain
public import Mathlib.LinearAlgebra.LinearIndependent.Defs
import all AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch18.Notation_18_1_1_Pairing

/-!
# Example 18.1.2 (Shoup, §18.1): powers of `α` in `F[X]/(f)`

Let `F` be a field, `f ∈ F[X]` monic of degree `ℓ > 0`, `E := F[X]/(f)`, and `α ∈ E`; the
example studies the sequence `Ψ i = αⁱ` of powers of `α`. The quotient `E` carries mathlib's
`F`-algebra structure `Polynomial.instAlgebraQuotientSpan`, through which `F[X] → E` factors,
so that `aeval α g` makes sense in `E` for `g : F[X]`.

The sequence `Ψ` is the power sequence `Ψ i = αⁱ` exposed as `powerSequence` in
`Ch18.Example_18_1_2_PowerSequence`, where `mulSpan α` is multiplication by `α`. The
pairing `g ⋆ Ψ` with `GeneratingPolynomial.star` is `∑ⱼ aⱼ αʲ = g(α)` (`star_powerSequence_eq_sum`
and `star_powerSequence_eq_aeval`), and `(Xⁱ g) ⋆ Ψ = αⁱ g(α)` (`star_shift_powerSequence`).
Hence `g` is a generating polynomial for `Ψ` exactly when `g(α) = 0`
(`isGeneratingPolynomialOfSequence_powerSequence_iff`), so the minimal polynomial `φ` of `Ψ`,
`Polynomial.annIdealGenerator F (mulSpan α)`, is `Polynomial.minpoly F α`
(`annIdealGenerator_mulSpan_eq_minpoly`), and it is nonzero
(`annIdealGenerator_mulSpan_ne_zero`).

Writing `m := φ.natDegree` (the source's degree), the smallest positive `m` for which
`1, α, …, αᵐ` are linearly dependent is exactly the degree of `φ`; this is stated through the
`sInf` of that set of indices. The dimension fact `Module.finrank F E = f.natDegree` is
mathlib's unconditional `finrank_quotient_span_eq_natDegree`, and for `f` monic of positive
degree it gives
`m ≤ f.natDegree` (`natDegree_minpoly_mulSpan_le`), i.e. `m ≤ ℓ` when `f.natDegree = ℓ`
(`natDegree_minpoly_mulSpan_le_of_natDegree_eq`).
-/

@[expose] public section

open Polynomial

namespace GeneratingPolynomial

universe u

variable {F : Type u} [Field F] {f : F[X]} {ℓ : ℕ}

/-- **Example 18.1.2 (1)**. For every `g : F[X]`, the pairing `g ⋆ Ψ` of `g` with the power
sequence `Ψ i = αⁱ` is the finite sum `∑ j ∈ Finset.range (p.natDegree + 1), p.coeff j • α ^ j`. -/
theorem star_powerSequence_eq_sum (α : Polynomial F ⧸ Ideal.span {f}) (p : F[X]) :
    star p (powerSequence α) =
      ∑ j ∈ Finset.range (p.natDegree + 1), p.coeff j • α ^ j :=
  by
  unfold star starCore
  rw [Finsupp.linearCombination_apply]
  change p.sum (fun i a => a • α ^ i) = _
  exact Polynomial.sum_over_range p (fun _ => zero_smul _ _)

/-- **Example 18.1.2 (2)**. The pairing `g ⋆ Ψ` of `g` with `Ψ i = αⁱ` is the evaluation
`g(α) = aeval α g` in the `F`-algebra `E`. -/
theorem star_powerSequence_eq_aeval (α : Polynomial F ⧸ Ideal.span {f}) (p : F[X]) :
    star p (powerSequence α) = aeval α p :=
  by
  rw [star_powerSequence_eq_sum, Polynomial.aeval_eq_sum_range]

/-- **Example 18.1.2 (3)**. For every `i ≥ 0`, `(Xⁱ g) ⋆ Ψ = αⁱ g(α)`. -/
theorem star_shift_powerSequence (α : Polynomial F ⧸ Ideal.span {f}) (p : F[X]) (i : ℕ) :
    star ((X : F[X]) ^ i * p) (powerSequence α) = α ^ i * aeval α p :=
  by
  rw [star_powerSequence_eq_aeval, map_mul, map_pow, aeval_X]

/-- **Example 18.1.2 (4)**. `g` is a generating polynomial for `Ψ` if and only if `g(α) = 0`. -/
theorem isGeneratingPolynomialOfSequence_powerSequence_iff
    (α : Polynomial F ⧸ Ideal.span {f}) (p : F[X]) :
    IsGeneratingPolynomialOfSequence (powerSequence α) p ↔ aeval α p = 0 :=
  sorry

/-- **Example 18.1.2 (5)**. The minimal polynomial `φ` of `Ψ`, i.e. the generator
`annIdealGenerator F (mulSpan α)` of `G(Ψ)`, is the minimal polynomial `minpoly F α` of `α` over
`F`. -/
theorem annIdealGenerator_mulSpan_eq_minpoly
    (hm : f.Monic) (hdeg : 0 < f.natDegree) (α : Polynomial F ⧸ Ideal.span {f}) :
    annIdealGenerator F (mulSpan α) = minpoly F α :=
  sorry

/-- **Example 18.1.2 (6)**. `φ ≠ 0`: if `f` is monic of positive degree then `α : F[X]/(f)` is
integral over `F`, so its minimal polynomial `φ = minpoly F α` is nonzero. -/
theorem annIdealGenerator_mulSpan_ne_zero
    (hm : f.Monic) (hdeg : 0 < f.natDegree) (α : Polynomial F ⧸ Ideal.span {f}) :
    annIdealGenerator F (mulSpan α) ≠ 0 :=
  sorry

/-- **Example 18.1.2 (7)**. The degree `m = φ.natDegree` of the minimal polynomial `φ` of `Ψ` is
the smallest positive `m` for which `1, α, …, αᵐ` are linearly dependent, i.e.
`(minpoly F α).natDegree = sInf {m | 0 < m ∧ ¬ LinearIndependent F (fun i : Fin (m + 1) ↦ α ^ i)}`.
The assumption `α ≠ 0` keeps this set nonempty (`sInf ∅ = 0`). -/
theorem natDegree_minpoly_eq_sInf_linearDependent
    (hm : f.Monic) (hdeg : 0 < f.natDegree) (α : Polynomial F ⧸ Ideal.span {f}) :
    (minpoly F α).natDegree =
      sInf {m : ℕ | 0 < m ∧ ¬ LinearIndependent F
        (fun i : Fin (m + 1) ↦ α ^ (i : ℕ))} :=
  sorry

/-- **Example 18.1.2 (8)**. Since `E = F[X]/(f)` has dimension `ℓ` over `F` with
`f.natDegree = ℓ`, the degree `m` of the minimal polynomial `φ` of `Ψ` satisfies `m ≤ ℓ`. -/
theorem natDegree_minpoly_mulSpan_le_of_natDegree_eq
    (hm : f.Monic) (hdeg : 0 < f.natDegree) (hℓ : f.natDegree = ℓ)
    (α : Polynomial F ⧸ Ideal.span {f}) :
    (annIdealGenerator F (mulSpan α)).natDegree ≤ ℓ :=
  sorry

/-- **Example 18.1.2 (9)**. For every `i ≥ 0`, if `g(α) = 0` then `(Xⁱ g) ⋆ Ψ = αⁱ g(α) = 0`;
hence every shift of `g` is again a generating polynomial for `Ψ`. -/
theorem star_shift_powerSequence_eq_zero_of_aeval_eq_zero
    (α : Polynomial F ⧸ Ideal.span {f}) (p : F[X]) (i : ℕ) (hp : aeval α p = 0) :
    star ((X : F[X]) ^ i * p) (powerSequence α) = 0 :=
  sorry

end GeneratingPolynomial

end
