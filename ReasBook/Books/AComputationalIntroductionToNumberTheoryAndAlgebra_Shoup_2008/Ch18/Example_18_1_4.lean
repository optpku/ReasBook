/-
Authors: Yankun Wang
-/

module

public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch18.Example_18_1_2_PowerSequence
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch18.Example_18_1_3
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.ReasLib.ANTLocalIntegration.Ch18.Example_18_1_2

/-!
# Example 18.1.4 (Shoup, §18.1): the power example as a special case

The power example (Example 18.1.2) is the sequence example (Example 18.1.3) for the
substitution `V := E = F[X]/(f)`, `τ := mulSpan α` (multiplication by `α` on `E`), and
`β := 1`. The bridges below identify the iterate sequence `α τ β` with the concrete power
sequence `Ψ i = α ^ i`, transfer the pairing and the generating-polynomial predicate, and
transport the shifted-pairing identity of Example 18.1.3 (2).
-/

public section

open Polynomial

namespace GeneratingPolynomial.AnnihilatingPolynomial

universe u

variable {F : Type u} [Field F] {f : F[X]}

private theorem mulSpan_pow_apply (α : Polynomial F ⧸ Ideal.span {f}) (i : ℕ)
    (x : Polynomial F ⧸ Ideal.span {f}) :
    (GeneratingPolynomial.mulSpan α ^ i) x = α ^ i * x := by
  induction i with
  | zero => simp
  | succ i ih =>
    rw [pow_succ', Module.End.mul_apply, ih, pow_succ', mul_assoc]
    rfl

/-- Example 18.1.4 (Shoup, §18.1). With `V := E = F[X]/(f)`, `τ := mulSpan α` the
`α`-multiplication map on `E`, and `β := 1`, the iterate sequence
`α τ β = (i ↦ τ^i(β))` is the power sequence `Ψ i = α ^ i` of Example 18.1.2. -/
theorem α_mulSpan_one (α : Polynomial F ⧸ Ideal.span {f}) :
    GeneratingPolynomial.α (GeneratingPolynomial.mulSpan α) (1 : Polynomial F ⧸ Ideal.span {f}) =
      GeneratingPolynomial.powerSequence α :=
  by
  funext i
  rw [GeneratingPolynomial.α_apply, mulSpan_pow_apply, mul_one,
    GeneratingPolynomial.powerSequence_apply]

/-- Pointwise form of Example 18.1.4: the `i`-th term under the substitution
`V := E`, `τ := mulSpan α`, `β := 1` is `α ^ i`. -/
theorem α_mulSpan_one_apply (α : Polynomial F ⧸ Ideal.span {f}) (i : ℕ) :
    GeneratingPolynomial.α (GeneratingPolynomial.mulSpan α) (1 : Polynomial F ⧸ Ideal.span {f}) i =
      α ^ i :=
  by
  rw [α_mulSpan_one]

/-- Pairing compatibility for Example 18.1.4: pairing `g` against the iterate sequence
`α (mulSpan α) 1` agrees with pairing against the power sequence. -/
theorem star_α_mulSpan_one (α : Polynomial F ⧸ Ideal.span {f}) (g : F[X]) :
    GeneratingPolynomial.star g
        (GeneratingPolynomial.α (GeneratingPolynomial.mulSpan α) 1) =
      GeneratingPolynomial.star g (GeneratingPolynomial.powerSequence α) :=
  by
  rw [α_mulSpan_one]

/-- Transport of the generating-polynomial predicate for Example 18.1.4: `g` generates the
iterate sequence `α (mulSpan α) 1` of Example 18.1.3 if and only if `g` generates the power
sequence of Example 18.1.2. -/
theorem isGeneratingPolynomialOfSequence_α_mulSpan_one_iff
    (α : Polynomial F ⧸ Ideal.span {f}) (g : F[X]) :
    GeneratingPolynomial.IsGeneratingPolynomialOfSequence
        (GeneratingPolynomial.α (GeneratingPolynomial.mulSpan α) 1) g ↔
      GeneratingPolynomial.IsGeneratingPolynomialOfSequence
        (GeneratingPolynomial.powerSequence α) g :=
  by
  rw [α_mulSpan_one]

/-- Shifted-pairing specialization of Example 18.1.3 (2) to Example 18.1.4: for
`τ := mulSpan α` and `β := 1`, `(X^i g) ⋆ Ψ` is `(τ^i)` applied to `g ⋆ Ψ`. -/
theorem star_shift_α_mulSpan_one (α : Polynomial F ⧸ Ideal.span {f}) (g : F[X]) (i : ℕ) :
    GeneratingPolynomial.star ((X : F[X]) ^ i * g)
        (GeneratingPolynomial.α (GeneratingPolynomial.mulSpan α) 1) =
      (GeneratingPolynomial.mulSpan α ^ i)
        (GeneratingPolynomial.star g
          (GeneratingPolynomial.α (GeneratingPolynomial.mulSpan α) 1)) :=
  by
  rw [α_mulSpan_one, mulSpan_pow_apply, GeneratingPolynomial.star_shift_powerSequence,
    GeneratingPolynomial.star_powerSequence_eq_aeval]

end GeneratingPolynomial.AnnihilatingPolynomial

end
