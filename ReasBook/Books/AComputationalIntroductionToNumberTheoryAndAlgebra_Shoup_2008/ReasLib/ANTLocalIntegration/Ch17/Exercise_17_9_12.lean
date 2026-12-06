/-
Authors: Yankun Wang
-/

module

public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch17.Exercise_17_9_10

public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch17.Exercise_17_9_12_FFT
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch17.Exercise_17_9_12_Product
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch17.Exercise_17_9_12_Cost
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.ANTLocal.PolynomialEncoding

open Filter Asymptotics Polynomial Finset

/-!
# Exercise 17.9.12 (printed as EXERCISE 17.23, §17.6 "Faster polynomial arithmetic")

Over a commutative ring `R` with `2_R ∈ R*`, given `g, h ∈ R[X]`, a primitive `2ⁿ`-th root of
unity `ω`, and padding `2ℓ ≤ 2ⁿ < 4ℓ` (`aᵢ = bᵢ = 0` for `i ≥ ℓ`), the algorithm
`FFT(n, ω; a)`, `FFT(n, ω; b)`, pointwise product, `2_R^{-n} · FFT(n, ω⁻¹; γ)` with output
`∑_{i=0}^{2ℓ-2} cᵢ Xⁱ` computes the coefficients of `g · h` in the output range, using `O(ℓ · len(ℓ))` additions/subtractions,
`O(ℓ · len(ℓ))` multiplications by powers of `ω`, and `O(ℓ)` other multiplications.

The core owners live in `Ch17/Exercise_17_9_12_Product.lean` (`prodViaFFT`,
`prodViaFFTOutput`) and `Ch17/Exercise_17_9_12_Cost.lean`
(`prodCostScale`, `addCount`, `subCount`, `omegaMulCount`, `otherMulCount`,
`operationsCount`).
-/

public section

namespace FFT

universe u

variable {R : Type u} [CommRing R] [DecidableEq R]

/-- Exercise 17.9.12 (1) (printed label EXERCISE 17.23): for `2_R ∈ R*`, a primitive `2ⁿ`-th root
of unity `ω`, a supplied primitive `2ⁿ`-th root `omegaInv` with the inverse-root tie-ins
`ω * omegaInv = 1` and `omegaInv * ω = 1`, padding `2ℓ ≤ 2ⁿ < 4ℓ`, and `g, h ∈ R[X]` of length
at most `ℓ` (`g.natDegree < ℓ`, `h.natDegree < ℓ`), the FFT product
`FFT.prodViaFFTOutput` computes the product's coefficients in the output range:
`cᵢ = (g * h).coeff i` for all `i < prodBound ℓ` (i.e. `i ≤ 2ℓ-2` for `ℓ ≥ 1`). This is
`FFT.prodViaFFTOutput_eq_mul` with the source hypotheses; the output truncates `g * h`, so it is
not claimed equal to `g * h` as a polynomial. -/
theorem prodViaFFT_output_eq_mul [Invertible (2 : R)]
    (n ℓ : ℕ) (ω omegaInv : R) (hω : IsPrimitiveRoot ω (2 ^ n))
    (hωInv : IsPrimitiveRoot omegaInv (2 ^ n))
    (hmul : ω * omegaInv = 1) (hωinv_mul : omegaInv * ω = 1)
    (hpad : 2 * ℓ ≤ 2 ^ n) (hub : 2 ^ n < 4 * ℓ)
    (g h : R[X]) (hg : g.natDegree < ℓ) (hh : h.natDegree < ℓ) :
    ∀ i < prodBound ℓ,
      (prodViaFFTOutput n ℓ ω omegaInv g h).coeff i = (g * h).coeff i :=
  sorry

/-- Exercise 17.9.12 (2) (printed label EXERCISE 17.23): for `2_R ∈ R*`, a primitive `2ⁿ`-th root
of unity `ω`, and padding `2ℓ ≤ 2ⁿ < 4ℓ`, the FFT product performs `O(ℓ · len(ℓ))` additions
and subtractions in `R`. Each of the three transforms (`recFFT` on the two padded inputs and on
the pointwise product) performs `addCount n` additions and `subCount n` subtractions, with the
recurrences `c (m + 1) = 2 * c m + 2^m` and `c 0 = 0` of `Ch17/Exercise_17_9_12_Cost.lean`; the
source's padding restricts the pair `(ℓ, n)`, and `len(ℓ) = Nat.size ℓ`. -/
theorem operations_bigO_add_sub :
    (fun p : ℕ × ℕ ↦
          if 2 * p.1 ≤ 2 ^ p.2 ∧ 2 ^ p.2 < 4 * p.1 then
            ((3 * (FFT.addCount p.2 + FFT.subCount p.2) : ℕ) : ℝ)
          else 0) =O[atTop]
        (fun p : ℕ × ℕ ↦ (FFT.prodCostScale p.1 : ℝ)) :=
  sorry

/-- Exercise 17.9.12 (3) (printed label EXERCISE 17.23): for `2_R ∈ R*`, a primitive `2ⁿ`-th root
of unity `ω`, and padding `2ℓ ≤ 2ⁿ < 4ℓ`, the FFT product performs `O(ℓ · len(ℓ))`
multiplications by powers of `ω`. Each transform performs `omegaMulCount n` such
multiplications by the recurrence `omegaMulCount (m + 1) = 2 * omegaMulCount m + 2^m`, counting
`βᵢ · ωⁱ` at every recombination index (including `ω⁰ = 1`); the three transforms are counted
once each. -/
theorem operations_bigO_omega_mul :
    (fun p : ℕ × ℕ ↦
          if 2 * p.1 ≤ 2 ^ p.2 ∧ 2 ^ p.2 < 4 * p.1 then
            ((3 * FFT.omegaMulCount p.2 : ℕ) : ℝ)
          else 0) =O[atTop]
        (fun p : ℕ × ℕ ↦ (FFT.prodCostScale p.1 : ℝ)) :=
  sorry

/-- Exercise 17.9.12 (4) (printed label EXERCISE 17.23): for `2_R ∈ R*`, a primitive `2ⁿ`-th root
of unity `ω`, and padding `2ℓ ≤ 2ⁿ < 4ℓ`, the FFT product performs `O(ℓ)` other
multiplications in `R`: the `2^n` pointwise products `αᵢβᵢ` and the `scalingCount n` scalings
by powers of `2_R` in the scaled inverse transform, combined in `otherMulCount n`. -/
theorem operations_bigO_other_mul :
    (fun p : ℕ × ℕ ↦
          if 2 * p.1 ≤ 2 ^ p.2 ∧ 2 ^ p.2 < 4 * p.1 then
            (FFT.otherMulCount p.2 : ℝ)
          else 0) =O[atTop]
        (fun p : ℕ × ℕ ↦ (p.1 : ℝ)) :=
  sorry

end FFT

end
