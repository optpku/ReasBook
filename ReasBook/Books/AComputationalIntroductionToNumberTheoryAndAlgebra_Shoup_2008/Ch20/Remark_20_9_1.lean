/-
Authors: Yankun Wang
-/

module
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch21.Theorem_21_3_2
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch21.Definition_21_2_1

public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch3.Remark_3_3_5_PolynomialTime
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch3.Remark_3_3_5
public import Mathlib.Data.Nat.Prime.Basic
public import Mathlib.Data.Nat.Size

/-!
# Remark 20.9.1: Algorithm AKS is a deterministic polynomial-time primality test

Source passage (Shoup, §21, opening paragraph):

See Shoup, *A Computational Introduction to Number Theory and Algebra* (2008), PDF p. 566.






The historical and editorial sentences are not formalized. The mathematical content is the
existence of a *deterministic* procedure that decides primality of every input `n > 1` and whose
number of steps is bounded by a *polynomial in the input length*, `len = Nat.size`, the chapter's
bit-length convention (`Ch20/Remark_20_6_3.lean`, `Ch20/Proposition_20_5_12.lean`). The size measure
`Nat.size` is from `Mathlib.Data.Nat.Size`. Polynomial time
is `Ch3.IsPolynomialTime` of Remark 3.3.5 (owned by the reusable foundation
`Ch3.Remark_3_3_5_PolynomialTime`): `f n ≤ a n^b + c` eventually, in the form `n^O(1)`.

The procedure is packaged as the structure `AlgorithmAKS`: its executable data `run` (the Bool
answer), `opCount` (the exact unit-cost operation count), and `bound` (the polynomial majorant) are
concrete fields, while the correctness law `run n = true ↔ Nat.Prime n` (for `1 < n`) and the
cost law `opCount n ≤ bound (Nat.size n)` are separate `Prop`-valued fields. The concrete AKS
algorithm and the detailed analysis of Theorems 21.3–21.5 of the source are not reconstructed
here; they provide a later witness for the labeled existence statement
`remark_20_9_1_aks`.
-/

public section

/-- Remark 20.9.1: Algorithm AKS — a deterministic procedure deciding primality together with the
exact operation count, a polynomial majorant and the two laws advertised by the source. `run n` is
the Boolean answer, `opCount n` the number of unit-cost operations on input `n`, and `bound` is a
polynomial-time cost function with `opCount n ≤ bound (Nat.size n)`; the answer is correct exactly
on the source's inputs `n > 1`. -/
structure AlgorithmAKS where
  /-- The deterministic Boolean answer of the procedure on input `n`. -/
  run : ℕ → Bool
  /-- The number of unit-cost operations executed on input `n`. -/
  opCount : ℕ → ℕ
  /-- A polynomial majorant for the running time as a function of the input length. -/
  bound : ℕ → ℕ
  /-- The majorant `bound` grows at most polynomially in its argument. -/
  bound_isPolynomialTime : Ch3.IsPolynomialTime bound
  /-- Correctness: on every source input `n > 1` the procedure accepts exactly the primes. -/
  accepts_iff : ∀ n : ℕ, 1 < n → (run n = true ↔ Nat.Prime n)
  /-- Cost: on every source input `n > 1` the operation count is bounded by the polynomial majorant
  evaluated at the bit length `Nat.size n` of the input. -/
  opCount_le_bound : ∀ n : ℕ, 1 < n → opCount n ≤ bound (Nat.size n)

/-- Remark 20.9.1 (1): correctness of Algorithm AKS — on every input `n > 1` the procedure returns
`true` if and only if `n` is prime. -/
theorem AlgorithmAKS.accepts_iff_source (A : AlgorithmAKS) (n : ℕ) (hn : 1 < n) :
    A.run n = true ↔ Nat.Prime n :=
  sorry

/-- Remark 20.9.1 (2): the running time of Algorithm AKS — on every input `n > 1` the number of
operations is at most the polynomial majorant `A.bound` evaluated at the bit length `Nat.size n`. -/
theorem AlgorithmAKS.opCount_le_bound_source (A : AlgorithmAKS) (n : ℕ) (hn : 1 < n) :
    A.opCount n ≤ A.bound (Nat.size n) :=
  sorry

/-- Remark 20.9.1 (3): the running time of Algorithm AKS is polynomial as a function of the input
length: the composite cost `n ↦ A.opCount n` is dominated by a polynomial-time function of
`Nat.size n`, so it is `n^O(1)` in the input length. -/
theorem AlgorithmAKS.opCount_isPolynomialTime (A : AlgorithmAKS) :
    ∃ bound : ℕ → ℕ, Ch3.IsPolynomialTime bound ∧
      ∀ n : ℕ, 1 < n → A.opCount n ≤ bound (Nat.size n) :=
  sorry

/-- Remark 20.9.1: Algorithm AKS exists — there is a deterministic polynomial-time algorithm for
testing whether a given integer `n > 1` is prime. Its Boolean answer, step count and polynomial
majorant are concrete; correctness on all `n > 1` and the operation bound in the bit length
`Nat.size` are the two laws the source advertises. -/
theorem remark_20_9_1_aks :
    ∃ A : AlgorithmAKS, ∀ n : ℕ, 1 < n → (A.run n = true ↔ Nat.Prime n) :=
  sorry

public section
theorem aks_actual_deterministic_polynomial_time :
    ∃ (program : ANTLocal.IntRAM.Program) (C K D : ℕ), 0 < C ∧
      ∀ n : ℕ, 1 < n →
        (AKS.aks n = true ↔ n.Prime) ∧
        ANTLocal.IntRAM.ComputesWithin program [(n : ℤ)] [if AKS.aks n then 1 else 0]
          ((C : ℝ) * (Nat.size n : ℝ) ^ (33 / 2 : ℝ)) K D := by sorry
end
