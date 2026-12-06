/-
Authors: Yankun Wang
-/

module

public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch12.Exercise_12_3_1_Runner
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch12.Remark_12_3_1_JacobiLoop

/-!
# Exercise 12.3.1 (Shoup, §12.3 "Computing the Jacobi symbol")

For an integer `a` and an odd positive modulus `n`, the source gives the repeated Jacobi-symbol
algorithm: reduce `a` modulo `n`, return `σ` when the reduced numerator vanishes and `n = 1`,
return `0` when it vanishes and `n ≠ 1`, otherwise split `a = 2 ^ h * a₀` with `a₀` odd, update
`σ` by the `(2 | n)` and reciprocity signs, and exchange `(a, n)` for `(n, a₀)`. The concrete
run and its per-pass work are `Ch12.jacobiRun` and `Ch12.jacobiStepCost` in
`Ch12.Exercise_12_3_1_Runner`.
-/

open NumberTheorySymbols

public section

/-- Exercise 12.3.1 (1): the algorithm correctly computes the Jacobi symbol `J(a | n)`; the
accumulated sign of the terminal state of the actual run is `J(a | n)`. -/
theorem exercise_12_3_1_correct (a : ℤ) (n : ℕ) (hn_pos : 0 < n) (hn_odd : Odd n) :
    (jacobiRun a n).σ = J(a | n) := sorry

/-- Exercise 12.3.1 (2): the running time `O(len(a) len(n))`, in the elementary-operation count
of the loop passes executed by the actual run. -/
theorem exercise_12_3_1_time (a : ℤ) :
    (fun n : ℕ ↦ (jacobiRunCost a n : ℝ))
      =O[Filter.atTop] (fun n : ℕ ↦ ((jacobiLen a * jacobiLen (n : ℤ) : ℕ) : ℝ)) := sorry

theorem exercise_12_3_1_uniform_time :
    ∃ C : ℕ, 0 < C ∧ ∀ (a : ℤ) (n : ℕ), 0 < n → Odd n →
      jacobiRunCost a n ≤ C * jacobiLen a * jacobiLen (n : ℤ) :=
  jacobiRunCost_uniform


end
