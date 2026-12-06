/-
Authors: Yankun Wang
-/

module

public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch4.Exercise_4_1_6_FibonacciGrowth
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch4.Theorem_4_1_1

/-!
# Exercise 4.5: the Fibonacci inputs make the division bound essentially tight

Source (Shoup): `EXERCISE 4.5`. Let `λ` be a positive integer. Then there exist integers
`a, b` with `a > b > 0` and `λ ≥ log b / log φ`, such that Euclid's algorithm on input `(a, b)`
performs at least `λ` divisions. The constructive witness is the Fibonacci pair
`(fib (λ + 2), fib (λ + 1))`, whose Euclidean trace `ofFibonacci (λ + 1)` performs
`stepCount = λ` divisions, while `Real.logb Real.goldenRatio b ≤ λ`.
-/

@[expose] public section

namespace EuclidSequence

/-- A tightness witness for `EXERCISE 4.5`: the division count `λ`, natural-number inputs
`a > b > 0`, and a concrete Euclidean trace on `(a, b)`. -/
structure FibonacciTightnessWitness where
  /-- The requested number of divisions `λ`. -/
  lam : ℕ
  /-- The first Euclidean input `a`. -/
  a : ℕ
  /-- The second Euclidean input `b`. -/
  b : ℕ
  /-- The source's strict order `b < a`. -/
  hlt : b < a
  /-- The source's positivity condition `0 < b`. -/
  hpos : 0 < b
  /-- The concrete Euclidean trace of the algorithm on `(a, b)`. -/
  trace : EuclidSequenceData a b (Nat.le_of_lt hlt)

/-- The logarithmic and division-count conditions of `EXERCISE 4.5` for a tightness witness:
`logb φ b ≤ λ ≤ trace.stepCount`. -/
def FibonacciTightnessWitness.isValid (w : FibonacciTightnessWitness) : Prop :=
  Real.logb Real.goldenRatio (w.b : ℝ) ≤ (w.lam : ℝ) ∧
    (w.lam : ℝ) ≤ (w.trace.stepCount : ℝ)

/-- `FibonacciTightnessWitness.isValid` holds exactly when both the size hypothesis and the
division-count requirement of `EXERCISE 4.5` hold. -/
theorem FibonacciTightnessWitness.isValid_iff (w : FibonacciTightnessWitness) :
    w.isValid ↔ Real.logb Real.goldenRatio (w.b : ℝ) ≤ (w.lam : ℝ) ∧
      (w.lam : ℝ) ≤ (w.trace.stepCount : ℝ) :=
  Iff.rfl

/-- The Fibonacci tightness witness of `EXERCISE 4.5` at `λ`: the pair
`(a, b) = (fib (λ + 2), fib (λ + 1))` with the Euclidean trace `ofFibonacci (λ + 1)`. -/
def fibonacciTightnessWitness (lam : ℕ) (hlam : 0 < lam) : FibonacciTightnessWitness where
  lam := lam
  a := Nat.fib (lam + 2)
  b := Nat.fib (lam + 1)
  hlt := fib_lt_fib_succ_succ (by omega)
  hpos := Nat.fib_pos.mpr (Nat.succ_pos lam)
  trace := ofFibonacci (lam + 1) (Nat.succ_pos lam)

/-- The first input of the canonical Fibonacci tightness witness is `fib (λ + 2)`. -/
theorem fibonacciTightnessWitness_a (lam : ℕ) (hlam : 0 < lam) :
    (fibonacciTightnessWitness lam hlam).a = Nat.fib (lam + 2) :=
  sorry

/-- The second input of the canonical Fibonacci tightness witness is `fib (λ + 1)`. -/
theorem fibonacciTightnessWitness_b (lam : ℕ) (hlam : 0 < lam) :
    (fibonacciTightnessWitness lam hlam).b = Nat.fib (lam + 1) :=
  sorry

/-- The Euclidean trace of the canonical Fibonacci tightness witness performs exactly
`λ` divisions. -/
theorem fibonacciTightnessWitness_stepCount (lam : ℕ) (hlam : 0 < lam) :
    (fibonacciTightnessWitness lam hlam).trace.stepCount = lam :=
  sorry

/-- The canonical Fibonacci tightness witness satisfies the size hypothesis of
`EXERCISE 4.5`: `logb φ (fib (λ + 1)) ≤ λ` for positive `λ`. -/
theorem fibonacciTightnessWitness_logb (lam : ℕ) (hlam : 0 < lam) :
    Real.logb Real.goldenRatio ((fibonacciTightnessWitness lam hlam).b : ℝ) ≤ (lam : ℝ) :=
  sorry

/-- The canonical Fibonacci tightness witness is valid for every positive `λ`. -/
theorem fibonacciTightnessWitness_isValid (lam : ℕ) (hlam : 0 < lam) :
    (fibonacciTightnessWitness lam hlam).isValid :=
  sorry

/-- Exercise 4.1.6 (= source `EXERCISE 4.5`): for every positive integer `λ` there exist
integers `a > b > 0` with `log b / log φ ≤ λ`, written as
`Real.logb Real.goldenRatio b ≤ λ`, and a Euclidean trace on `(a, b)` performing at least `λ`
divisions; the witness is `(fib (λ + 2), fib (λ + 1))`. -/
theorem Exercise_4_1_6 (lam : ℕ) (hlam : 0 < lam) :
    ∃ w : FibonacciTightnessWitness, w.lam = lam ∧ w.isValid :=
  sorry

end EuclidSequence
