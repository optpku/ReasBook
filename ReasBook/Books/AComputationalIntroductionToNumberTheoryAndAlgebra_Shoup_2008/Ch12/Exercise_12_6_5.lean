/-
Authors: Yankun Wang
-/

module

public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch12.Exercise_12_6_5_Hardness
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.ANTLocal.RootReductions

/-!
# Exercise 12.6.5: square roots modulo a composite imply factoring

Source (Shoup, §12.5.3): if the factorization of an odd composite `n` is not known, then there is
no efficient algorithm known for computing square roots modulo `n`. In fact, finding square roots
modulo `n` is at least as hard as factoring `n`, in the sense that a deterministic algorithm
returning a square root of every square unit modulo `n` yields an efficient probabilistic algorithm
that factors `n` with probability at least `1/2`.

The modulus is packaged as the concrete datum `Ch12.Algorithm.FactoringProblem m` (odd, composite,
at most `m` bits), using the deterministic `SquareRootOracle` with its soundness law
`SquareRootOracle.soundOnSquares` and the OR-gcd step `Ch12.Algorithm.orGcdStep`, which succeeds
unless the sampled unit satisfies `β = ±A (β²)`.

Statements only; every theorem body is exactly `:= sorry`.
-/

open ProbabilisticAlgorithm ProbabilisticAlgorithm.Algorithm
open scoped ENNReal

@[expose] public section

namespace Ch12

namespace Algorithm

/-- A probabilistic algorithm that factors the modulus `n`: on each run of its underlying
algorithm on input `n`, it either reports failure or outputs a natural-number candidate divisor
of `n`. -/
structure DivisorAlgorithm (n : ℕ) where
  /-- The underlying probabilistic algorithm, run on the modulus `n`. -/
  run : Algorithm ℕ
  /-- The failure-or-divisor output of one run. -/
  divisor : run.Ω n → Option ℕ

/-- The canonical companion of `DivisorAlgorithm`: a run bundle together with its pointwise
divisor output. -/
def DivisorAlgorithm.ofOutput (n : ℕ) (A : Algorithm ℕ) (divisor : A.Ω n → Option ℕ) :
    DivisorAlgorithm n where
  run := A
  divisor := divisor

/-- `DivisorAlgorithm.ofOutput` has the prescribed underlying algorithm. -/
theorem DivisorAlgorithm.ofOutput_run (n : ℕ) (A : Algorithm ℕ) (divisor : A.Ω n → Option ℕ) :
    (DivisorAlgorithm.ofOutput n A divisor).run = A :=
  sorry

/-- `DivisorAlgorithm.ofOutput` has the prescribed failure-or-divisor output. -/
theorem DivisorAlgorithm.ofOutput_divisor (n : ℕ) (A : Algorithm ℕ)
    (divisor : A.Ω n → Option ℕ) : (DivisorAlgorithm.ofOutput n A divisor).divisor = divisor :=
  sorry

/-- The success event of a single run of a factoring algorithm on `P.n`: it outputs a
nontrivial divisor of `P.n`. -/
def FactorEvent (P : FactoringProblem m) (F : DivisorAlgorithm P.n) : Set (F.run.Ω P.n) :=
  {ω | ∃ d : ℕ, F.divisor ω = some d ∧ NontrivialDivisor P d}

/-- Membership in the success event `FactorEvent`. -/
theorem mem_factorEvent_iff {m : ℕ} (P : FactoringProblem m) (F : DivisorAlgorithm P.n)
    (ω : F.run.Ω P.n) :
    ω ∈ FactorEvent P F ↔ ∃ d : ℕ, F.divisor ω = some d ∧ NontrivialDivisor P d :=
  sorry

/-- Exercise 12.6.5: for every odd composite modulus `n` of at most `m` bits and every sound
deterministic square-root algorithm `A` on `(ZMod n)ˣ`, there is a probabilistic factoring
algorithm for `n` that runs in expected polynomial time and, on input `n`, outputs with
probability at least `1/2` a nontrivial divisor of `n`. -/
theorem Exercise_12_6_5 (m : ℕ) (P : FactoringProblem m) (A : SquareRootOracle P.n)
    (hA : A.soundOnSquares) :
    ∃ F : DivisorAlgorithm P.n,
      F.run.RunsInExpectedPolynomialTime (fun _ ↦ P.size) ∧
        (1 / 2 : ℝ≥0∞) ≤ F.run.P P.n (FactorEvent P F) :=
  sorry

end Algorithm

end Ch12

end

/-! A single efficient root program for all moduli supplies an efficient probabilistic factoring
program. The time bound includes the time spent computing roots. -/
@[expose] public section
namespace ANTLocal.Ch12.SqrtFactoring
open ANTLocal.IntRAM ANTLocal.RandomIntRAM

def EfficientSquareRoot (root : IntRAM.Program) : Prop :=
  ∃ C d Cmem dmem : ℕ, 0 < C ∧ ∀ n : ℕ, 0 < n → ∀ α : (ZMod n)ˣ, IsSquare α →
    ∃ β : (ZMod n)ˣ, β ^ 2 = α ∧
      ComputesWithin root [(n : ℤ), (α.val.val : ℤ)] [(β.val.val : ℤ)]
        ((C : ℝ) * (bitLength (n : ℤ) : ℝ) ^ d) Cmem dmem

theorem factor_from_efficient_square_roots (root : IntRAM.Program) (hroot : EfficientSquareRoot root) :
    ∃ code : RandomIntRAM.Program, ∃ C d Cmem dmem : ℕ, 0 < C ∧ ∀ n : ℕ, 0 < n →
      ExpectedWithin code [(n : ℤ)] (RootReductions.CompleteFactorization n)
        ((C : ℝ≥0∞) * (bitLength (n : ℤ) : ℝ≥0∞) ^ d) Cmem dmem := by sorry

end ANTLocal.Ch12.SqrtFactoring
