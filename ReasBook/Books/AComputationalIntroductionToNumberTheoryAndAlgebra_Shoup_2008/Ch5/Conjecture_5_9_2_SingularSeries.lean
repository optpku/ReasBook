/-
Authors: Yankun Wang
-/

module

public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch5.Conjecture_5_9_2_DicksonOmega
public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Data.Nat.Prime.Defs
public import Mathlib.Topology.Algebra.InfiniteSum.Basic
public import Mathlib.Topology.Algebra.InfiniteSum.Real

/-!
# The singular series `D` of Dickson's conjecture

Shoup, *A Computational Introduction to Number Theory and Algebra*, §5.5.5 ("Sophie Germain
primes"), Conjecture 5.25 (item label "Conjecture 5.9.2"): the conjectured density constant is the
infinite product over the primes

  `D := ∏_p (1 - ω(p) / p) / (1 - 1 / p)^k`,

where `ω(p)` is the local factor `Nat.dicksonOmega` and `k` is the number of linear forms
`a_i * m + b_i`.

This module owns that constant as the real `Nonneg`-valued datum `Nat.dicksonSingularSeries`, read
as a `tprod` over mathlib's prime subtype `Nat.Primes`. Its defining unfolding is recorded here so
that the Conjecture 5.9.2 statement and later §5.5.5 items can import the constant directly.
-/

namespace Nat

open scoped BigOperators

@[expose] public section

/-- The singular series `D` of Dickson's conjecture (Shoup, Conjecture 5.25): the infinite product
`∏_p (1 - ω(p) / p) / (1 - 1 / p)^k` over all primes `p`, realized as a `tprod` over mathlib's prime
subtype `Nat.Primes`, where `ω(p)` is the local factor `Nat.dicksonOmega`. -/
noncomputable def dicksonSingularSeries {k : ℕ} (a : Fin k → ℕ) (b : Fin k → ℤ) : ℝ :=
  ∏' p : Nat.Primes, (1 - (dicksonOmega a b (p : ℕ) : ℝ) / (p : ℝ)) /
    (1 - 1 / (p : ℝ)) ^ k

/-- The defining unfolding of `Nat.dicksonSingularSeries`: the constant `D` is the `tprod` over the
primes of `(1 - ω(p) / p) / (1 - 1 / p)^k`, the normal form for rewriting the singular series into
its prime-indexed sum representation. -/
theorem dicksonSingularSeries_def {k : ℕ} (a : Fin k → ℕ) (b : Fin k → ℤ) :
    dicksonSingularSeries a b =
      ∏' p : Nat.Primes, (1 - (dicksonOmega a b (p : ℕ) : ℝ) / (p : ℝ)) /
        (1 - 1 / (p : ℝ)) ^ k :=
  sorry

end

end Nat
