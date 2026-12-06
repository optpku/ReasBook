/-
Authors: Yankun Wang
-/

module

public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch5.Notation_5_9_1_SophieGermainCounting
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Topology.Algebra.InfiniteSum.Real

/-!
# The Sophie Germain twin constant `C`

Shoup, *A Computational Introduction to Number Theory and Algebra*, §5.5.5 ("Sophie Germain
primes"), Conjecture 5.24 (item label "Conjecture 5.9.1"): the conjectured density constant of the
Sophie Germain primes is

  `C = 2 * ∏_{p prime, p > 2} p * (p - 2) / (p - 1)^2 ≈ 1.32032`,

the product ranging over all primes `p > 2`.

This module owns the concrete real datum `Nat.sophieGermainConstant` as the doubled `tprod` over
mathlib's prime subtype `Nat.Primes` of local factors that are `1` at the prime `2` and
`p * (p - 2) / (p - 1)^2` for primes `p > 2`. Using the finite-support factor `1` at `p = 2` in
place of a filtered `tprod` keeps the product over the canonical prime subtype total, with no
separate convergence obligation. The source's `≈ 1.32032` is prose about the numerical value and is
not restated here; the factor `2` and the restriction to `p > 2` are part of the defining data.
-/

namespace Nat

open scoped BigOperators

@[expose] public section

/-- The local factor of the Sophie Germain twin constant at a prime `p`: it is `1` at the
exceptional prime `p = 2` and `p * (p - 2) / (p - 1)^2` for primes `p > 2`, so that the product over
all primes below is a `tprod` over the canonical subtype `Nat.Primes`. -/
noncomputable def sophieGermainTwinFactor (p : Nat.Primes) : ℝ :=
  if (p : ℕ) = 2 then 1 else (p : ℝ) * ((p : ℝ) - 2) / ((p : ℝ) - 1) ^ 2

/-- Defining unfolding of `Nat.sophieGermainTwinFactor`: `1` at the prime `2` and
`p * (p - 2) / (p - 1)^2` at every prime `p > 2`. -/
theorem sophieGermainTwinFactor_def (p : Nat.Primes) :
    sophieGermainTwinFactor p =
      if (p : ℕ) = 2 then 1 else (p : ℝ) * ((p : ℝ) - 2) / ((p : ℝ) - 1) ^ 2 :=
  sorry

/-- For primes `p > 2` the local factor `Nat.sophieGermainTwinFactor p` is the source factor
`p * (p - 2) / (p - 1)^2`. -/
theorem sophieGermainTwinFactor_of_two_lt {p : Nat.Primes} (hp : 2 < (p : ℕ)) :
    sophieGermainTwinFactor p = (p : ℝ) * ((p : ℝ) - 2) / ((p : ℝ) - 1) ^ 2 :=
  sorry

/-- The Sophie Germain twin constant `C` (Shoup, Conjecture 5.24, item label "Conjecture 5.9.1"):
`C := 2 * ∏' p : Nat.Primes, p * (p - 2) / (p - 1)^2`, the doubled infinite product of the
local factors `Nat.sophieGermainTwinFactor`, which is `p * (p - 2) / (p - 1)^2` for every prime
`p > 2`. -/
noncomputable def sophieGermainConstant : ℝ := 2 * ∏' p : Nat.Primes, sophieGermainTwinFactor p

/-- Defining unfolding of `Nat.sophieGermainConstant`: `C` is twice the `tprod` of the local
factors `Nat.sophieGermainTwinFactor` over the prime subtype `Nat.Primes`. -/
theorem sophieGermainConstant_def :
    sophieGermainConstant = 2 * ∏' p : Nat.Primes, sophieGermainTwinFactor p :=
  sorry

end

end Nat
