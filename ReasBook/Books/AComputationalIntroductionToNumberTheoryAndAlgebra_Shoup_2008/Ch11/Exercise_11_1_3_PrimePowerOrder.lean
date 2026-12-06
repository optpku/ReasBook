/-
Authors: Yankun Wang
-/

module
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.ANTLocal.IntRAM
public import Mathlib.Data.Nat.Totient
public import Mathlib.Data.Nat.Factorization.Basic
public import Mathlib.Data.ZMod.Units
public import Mathlib.GroupTheory.OrderOfElement

@[expose] public section
namespace DiscreteLog

/-- The CRT component is the reduction of the unit itself. -/
def trialQuotient (n : ℕ) (a : (ZMod n)ˣ) (p e : ℕ) : (ZMod (p^e))ˣ :=
  if h : p^e ∣ n then ZMod.unitsMap h a else 1

/-- Each component may have order divisible by primes different from p. -/
noncomputable def primePowerOrder (n : ℕ) (a : (ZMod n)ˣ) (p : ℕ) : ℕ :=
  orderOf (trialQuotient n a p (n.factorization p))

/-- Each trial removes a prime factor from a known order multiple when
the corresponding smaller exponent still kills the unit. -/
def removeOrderFactors {G : Type*} [Group G] [DecidableEq G]
    (a : G) (candidate : ℕ) (factors : List ℕ) : ℕ :=
  factors.foldl (fun k p => if 1 < p ∧ p ∣ k ∧ a ^ (k / p) = 1 then k / p else k) candidate

theorem removeOrderFactors_eq_orderOf {G : Type*} [Group G] [DecidableEq G]
    (a : G) (candidate : ℕ) (factors : List ℕ) (hc : 0 < candidate)
    (hf : ∀ p ∈ factors, p.Prime) (hprod : factors.prod = candidate)
    (ha : a ^ candidate = 1) :
    removeOrderFactors a candidate factors = orderOf a :=
  sorry

end DiscreteLog
