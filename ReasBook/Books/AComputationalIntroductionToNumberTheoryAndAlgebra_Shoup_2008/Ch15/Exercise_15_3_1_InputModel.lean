/-
Authors: Yankun Wang
-/

module

public import Mathlib.Algebra.Ring.Parity
public import Mathlib.Data.Nat.Prime.Defs
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch3.Exercise_3_7_22

/-!
# Exercise 15.3.1 (foundation): the §15.3 standing input assumptions for the SEF factoring algorithm

Reusable `Prop`-valued owner for Shoup, §15.3 *An algorithm for factoring integers*. Before running
the factoring algorithm on the integer `n` one assumes the four simplifying side conditions

> `n` is odd; `n` is not a perfect power (`n ≠ a ^ b` for `a > 1`, `b > 1`); `n` is not prime; and
> `n` is divisible by no prime up to the smoothness parameter `y`;

together with the standing size hypothesis `n > 1`. The predicate `Ch15.IsFactorInput n y` bundles
exactly these clauses, so every §15.3/§15.4 statement (Remark 15.3.1, Theorem 15.6, …) can take a
single hypothesis `h : IsFactorInput n y` and recover an individual clause through the projection
lemmas `isFactorInput_odd`, `isFactorInput_notPerfectPower`, `isFactorInput_notPrime`,
`isFactorInput_yRough`. The predicate carries no data.

The "not a perfect power" clause reuses the repository owner `Nat.IsPerfectPower`
(`Ch3/Exercise_3_7_22.lean`), which itself already bundles `1 < n`; the roughness clause is stated
prime-wise (`∀ p, p.Prime → p ≤ y → ¬ p ∣ n`), matching the `hrough` hypothesis of
`Ch15.factorization_of_assumptions` and the §15.2 smoothness vocabulary.
-/

public section

namespace Ch15

/-- **Exercise 15.3.1.** The §15.3 standing assumptions on the integer `n` to be factored and the
smoothness parameter `y`: `1 < n`, `n` odd, `n` not a perfect power, `n` not prime, and `n`
divisible by no prime up to `y`. -/
def IsFactorInput (n y : ℕ) : Prop :=
  1 < n ∧ Odd n ∧ ¬ Nat.IsPerfectPower n ∧ ¬ Nat.Prime n ∧ (∀ p, Nat.Prime p → p ≤ y → ¬ p ∣ n)

/-- Normal form of the standing assumptions: `IsFactorInput n y` holds exactly when `n > 1`, `n` is
odd, `n` is not a perfect power, `n` is not prime, and no prime `≤ y` divides `n`. -/
theorem isFactorInput_iff (n y : ℕ) :
    IsFactorInput n y ↔
      1 < n ∧ Odd n ∧ ¬ Nat.IsPerfectPower n ∧ ¬ Nat.Prime n ∧
        (∀ p, Nat.Prime p → p ≤ y → ¬ p ∣ n) :=
  Iff.rfl

/-- The size clause of the standing assumptions: `IsFactorInput n y` implies `1 < n`. -/
theorem isFactorInput_gt_one {n y : ℕ} (h : IsFactorInput n y) : 1 < n :=
  h.1

/-- The oddness clause of the standing assumptions: `IsFactorInput n y` implies `n` is odd. -/
theorem isFactorInput_odd {n y : ℕ} (h : IsFactorInput n y) : Odd n :=
  h.2.1

/-- The "not a perfect power" clause: `IsFactorInput n y` implies `n` is not a perfect power. -/
theorem isFactorInput_notPerfectPower {n y : ℕ} (h : IsFactorInput n y) :
    ¬ Nat.IsPerfectPower n :=
  h.2.2.1

/-- The "not prime" clause: `IsFactorInput n y` implies `n` is not prime. -/
theorem isFactorInput_notPrime {n y : ℕ} (h : IsFactorInput n y) : ¬ Nat.Prime n :=
  h.2.2.2.1

/-- The roughness clause: `IsFactorInput n y` implies `n` is divisible by no prime up to `y`. -/
theorem isFactorInput_yRough {n y : ℕ} (h : IsFactorInput n y) :
    ∀ p, Nat.Prime p → p ≤ y → ¬ p ∣ n :=
  h.2.2.2.2

/-- Assembly form of the standing assumptions: an `n > 1` that is odd, not a perfect power, not
prime, and divisible by no prime up to `y` satisfies `IsFactorInput n y`. -/
theorem isFactorInput_of {n y : ℕ} (hn : 1 < n) (hodd : Odd n) (hpp : ¬ Nat.IsPerfectPower n)
    (hnp : ¬ Nat.Prime n) (hrough : ∀ p, Nat.Prime p → p ≤ y → ¬ p ∣ n) :
    IsFactorInput n y :=
  ⟨hn, hodd, hpp, hnp, hrough⟩

end Ch15

end
