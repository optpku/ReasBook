/-
Authors: Yankun Wang
-/

module

public import Mathlib.RingTheory.Multiplicity
public import Mathlib.RingTheory.Valuation.PrimeMultiplicity
public import Mathlib.NumberTheory.Padics.PadicVal.Basic
public import Mathlib.Data.Nat.Prime.Basic

/-!
# Exercise 1.3.11

Let `p` be a prime. For all integers `a, b`:

`min (ν_p a) (ν_p b) ≤ ν_p (a + b)`, and

`ν_p (a + b) = ν_p a` whenever `ν_p a < ν_p b`.

The book defines `ν_p` on a nonzero integer `z` as the exponent of `p` in the prime factorization
of `z`, and extends it by `ν_p 0 = ∞` (§1.3). That extension is exactly mathlib's
`emultiplicity (p : ℤ) : ℤ → ℕ∞`, which satisfies `emultiplicity p 0 = ⊤`, so both clauses hold
unconditionally over all `a, b ∈ ℤ`, including the cases `a = 0`, `b = 0`, or `a + b = 0`. The
ℤ-statements below specialize mathlib's general `min_le_emultiplicity_add` and
`emultiplicity_add_of_gt` (over an arbitrary (semi)ring with an arbitrary element `p`) to the
source's arithmetic setting, keeping the prime hypothesis `p.Prime` explicit.
-/

public section

namespace Int

/-- Exercise 1.3.11 (1): for a prime `p` and all integers `a, b`, the `p`-adic valuation satisfies
the ultrametric inequality `min (ν_p a) (ν_p b) ≤ ν_p (a + b)`. With the book's convention
`ν_p 0 = ∞` this holds for all `a, b`, encoded here by the codomain `ℕ∞`. -/
theorem min_le_emultiplicity_add {p : ℕ} (hp : p.Prime) (a b : ℤ) :
    min (emultiplicity (p : ℤ) a) (emultiplicity (p : ℤ) b) ≤ emultiplicity (p : ℤ) (a + b) :=
  sorry

/-- Exercise 1.3.11 (2): for a prime `p` and integers `a, b` with `ν_p a < ν_p b`, the `p`-adic
valuation of `a + b` equals that of `a`: `ν_p (a + b) = ν_p a`. With the book's convention
`ν_p 0 = ∞` this holds for all `a, b`, encoded here by the codomain `ℕ∞`. -/
theorem emultiplicity_add_eq_of_lt {p : ℕ} (hp : p.Prime) {a b : ℤ}
    (h : emultiplicity (p : ℤ) a < emultiplicity (p : ℤ) b) :
    emultiplicity (p : ℤ) (a + b) = emultiplicity (p : ℤ) a :=
  sorry

/-- For a prime `p` and a nonzero integer `z`, the `ℕ`-valued `padicValInt p z` (which is `0` at
`z = 0`) agrees with the `ℕ∞`-valued `emultiplicity (p : ℤ) z`. This bridges the book's
`ℕ`-valued valuation on nonzero integers to the `ℕ∞` owner used in the two clauses above, and is
the transport needed for later `ℚ`/`padicValRat` arguments. -/
theorem padicValInt_eq_emultiplicity {p : ℕ} (hp : p.Prime) {z : ℤ} (hz : z ≠ 0) :
    (padicValInt p z : ℕ∞) = emultiplicity (p : ℤ) z :=
  sorry

end Int

end

-- Canonical mathlib facts behind the statement: the general (semi)ring form of the ultrametric
-- inequality, the strict-inequality equality, the distinct-valuation `min` form, the bundled
-- `AddValuation` owner, and the `ℕ`-valued `padicValInt` bridge.
#check min_le_emultiplicity_add
#check emultiplicity_add_of_gt
#check emultiplicity_add_eq_min
#check multiplicity_addValuation
#check multiplicity_addValuation_apply
#check padicValInt.of_ne_one_ne_zero
