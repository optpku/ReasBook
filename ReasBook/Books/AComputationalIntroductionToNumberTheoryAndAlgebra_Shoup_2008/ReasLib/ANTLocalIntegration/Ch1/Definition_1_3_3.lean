/-
Authors: Yankun Wang
-/

module

public import Mathlib.RingTheory.Multiplicity
public import Mathlib.RingTheory.Valuation.PrimeMultiplicity
public import Mathlib.NumberTheory.Padics.PadicVal.Basic
public import Mathlib.Data.Int.GCD
public import Mathlib.Data.Nat.Prime.Basic

/-!
# Definition 1.3.3

The book extends the prime-adic valuation of a nonzero integer by `ν_p 0 = ∞`.
Mathlib's `_root_.emultiplicity (p : ℤ) : ℤ → ℕ∞` has exactly this convention
(`_root_.emultiplicity (p : ℤ) 0 = ⊤`), so it is used as the extended owner here.
The source-facing statements below record the characterization of the extension, the
bridge to the finite values `padicValInt`, the multiplicativity (1.3) and divisibility
(1.4) clauses, and the gcd/lcm minimum and maximum identities, all without nonzero
side conditions on `a` and `b`.

This item deliberately does not need a new owner: a same-namespace abbreviation
`Int.emultiplicity` would only compete with `_root_.emultiplicity`. The ℤ-specialized
theorems live in `namespace Int`, so every statement writes `_root_.emultiplicity (p : ℤ)`
explicitly instead of the shorter `emultiplicity`.
-/

public section

/-!
The main labeled entry is the canonical identification of `ν_p` (including `ν_p 0 = ∞`)
with the existing mathlib owner `emultiplicity (p : ℤ)`; the companion theorems below are
the ℤ-specialized clauses of Definition 1.3.3.

- Definition 1.3.3: `ν_p` (including `ν_p 0 = ⊤`) is mathlib's extended multiplicity owner.
-/
#check _root_.emultiplicity
#check @emultiplicity_eq_top
#check @emultiplicity_mul

namespace Int

/-- Definition 1.3.3 (1): for a prime `p`, the extended valuation takes the value `∞` exactly
at zero, `ν_p z = ⊤ ↔ z = 0`. -/
theorem emultiplicity_eq_top {p : ℕ} (hp : p.Prime) (z : ℤ) :
    _root_.emultiplicity (p : ℤ) z = ⊤ ↔ z = 0 := sorry

/-- Definition 1.3.3 (2): for a prime `p` and a nonzero integer `z`, the extended valuation
agrees with the finite `ℕ`-valued function `padicValInt p z`; this bridges the `∞`-valued owner
to the book's values on nonzero integers. -/
theorem emultiplicity_eq_padicValInt {p : ℕ} (hp : p.Prime) {z : ℤ} (hz : z ≠ 0) :
    _root_.emultiplicity (p : ℤ) z = (padicValInt p z : ℕ∞) := sorry

/-- Definition 1.3.3 (3): for a prime `p` and arbitrary integers `a, b`, including zero,
the extended valuation satisfies (1.3), `ν_p (a * b) = ν_p a + ν_p b`. -/
theorem emultiplicity_mul {p : ℕ} (hp : p.Prime) (a b : ℤ) :
    _root_.emultiplicity (p : ℤ) (a * b) =
      _root_.emultiplicity (p : ℤ) a + _root_.emultiplicity (p : ℤ) b := sorry

/-- Formula (1.4) compares valuations at every prime, including at zero. -/
theorem emultiplicity_dvd_iff_le (a b : ℤ) :
    a ∣ b ↔ ∀ p : ℕ, p.Prime →
      _root_.emultiplicity (p : ℤ) a ≤ _root_.emultiplicity (p : ℤ) b := by sorry

/-- Definition 1.3.3 (5): for a prime `p` and arbitrary integers `a, b`, the extended
valuation of their gcd is the minimum of their valuations,
`ν_p (gcd a b) = min (ν_p a) (ν_p b)` (with the nonnegative representative `Int.gcd`). -/
theorem emultiplicity_gcd {p : ℕ} (hp : p.Prime) (a b : ℤ) :
    _root_.emultiplicity (p : ℤ) ((Int.gcd a b : ℕ) : ℤ) =
      min (_root_.emultiplicity (p : ℤ) a) (_root_.emultiplicity (p : ℤ) b) := sorry

/-- Definition 1.3.3 (6): for a prime `p` and arbitrary integers `a, b`, the extended
valuation of their lcm is the maximum of their valuations,
`ν_p (lcm a b) = max (ν_p a) (ν_p b)` (with the nonnegative representative `Int.lcm`). -/
theorem emultiplicity_lcm {p : ℕ} (hp : p.Prime) (a b : ℤ) :
    _root_.emultiplicity (p : ℤ) ((Int.lcm a b : ℕ) : ℤ) =
      max (_root_.emultiplicity (p : ℤ) a) (_root_.emultiplicity (p : ℤ) b) := sorry

end Int

end
