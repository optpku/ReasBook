/-
Authors: Yankun Wang
-/

module

public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch2.Notation_2_8_1_MthPowers
public import Mathlib.Data.Nat.Totient

/-!
# Exercise 2.10.1 (Shoup, Exercise 2.33): powers of `Z_n^*` and the gcd with `φ(n)`

Source (Shoup, Exercise 2.33): let `n, m ∈ ℤ` with `n > 0`, and let `d := gcd(m, φ(n))`. Show that

(a) if `d = 1`, then `(Z_n^*)^m = Z_n^*`;
(b) if `α ∈ (Z_n^*)^m`, then `α^(φ(n)/d) = 1`.

Translation dictionary: the residue ring `Z_n` is `ZMod n`, the unit group `Z_n^*` is `(ZMod n)ˣ`,
and the set of `m`th powers `(Z_n^*)^m` is the existing submonoid owner `ZMod.Units.mthPowers n m`.
The source's `d = gcd(m, φ(n))` is the natural number `Nat.gcd m.natAbs (Nat.totient n)`, the
nonnegative representative of `Int.gcd m (Nat.totient n)` (`Int.gcd_eq_natAbs`). Clause (a) states
the equality of subsets by the equality of submonoids `ZMod.Units.mthPowers n m = ⊤`, whose
underlying set is all of `(ZMod n)ˣ`. Clause (b) keeps the exponent `φ(n)/d` as a natural-number
quotient, coerced to an integer exponent.

Statements only; every proof body is `:= sorry`.
-/

namespace ZMod.Units

public section

/-- Exercise 2.10.1 (1) (Shoup, Exercise 2.33 (a)): let `n ≥ 1` and `m : ℤ`, and let
`d = gcd(m, φ(n))` be the nonnegative gcd of `|m|` and `Nat.totient n`. If `d = 1`, then the set
of `m`th powers `(Z_n^*)^m` equals all of `Z_n^*`, i.e. `ZMod.Units.mthPowers n m = ⊤`. -/
theorem mthPowers_eq_top_of_gcd_eq_one {n : ℕ} [NeZero n] (m : ℤ)
    (hd : Nat.gcd m.natAbs (Nat.totient n) = 1) :
    mthPowers n m = ⊤ :=
  sorry

/-- Exercise 2.10.1 (2) (Shoup, Exercise 2.33 (b)): let `n ≥ 1`, `m : ℤ`, and let
`d = gcd(m, φ(n))`. If a unit `α ∈ Z_n^*` lies in the set of `m`th powers `(Z_n^*)^m`, then
`α^(φ(n)/d) = 1` in `Z_n^*`. The division is the natural-number quotient
`Nat.totient n / Nat.gcd m.natAbs (Nat.totient n)`, used as an integer exponent. -/
theorem zpow_totient_div_gcd_eq_one {n : ℕ} [NeZero n] {m : ℤ} {α : (ZMod n)ˣ}
    (hα : α ∈ mthPowers n m) :
    α ^ ((Nat.totient n / Nat.gcd m.natAbs (Nat.totient n) : ℕ) : ℤ) = 1 :=
  sorry

end

end ZMod.Units

-- Canonical vocabulary and anchors used by `Exercise 2.10.1`.
#check ZMod
#check ZMod.Units.mthPowers
#check ZMod.Units.mem_mthPowers
#check ZMod.Units.coe_mthPowers
#check ZMod.card_units_eq_totient
#check Int.gcd_eq_natAbs
#check ZMod.Units.mthPowers_eq_top_of_gcd_eq_one
#check ZMod.Units.zpow_totient_div_gcd_eq_one
