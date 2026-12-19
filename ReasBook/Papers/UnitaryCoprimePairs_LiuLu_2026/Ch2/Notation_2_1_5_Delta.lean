/-
Authors: Yankun Wang
-/

module

public import Mathlib.Data.PNat.Prime

open PNat

namespace PNat

/--
Notation 2.1.5, equation (2.1): for positive integers `s` and `t`,
`delta s t` is the positive integer `s / gcd (s, t)`.
-/
@[expose] public def delta (s t : ℕ+) : ℕ+ :=
  ⟨(s : ℕ) / Nat.gcd (s : ℕ) (t : ℕ),
    Nat.div_pos (Nat.gcd_le_left (t : ℕ) s.pos) (Nat.gcd_pos_of_pos_left (t : ℕ) s.pos)⟩

/-- Spec of `delta`: its underlying natural number is `s / gcd (s, t)`. -/
@[simp]
public theorem delta_def (s t : ℕ+) :
    (delta s t : ℕ) = (s : ℕ) / Nat.gcd (s : ℕ) (t : ℕ) := rfl

/-- `delta s t` is a positive natural number, so it is at least `1`. -/
public theorem one_le_delta (s t : ℕ+) : 1 ≤ (delta s t : ℕ) := (delta s t).pos

/-- Notation for `δ_(s,t)`, equation (2.1), for positive integers `s` and `t`. -/
scoped notation "δ(" s "," t ")" => PNat.delta s t

/-- The `ℕ`-level view of equation (2.1): for `s, t > 0`, `delta_nat s t` is `s / gcd (s, t)`
as a positive integer. -/
@[expose] public def deltaNat (s t : ℕ) (hs : 0 < s) (ht : 0 < t) : ℕ+ :=
  delta ⟨s, hs⟩ ⟨t, ht⟩

/-- Spec of `deltaNat s t`: its underlying natural number is `s / gcd (s, t)`. -/
@[simp]
public theorem deltaNat_val (s t : ℕ) (hs : 0 < s) (ht : 0 < t) :
    (deltaNat s t hs ht : ℕ) = s / Nat.gcd s t := rfl

/-- `deltaNat s t` is the quotient of `s` by `gcd (s, t)`: multiplying back by the gcd gives `s`. -/
public theorem deltaNat_mul_gcd (s t : ℕ) (hs : 0 < s) (ht : 0 < t) :
    (deltaNat s t hs ht : ℕ) * Nat.gcd s t = s := Nat.div_mul_cancel (Nat.gcd_dvd_left s t)

end PNat
