/-
Authors: Yankun Wang
-/

module

public import Mathlib.Data.Int.GCD

/-!
# The restricted extended Euclidean subroutine and its sign transport

Source (Shoup, §4.2, Exercise 4.7): the extended Euclidean algorithm is described only for
inputs `a ≥ b ≥ 0`, and the exercise asks for an algorithm that works without any restriction
on the input. This module owns the reusable data side of that construction:

- `RestrictedEeaOut` and `restrictedEea` are the restricted subroutine on the ordered
  nonnegative pair `b ≤ a` (the type `ℕ` encodes `0 ≤ b`), with gcd datum `Nat.gcd a b` and
  Bézout coefficients `Nat.gcdA a b`, `Nat.gcdB a b`.
- `eeaNatTriple` is the order-insensitive helper, calling the restricted subroutine on `(a, b)`
  when `b ≤ a` and on `(b, a)` with the coefficients swapped otherwise.
- `unrestrictedTriple` orders the absolute values of an integer pair, calls `eeaNatTriple` on
  that pair and transports the common sign `sg := (-1) ^ (a.natAbs + b.natAbs)` and
  `signA := (-1) ^ a.natAbs`.

Statements only: every theorem body is `:= sorry`.
-/

public section

/-- `RestrictedEeaOut a b` is the output of the restricted extended Euclidean algorithm on the
ordered nonnegative pair `a ≥ b ≥ 0`: the gcd datum `d = Nat.gcd a b` and Bézout coefficients
`s`, `t : ℤ` with `a * s + b * t = d`. -/
structure RestrictedEeaOut (a b : ℕ) where
  /-- The gcd datum `d` of the restricted subroutine. -/
  d : ℕ
  /-- The coefficient `s` of `a` in the Bézout identity. -/
  s : ℤ
  /-- The coefficient `t` of `b` in the Bézout identity. -/
  t : ℤ
  /-- The gcd condition `d = Nat.gcd a b`. -/
  d_eq : d = Nat.gcd a b
  /-- The Bézout identity `a * s + b * t = d`. -/
  bezout : (a : ℤ) * s + (b : ℤ) * t = (d : ℤ)

namespace RestrictedEeaOut

/-- Projection of the gcd condition of a restricted output. -/
theorem d_eq_spec (a b : ℕ) (out : RestrictedEeaOut a b) : out.d = Nat.gcd a b :=
  out.d_eq

/-- Projection of the Bézout identity of a restricted output. -/
theorem bezout_spec (a b : ℕ) (out : RestrictedEeaOut a b) :
    (a : ℤ) * out.s + (b : ℤ) * out.t = (out.d : ℤ) :=
  out.bezout

/-- Spec of `RestrictedEeaOut a b`: both defining conditions hold, the gcd datum
`d = Nat.gcd a b` and the Bézout identity `a * s + b * t = d`. -/
theorem spec (a b : ℕ) (out : RestrictedEeaOut a b) :
    out.d = Nat.gcd a b ∧ (a : ℤ) * out.s + (b : ℤ) * out.t = (out.d : ℤ) :=
  sorry

end RestrictedEeaOut

/-- `restrictedEeaTriple a b` is the concrete output data of the restricted subroutine on
`b ≤ a`: the gcd datum `Nat.gcd a b` and the Bézout coefficients `Nat.gcdA a b`,
`Nat.gcdB a b`. -/
@[expose] def restrictedEeaTriple (a b : ℕ) : ℕ × ℤ × ℤ :=
  (Nat.gcd a b, Nat.gcdA a b, Nat.gcdB a b)

/-- The gcd component of `restrictedEeaTriple` is `Nat.gcd a b`. -/
theorem restrictedEeaTriple_gcd (a b : ℕ) : (restrictedEeaTriple a b).1 = Nat.gcd a b :=
  rfl

/-- The Bézout identity for the components of `restrictedEeaTriple`: `a * s + b * t = d`. -/
theorem restrictedEeaTriple_bezout (a b : ℕ) :
    (a : ℤ) * (restrictedEeaTriple a b).2.1 + (b : ℤ) * (restrictedEeaTriple a b).2.2 =
      ((restrictedEeaTriple a b).1 : ℤ) :=
  sorry

/-- The restricted extended Euclidean algorithm on the ordered input `b ≤ a`, with the source's
output convention: gcd datum `d = Nat.gcd a b` and Bézout coefficients
`s = Nat.gcdA a b`, `t = Nat.gcdB a b`. This is the subroutine used by the unrestricted
algorithm; only the ordering `b ≤ a` is assumed. -/
def restrictedEea (a b : ℕ) (_ : b ≤ a) : RestrictedEeaOut a b where
  d := (restrictedEeaTriple a b).1
  s := (restrictedEeaTriple a b).2.1
  t := (restrictedEeaTriple a b).2.2
  d_eq := restrictedEeaTriple_gcd a b
  bezout := restrictedEeaTriple_bezout a b

/-- The gcd component of `restrictedEea` is `Nat.gcd a b`. -/
theorem restrictedEea_gcd {a b : ℕ} (hab : b ≤ a) : (restrictedEea a b hab).d = Nat.gcd a b :=
  (restrictedEea a b hab).d_eq

/-- `eeaNatTriple a b` is the concrete output data of the order-insensitive natural subroutine:
the gcd datum `Nat.gcd a b` together with the coefficients of `restrictedEea` on `(a, b)` when
`b ≤ a`, and on `(b, a)` with the coefficients swapped otherwise. -/
def eeaNatTriple (a b : ℕ) : ℕ × ℤ × ℤ :=
  if b ≤ a then
    restrictedEeaTriple a b
  else
    (Nat.gcd a b, Nat.gcdB b a, Nat.gcdA b a)

/-- The gcd component of `eeaNatTriple` is `Nat.gcd a b`, independently of the order. -/
theorem eeaNatTriple_gcd (a b : ℕ) : (eeaNatTriple a b).1 = Nat.gcd a b :=
  sorry

/-- The Bézout identity for the components of `eeaNatTriple`: `a * s + b * t = d`, with no
ordering assumption on `a` and `b`. -/
theorem eeaNatTriple_bezout (a b : ℕ) :
    (a : ℤ) * (eeaNatTriple a b).2.1 + (b : ℤ) * (eeaNatTriple a b).2.2 =
      ((eeaNatTriple a b).1 : ℤ) :=
  sorry

/-- `unrestrictedTriple a b` is the concrete output data of the unrestricted algorithm. For
`(a, b) = (0, 0)` it is `(0, 1, 0)`. Otherwise it calls `eeaNatTriple` on
`(max |a| |b|, min |a| |b|)`, obtaining `(d, s, t)` with `|a| * s + |b| * t = d`, and returns
`(sg * d, signA * s, sg * t)` where `sg := (-1) ^ (a.natAbs + b.natAbs)` and
`signA := (-1) ^ a.natAbs`. -/
def unrestrictedTriple (a b : ℤ) : ℤ × ℤ × ℤ :=
  if a = 0 ∧ b = 0 then (0, 1, 0)
  else
    let out := eeaNatTriple (max a.natAbs b.natAbs) (min a.natAbs b.natAbs)
    let sg : ℤ := (-1 : ℤ) ^ (a.natAbs + b.natAbs)
    let signA : ℤ := (-1 : ℤ) ^ a.natAbs
    (sg * (out.1 : ℤ), signA * out.2.1, sg * out.2.2)

/-- The gcd component of `unrestrictedTriple a b` is a gcd of `a` and `b` up to sign:
`|d| = Int.gcd a b`. -/
theorem unrestrictedTriple_gcd (a b : ℤ) :
    (unrestrictedTriple a b).1.natAbs = Int.gcd a b :=
  sorry

/-- The Bézout identity for the components of `unrestrictedTriple a b`:
`a * s + b * t = d`. -/
theorem unrestrictedTriple_bezout (a b : ℤ) :
    a * (unrestrictedTriple a b).2.1 + b * (unrestrictedTriple a b).2.2 =
      (unrestrictedTriple a b).1 :=
  sorry

end
