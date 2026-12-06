/-
Authors: Yankun Wang
-/

module

public import Mathlib.Data.ZMod.Basic
public import Mathlib.Algebra.Ring.Commute

/-!
# Notation 2.5.3: suppressing the modulus in residue-class notation

When the modulus `n` is clear from context the source writes `[a]` for the residue class
`[a]_n`, and — where the explicit class notation is redundant or distracting — simply writes `a`
for `[a]`. The worked illustration is the identity
`(α + [1]_n) * (α - [1]_n) = α ^ 2 - [1]_n` for every `α ∈ Z_n`, which may be written more
simply as `(α + [1]) * (α - [1]) = α ^ 2 - [1]`, or even as `(α + 1) * (α - 1) = α ^ 2 - 1`,
the only reasonable interpretation of the bare symbol `1` being `[1]`.

No new mathematical object is introduced here: the naming convention is exactly the existing
`Int.cast`/`Nat.cast`-into-`ZMod n` dictionary (an integer representative denotes the residue
class it maps to, and every residue class is represented by an integer), and the written identity
is the canonical `mul_self_sub_one` law in any `NonAssocRing`, applied to the residue ring
`ZMod n`, where the bare `1` is `(1 : ZMod n)` via `Int.cast_one`. The item therefore contributes
no new mathematical object and no new declaration: the identity is owned by `mul_self_sub_one`,
and the representative-level dictionary and the general difference-of-squares factorization are
recorded below as `#check`s of their canonical owners.
-/

/-! Canonical mathlib owners of this item's reading: the difference-of-squares-at-one law in any
`NonAssocRing` (the identity itself), the general difference-of-squares factorization it
specializes, and the integer representative dictionary that makes the modulus-suppressed
residue-class notation well defined. -/

public section

/-
Notation 2.5.3: for every `n : ℕ` and every `α : ZMod n` the residue class `[1]_n` is
`(1 : ZMod n)`, so the source's identity `(α + [1]_n) * (α - [1]_n) = α ^ 2 - [1]_n` is the
suppressed-notation identity `(α + 1) * (α - 1) = α ^ 2 - 1`. This is the canonical mathlib law
`mul_self_sub_one`, whose statement at `R = ZMod n` and `a = α` is checked here.

The residue-class dictionary that makes the modulus suppression well defined (`[a]` is the cast of
an integer representative, and every residue class has one) and the general difference-of-squares
factorization that owns the identity are checked after it.
-/
#check (fun (n : ℕ) (α : ZMod n) ↦ mul_self_sub_one α :
  ∀ (n : ℕ) (α : ZMod n), α * α - 1 = (α + 1) * (α - 1))

-- The canonical law `mul_self_sub_one` in any `NonAssocRing`, of which the residue-class identity
-- is the instance at `R = ZMod n` and `a = α`.
#check (mul_self_sub_one :
  ∀ {R : Type} [NonAssocRing R] (a : R), a * a - 1 = (a + 1) * (a - 1))

-- The general difference-of-squares factorization `sq_sub_sq`, whose case `b = 1` is the source
-- identity.
#check (sq_sub_sq :
  ∀ {R : Type} [CommRing R] (a b : R), a ^ 2 - b ^ 2 = (a + b) * (a - b))

-- The residue class `[a]` is the cast of an integer representative of `a`, which is what makes
-- writing a bare integer for a residue class well defined.
#check (ZMod.intCast_zmod_cast :
  ∀ {n : ℕ} (a : ZMod n), ((ZMod.cast a : ℤ) : ZMod n) = a)

-- Every residue class has an integer representative, so the source's bare integer notation always
-- denotes a class.
#check (ZMod.intCast_surjective :
  ∀ {n : ℕ}, Function.Surjective ((↑) : ℤ → ZMod n))

-- Every residue class (for nonzero modulus) is the cast of its natural representative, the
-- natural-number analogue of the integer dictionary above.
#check (ZMod.natCast_zmod_val :
  ∀ {n : ℕ} [NeZero n] (a : ZMod n), (a.val : ZMod n) = a)

end
