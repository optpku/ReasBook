/-
Authors: Yankun Wang
-/

module

public import Mathlib.GroupTheory.OrderOfElement
public import Mathlib.Data.ZMod.Units

/-!
# Remark 2.7.5: the order of a power

Source (Shoup, §2.7 "Euler's theorem and Fermat's little theorem", printed page 53):

> The following theorem is sometimes useful in determining the multiplicative order of an element
> in `Z*_n`.

The remark is a forward pointer, not a standalone claim: it announces Theorem 2.15 (Shoup, §2.8),
which states that if `α ∈ Z*_n` has multiplicative order `k`, then for every `m ∈ Z` the
multiplicative order of `α ^ m` is `k / gcd(m, k)`. No new object is introduced by the remark; it
justifies reusing the order-of-a-power identity.

Translation dictionary: the residue ring `Z_n` is `ZMod n`, its unit group `Z*_n` is the finite
commutative group `(ZMod n)ˣ`, and the multiplicative order of an element is mathlib's `orderOf`.
For a finite cancellative monoid — in particular `(ZMod n)ˣ` — this identity is exactly
`orderOf_pow`, mathlib's finite-group lemma in `Mathlib.GroupTheory.OrderOfElement`, recorded below
as a `#check` anchor rather than restated.

## Remark 2.7.5: the order of a power of a unit modulo `n`

The labeled `#check` below records the canonical owner of the announced theorem, and the
source-facing theorem `orderOf_pow_units` states it directly over the unit group `(ZMod n)ˣ`, the
formal reading of `Z*_n`. It is the identity later used to compute multiplicative orders in `Z*_n`.
-/

universe u

public section

/-
Remark 2.7.5 (canonical reuse): the order of a power in a finite group, the identity the remark
points to. It holds for any element `x` of a finite cancellative monoid.
-/
#check (orderOf_pow : ∀ {G : Type u} [LeftCancelMonoid G] [Finite G] {n : ℕ} (x : G),
  orderOf (x ^ n) = orderOf x / Nat.gcd (orderOf x) n)

/-- Remark 2.7.5: the multiplicative order of a power of a unit modulo `n`. For a unit `α` of the
residue ring `ZMod n` — that is, an element of `Z*_n` — and any natural number `m`, the
the multiplicative order of `α ^ m` is the order of `α` divided by `gcd (orderOf α) m`. This is
the announced content of the remark, whose pointer target is Shoup's Theorem 2.15
(`orderOf (α ^ m) = orderOf α / gcd (m, orderOf α)` for `m ∈ Z`). -/
theorem orderOf_pow_units (n m : ℕ) (α : (ZMod n)ˣ) :
    orderOf (α ^ m) = orderOf α / Nat.gcd (orderOf α) m :=
  orderOf_pow (x := α) (n := m)
