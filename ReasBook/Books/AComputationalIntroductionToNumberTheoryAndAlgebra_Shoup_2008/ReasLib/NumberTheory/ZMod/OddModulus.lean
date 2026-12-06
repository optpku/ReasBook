/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yankun Wang
-/

module

public import Mathlib.Algebra.Ring.Parity

/-!
# Odd moduli

The predicate `ZMod.IsOddModulus` records the standing convention that the modulus of a congruence
problem is odd. It is propositionally identical to `Odd n`, and controls the degenerate behaviour of
the residue ring `ZMod n` through the invertibility of `2`.
-/

public section

namespace ZMod

/-- An odd modulus: the natural number `n` is odd. This is the hypothesis adopted throughout the
discussion of quadratic residues, excluding the technical complications of an even modulus. -/
def IsOddModulus (n : ℕ) : Prop :=
  Odd n

/-- The odd-modulus convention agrees with the canonical oddness predicate `Odd n`. -/
theorem isOddModulus_iff (n : ℕ) : IsOddModulus n ↔ Odd n :=
  sorry

end ZMod

end
