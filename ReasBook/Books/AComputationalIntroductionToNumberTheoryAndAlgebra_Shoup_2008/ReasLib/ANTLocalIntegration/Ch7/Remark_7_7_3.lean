/-
Authors: Yankun Wang
-/

module

public import Mathlib.GroupTheory.SpecificGroups.Cyclic
public import Mathlib.RingTheory.Ideal.Quotient.Operations
public import Mathlib.Algebra.Polynomial.Basic

/-! # Remark 7 7 3: local Statement stage, source chapter7. -/

@[expose] public section

namespace ANT.Ch7

/-- Prime powers of exponent at least2 are not fields, so cyclicity for their
unit groups requires a separate argument from the field case. -/
theorem prime_power_not_field (p e : ℕ) (hp : Nat.Prime p) (he : 1 < e) :
    ¬ IsField (ZMod (p ^ e)) := by sorry

end ANT.Ch7

end
