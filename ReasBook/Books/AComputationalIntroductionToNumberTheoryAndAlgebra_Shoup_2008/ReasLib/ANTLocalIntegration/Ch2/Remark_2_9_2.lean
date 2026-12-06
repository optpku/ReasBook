/-
Authors: Yankun Wang
-/

module

public import Mathlib.Data.ZMod.Basic
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch2.Theorem_2_9_1

/-!
# Remark 2.9.2: modulo a prime `p`, the only square roots of `1` are `1` and `-1`, and they are
distinct

See Shoup, *A Computational Introduction to Number Theory and Algebra* (2008), PDF p. 55.




The first clause is the set-level reading of Theorem 2.9.1, owned by `ZMod.sqRootsOne_prime_eq`; the
second clause is distinctness of the two classes for an odd prime, owned by mathlib's
`ZMod.neg_one_ne_one`. The entries below are thin source-facing bridges to those canonical facts.
The closing sentence is motivational prose and is not formalized.
-/

public section

namespace ZMod

/-- Remark 2.9.2 (1): for a prime `p`, the square roots of `1` modulo `p` are exactly the residue
classes `1` and `-1`, i.e. `ZMod.sqRootsOne p = {1, -1}`. -/
theorem twoRootsOnePrime (p : ℕ) [Fact p.Prime] :
    sqRootsOne p = ({1, -1} : Finset (ZMod p)) :=
  sorry

/-- Remark 2.9.2 (2): for an odd prime `p`, the residue classes `1` and `-1` modulo `p` are
distinct, i.e. `(1 : ZMod p) ≠ -1`. -/
theorem one_ne_neg_one_prime (p : ℕ) [Fact p.Prime] (hpodd : Odd p) :
    (1 : ZMod p) ≠ -1 :=
  sorry

end ZMod

end
