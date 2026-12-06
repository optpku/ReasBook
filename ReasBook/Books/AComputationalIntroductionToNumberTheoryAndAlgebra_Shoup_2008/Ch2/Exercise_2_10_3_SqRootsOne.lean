/-
Authors: Yankun Wang
-/

module

public import Mathlib.Data.ZMod.Basic

/-!
# Square roots of `1` modulo `n`: the reusable owner `ZMod.sqRootsOne`

Primitive, independently importable API for "the square roots of `1` modulo `n`" over the residue
ring `ZMod n`. The source (`Shoup, Exercise 2.35`, formalized item `Exercise 2.10.3`) asks for the
explicit roots at the moduli `4`, `8`, `16`; those enumerations live in the item file, while the
owner and its membership/`IsSquare` bridges live here so that later items
(`Ch2.Theorem_2_9_1`, `Ch2.Remark_2_9_1`) can import the primitive API directly without pulling in
the exercise's enumerations.

This module imports only `Mathlib.Data.ZMod.Basic` and must never import `Ch2.Exercise_2_10_3`.
-/

public section

namespace ZMod

/-- The square roots of `1` modulo `n`, as an explicit finite set: the solution set
`{x : ZMod n | x ^ 2 = 1}` of the congruence `x ^ 2 ≡ 1 (mod n)`, converted to a `Finset` of the
residue ring `ZMod n`. -/
def sqRootsOne (n : ℕ) [NeZero n] : Finset (ZMod n) :=
  {x : ZMod n | x ^ 2 = 1}.toFinset

/-- The membership criterion exposing `ZMod.sqRootsOne`: a residue class `x ∈ ZMod n` lies in
`ZMod.sqRootsOne n` exactly when it satisfies the congruence `x ^ 2 ≡ 1 (mod n)`, i.e.
`x ^ 2 = 1` in `ZMod n`. -/
theorem mem_sqRootsOne {n : ℕ} [NeZero n] (x : ZMod n) :
    x ∈ sqRootsOne n ↔ x ^ 2 = 1 :=
  sorry

/-- Bridge to the "quadratic residue" vocabulary of §2.8: `1` is a square in `ZMod n` exactly when
the solution set `ZMod.sqRootsOne n` is nonempty, so `IsSquare (1 : ZMod n)` and the enumeration of
the roots of `1` describe the same object. -/
theorem isSquare_one_iff_sqRootsOne_nonempty {n : ℕ} [NeZero n] :
    IsSquare (1 : ZMod n) ↔ (sqRootsOne n).Nonempty :=
  sorry

end ZMod

end
