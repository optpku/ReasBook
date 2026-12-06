/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yankun Wang
-/

module

public import Mathlib.Data.ZMod.Basic

/-!
# Square roots of `1` modulo `4`, `8` and `16`

The solutions of `x ^ 2 = 1` in `ZMod 4`, `ZMod 8` and `ZMod 16` are enumerated explicitly. These
rings are not domains, so the extra roots beyond `±1` must be listed rather than derived from
`sq_eq_one_iff`.
-/

public section

namespace ReasLib.NumberTheory.SquareRootsOneMod

/-- In `ZMod 4`, the elements satisfying `x ^ 2 = 1` are exactly `1` and `3`. -/
theorem sq_eq_one_mod_four (x : ZMod 4) :
    x ^ 2 = 1 ↔ x = 1 ∨ x = 3 :=
  sorry

/-- In `ZMod 8`, the elements satisfying `x ^ 2 = 1` are exactly `1`, `3`, `5` and `7`. -/
theorem sq_eq_one_mod_eight (x : ZMod 8) :
    x ^ 2 = 1 ↔ x = 1 ∨ x = 3 ∨ x = 5 ∨ x = 7 :=
  sorry

/-- In `ZMod 16`, the elements satisfying `x ^ 2 = 1` are exactly `1`, `7`, `9` and `15`. -/
theorem sq_eq_one_mod_sixteen (x : ZMod 16) :
    x ^ 2 = 1 ↔ x = 1 ∨ x = 7 ∨ x = 9 ∨ x = 15 :=
  sorry

end ReasLib.NumberTheory.SquareRootsOneMod
