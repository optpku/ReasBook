/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yankun Wang
-/

module

public import Mathlib.Data.Nat.Sqrt
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Tauto
public import Mathlib.Data.Int.ModEq

/-!
# The extended Euclidean table of `(1009, 469)` and its reconstruction row

For the input pair `(p, b) = (1009, 469)` the extended Euclidean algorithm produces the table with
remainders `r = 1009, 469, 71, 43, 28, 15, 13, 2, 1, 0` and coefficient columns
`s = 1, 0, 1, -6, 7, -13, 20, -33, 218, -469`,
`t = 0, 1, -2, 13, -15, 28, -43, 71, -469, 1009` at indices `0` through `9`. The table is
continued by zeros after the final zero remainder, which preserves the Bézout identity
`r i = 1009 · s i + 469 · t i` of every row.

With the threshold `r* = ⌊√1009⌋ + 1 = 32` the first remainder strictly below `r*` occurs at index
`4`, where `r 4 = 28` and `t 4 = -15`; these values satisfy `28 ^ 2 + 15 ^ 2 = 1009`. The
quotients of the table are `q = 2, 6, 1, 1, 1, 1, 6, 2` on rows `1` through `8` and are not stored
as columns.

This module also hosts the table carrier `EeaState` and the strict-crossing selection rule
`EeaState.crossingIndex` locally, because the corresponding source-facing owners live in the
chapter layer, which a shared owner must not import.
-/

public section

namespace Int

/-- An extended Euclidean table for the input pair `(n, b)` with `0 < b < n`: the source
hypotheses `0 < b` and `b < n`, the remainder column `r`, the coefficient columns `s` and `t`, and
the Bézout identity `r i = n * s i + b * t i` satisfied by every row. -/
structure EeaState (n b : ℕ) where
  /-- The hypothesis `0 < b` on the second input of the extended Euclidean algorithm. -/
  hb_pos : 0 < b
  /-- The hypothesis `b < n` on the inputs of the extended Euclidean algorithm. -/
  hb_lt : b < n
  /-- The remainder column `r i` of the table. -/
  r : ℕ → ℤ
  /-- The coefficient column `s i` of the table. -/
  s : ℕ → ℤ
  /-- The coefficient column `t i` of the table. -/
  t : ℕ → ℤ
  /-- The Bézout identity `r i = n * s i + b * t i` of every row. -/
  identity : ∀ i, r i = n * s i + b * t i

/-- The strict-crossing selection rule of the table `S` at the threshold `rStar`: `j` is the
*first* index whose remainder is strictly below the threshold, i.e. `S.r j < rStar` and every
index `m` with `S.r m < rStar` satisfies `j ≤ m`. -/
def EeaState.crossingIndex (S : EeaState n b) (rStar : ℤ) (j : ℕ) : Prop :=
  S.r j < rStar ∧ ∀ m, S.r m < rStar → j ≤ m

/-- Unfolding of `EeaState.crossingIndex`: `j` is a crossing index for `rStar` exactly when
`S.r j < rStar` and no smaller index crosses the threshold. -/
theorem EeaState.crossingIndex_iff (S : EeaState n b) (rStar : ℤ) (j : ℕ) :
    S.crossingIndex rStar j ↔ S.r j < rStar ∧ ∀ m, S.r m < rStar → j ≤ m :=
  Iff.rfl

/-- First clause of the crossing rule: at a crossing index the remainder `r j` is strictly below
the threshold `rStar`. -/
theorem EeaState.crossingIndex_threshold_lt (S : EeaState n b) {rStar : ℤ} {j : ℕ}
    (hj : S.crossingIndex rStar j) :
    S.r j < rStar :=
  sorry

/-- Second clause of the crossing rule: at a crossing index every index whose remainder is below
the threshold is at least `j`. -/
theorem EeaState.crossingIndex_minimal (S : EeaState n b) {rStar : ℤ} {j : ℕ}
    (hj : S.crossingIndex rStar j) :
    ∀ m, S.r m < rStar → j ≤ m :=
  sorry

/-- The extended Euclidean table of the input `(p, b) = (1009, 469)`: the remainder column
`r = 1009, 469, 71, 43, 28, 15, 13, 2, 1, 0` and the coefficient columns
`s = 1, 0, 1, -6, 7, -13, 20, -33, 218, -469`,
`t = 0, 1, -2, 13, -15, 28, -43, 71, -469, 1009` at indices `0` through `9`, continued by zeros,
which preserve the Bézout identity `r i = 1009 * s i + 469 * t i`. Only the `Prop`-valued Bézout
identity field is deferred; the columns are concrete data. -/
def reconstructionTable1009 : EeaState 1009 469 where
  hb_pos := by norm_num
  hb_lt := by norm_num
  r := fun i ↦
    if i = 0 then 1009
    else if i = 1 then 469
    else if i = 2 then 71
    else if i = 3 then 43
    else if i = 4 then 28
    else if i = 5 then 15
    else if i = 6 then 13
    else if i = 7 then 2
    else if i = 8 then 1
    else 0
  s := fun i ↦
    if i = 0 then 1
    else if i = 1 then 0
    else if i = 2 then 1
    else if i = 3 then -6
    else if i = 4 then 7
    else if i = 5 then -13
    else if i = 6 then 20
    else if i = 7 then -33
    else if i = 8 then 218
    else if i = 9 then -469
    else 0
  t := fun i ↦
    if i = 0 then 0
    else if i = 1 then 1
    else if i = 2 then -2
    else if i = 3 then 13
    else if i = 4 then -15
    else if i = 5 then 28
    else if i = 6 then -43
    else if i = 7 then 71
    else if i = 8 then -469
    else if i = 9 then 1009
    else 0
  identity := sorry

/-- The threshold `rStar = ⌊√1009⌋ + 1 = 32`, rendered with the integer square root `Nat.sqrt`. -/
theorem threshold1009 : Nat.sqrt 1009 + 1 = 32 :=
  sorry

/-- The row of index `4` of the table of `(1009, 469)` has `r 4 = 28`, `s 4 = 7` and `t 4 = -15`:
`(reconstructionTable1009.r 4, reconstructionTable1009.s 4, reconstructionTable1009.t 4) =
(28, 7, -15)`. -/
theorem eeaRow1009 :
    (reconstructionTable1009.r 4, reconstructionTable1009.s 4, reconstructionTable1009.t 4) =
      (28, 7, -15) :=
  sorry

/-- The Bézout identity of the table of `(1009, 469)` at index `4`:
`r 4 = 1009 * s 4 + 469 * t 4`, i.e. `28 = 1009 * 7 + 469 * (-15)`. -/
theorem eeaBezoutRow1009 :
    reconstructionTable1009.r 4 = 1009 * reconstructionTable1009.s 4 +
      469 * reconstructionTable1009.t 4 :=
  sorry

/-- The congruence `r ≡ b * t (mod p)` at index `4` of the table of `(1009, 469)`:
`28 ≡ 469 * (-15) [ZMOD 1009]`. -/
theorem eeaCongruence1009 :
    Int.ModEq 1009 (reconstructionTable1009.r 4) (469 * reconstructionTable1009.t 4) :=
  sorry

/-- At the threshold `rStar = (Nat.sqrt 1009 : ℤ) + 1` the first remainder of the table of
`(1009, 469)` that is strictly below `rStar` occurs at index `4`: the crossing index of the table is
`4`. By `threshold1009` this threshold is `32`, and `r 4 = 28`. -/
theorem crossingClause1009 :
    reconstructionTable1009.crossingIndex ((Nat.sqrt 1009 : ℤ) + 1) 4 :=
  sorry

/-- The reconstruction row of the table of `(1009, 469)` satisfies `r ^ 2 + t ^ 2 = p`, i.e.
`(reconstructionTable1009.r 4) ^ 2 + (reconstructionTable1009.t 4) ^ 2 = 1009`, which with
`r 4 = 28` and `t 4 = -15` reads `28 ^ 2 + 15 ^ 2 = 1009`. -/
theorem sumSquaresClause1009 :
    (reconstructionTable1009.r 4) ^ 2 + (reconstructionTable1009.t 4) ^ 2 = 1009 :=
  sorry

/-- The displayed numeric form of the reconstruction identity for `(1009, 469)`:
`28 ^ 2 + 15 ^ 2 = 1009`. -/
theorem sumSquaresClause1009_nat : 28 ^ 2 + 15 ^ 2 = 1009 :=
  sorry

end Int

end
