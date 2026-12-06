/-
Authors: Yankun Wang
-/

module

public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch2.Definition_2_7_2
public import Mathlib.Data.ZMod.Basic

/-!
# Example 2.7.1: multiplicative orders modulo 7

Source (Shoup, §2.7, displayed in the source as Example 2.9). For `n = 7`, successive powers of
each `a = 1, …, 6` modulo `7` are tabulated:

```
a = 1 :  1 1 1 1 1 1
a = 2 :  2 4 1 2 4 1
a = 3 :  3 2 6 4 5 1
a = 4 :  4 2 1 4 2 1
a = 5 :  5 4 6 2 3 1
a = 6 :  6 1 6 1 6 1
```

and the multiplicative orders modulo `7` are read off: `1` has order `1`; `6` has order `2`;
`2` and `4` have order `3`; and `3` and `5` have order `6`.

The data owner is the `ZMod 7`-valued grid `ZMod.sevenPowerTable`, whose `(k, i)` entry is
`a ^ i` for the base `a = k.succ` and the exponent `i = i.succ`; each of the six displayed rows is
recorded atomically in `sevenPowerTable_row1`, …, `sevenPowerTable_row6`. The order conclusions
are stated atomically through `residueOrder 7` on the literal residues `a = 1, 2, 3, 4, 5, 6` of
`ZMod 7`, i.e. `orderOf` of the corresponding unit, as in Definition 2.7.2.
-/

public section

namespace ZMod

/-- Example 2.7.1: the six-by-six power table `a ^ i` in `ZMod 7`, read through the one-based
indexing `a = k.succ` and `i = i.succ`. The row for a base `a` is, at `a = 1, 2, · · · , 6`,
respectively `1 1 1 1 1 1`, `2 4 1 2 4 1`, `3 2 6 4 5 1`, `4 2 1 4 2 1`, `5 4 6 2 3 1`,
`6 1 6 1 6 1`. -/
def sevenPowerTable (k i : Fin 6) : ZMod 7 :=
  ((k.succ : ℕ) : ZMod 7) ^ (i.succ : ℕ)

/-- Defining formula of `sevenPowerTable`. -/
theorem sevenPowerTable_apply (k i : Fin 6) :
    sevenPowerTable k i = ((k.succ : ℕ) : ZMod 7) ^ (i.succ : ℕ) :=
  sorry

/-- Row at `a = 1`: `1 1 1 1 1 1`. -/
theorem sevenPowerTable_row1 :
    sevenPowerTable 0 = Fin.cases 1 (Fin.cases 1 (Fin.cases 1 (Fin.cases 1 (Fin.cases 1 1)))) :=
  sorry

/-- Row at `a = 2`: `2 4 1 2 4 1`. -/
theorem sevenPowerTable_row2 :
    sevenPowerTable 1 = Fin.cases 2 (Fin.cases 4 (Fin.cases 1 (Fin.cases 2 (Fin.cases 4 1)))) :=
  sorry

/-- Row at `a = 3`: `3 2 6 4 5 1`. -/
theorem sevenPowerTable_row3 :
    sevenPowerTable 2 = Fin.cases 3 (Fin.cases 2 (Fin.cases 6 (Fin.cases 4 (Fin.cases 5 1)))) :=
  sorry

/-- Row at `a = 4`: `4 2 1 4 2 1`. -/
theorem sevenPowerTable_row4 :
    sevenPowerTable 3 = Fin.cases 4 (Fin.cases 2 (Fin.cases 1 (Fin.cases 4 (Fin.cases 2 1)))) :=
  sorry

/-- Row at `a = 5`: `5 4 6 2 3 1`. -/
theorem sevenPowerTable_row5 :
    sevenPowerTable 4 = Fin.cases 5 (Fin.cases 4 (Fin.cases 6 (Fin.cases 2 (Fin.cases 3 1)))) :=
  sorry

/-- Row at `a = 6`: `6 1 6 1 6 1`. -/
theorem sevenPowerTable_row6 :
    sevenPowerTable 5 = Fin.cases 6 (Fin.cases 1 (Fin.cases 6 (Fin.cases 1 (Fin.cases 6 1)))) :=
  sorry

/-- Multiplicative order of the residue `1` modulo `7`. -/
theorem order_one : residueOrder 7 1 (by decide) = 1 :=
  sorry

/-- Multiplicative order of the residue `2` modulo `7`. -/
theorem order_two : residueOrder 7 2 (by decide) = 3 :=
  sorry

/-- Multiplicative order of the residue `3` modulo `7`. -/
theorem order_three : residueOrder 7 3 (by decide) = 6 :=
  sorry

/-- Multiplicative order of the residue `4` modulo `7`. -/
theorem order_four : residueOrder 7 4 (by decide) = 3 :=
  sorry

/-- Multiplicative order of the residue `5` modulo `7`. -/
theorem order_five :
    residueOrder 7 ((5 : ℕ) : ZMod 7) (by decide) = 6 :=
  sorry

/-- Multiplicative order of the residue `6` modulo `7`. -/
theorem order_six :
    residueOrder 7 ((6 : ℕ) : ZMod 7) (by decide) = 2 :=
  sorry

end ZMod
