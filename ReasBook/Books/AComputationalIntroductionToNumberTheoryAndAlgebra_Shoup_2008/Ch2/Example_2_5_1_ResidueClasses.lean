/-
Authors: Yankun Wang
-/

module

public import Mathlib.Data.ZMod.Basic
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.FinCases

/-!
# The residue classes of `Z_6` and their addition and multiplication tables

Example 2.5.1 of the source lists the six residue classes modulo `6` as explicit sets of integers,
`[0] = {…, -12, -6, 0, 6, 12, …}`, …, `[5] = {…, -7, -1, 5, 11, 17, …}`, writes down the
addition and multiplication tables of `Z_6`, and renames the same classes by the representatives
`-3, -2, -1, 0, 1, 2` of the interval `[-3, 3)`, pointing out that `[-3] = [3]`, `[-2] = [4]` and
`[-1] = [5]`.

Translation: the residue class `[a]` is `(a : ZMod 6)`; the six classes are enumerated by
`ZMod.sixResidues : Fin 6 → ZMod 6`, which lists `[0], …, [5]` in the order of the source's tables;
the tables are the functions `sixAddTable` and `sixMulTable` of the two indices, evaluated at
`0, …, 5` exactly as printed. The class `{…, -12, -6, 0, 6, 12, …}` of multiples of `6` is the
subgroup `6 • ℤ` of `ℤ`. The alternative representatives are the integer classes
`(-3 : ZMod 6), …, (2 : ZMod 6)`.
-/

public section

namespace ZMod

/-- The multiples of `6` in `ℤ`, the integer residue class written `[0] = {…, -12, -6, 0, 6, 12, …}`
in the source's listing. -/
def sixMultiples : AddSubgroup ℤ := AddSubgroup.zmultiples 6

/-- The source's residue classes modulo `6`, listed in the order of its tables: the `i`-th class is
`[i]`, i.e. the integer class `(i : ZMod 6)`. -/
@[expose] def sixResidues : Fin 6 → ZMod 6 := fun i ↦ (i.val : ZMod 6)

/-- The source's addition table of `Z_6`, printed with `[0]` as the topmost row: for table indices
`i, j` without wrap-around, the entry in row `[i]` and column `[j]` is the literal residue class of
`i + j`. -/
def sixAddEntry (i j : Fin 6) (h : i.val + j.val < 6) : ZMod 6 :=
  sixResidues ⟨i.val + j.val, h⟩

/-- The source's multiplication table of `Z_6`, printed with `[0]` as the topmost row: the entry in
row `[i]` and column `[j]` is the literal residue class of `i * j`. -/
def sixMulEntry (i j : Fin 6) : ZMod 6 :=
  sixResidues ⟨i.val * j.val % 6, Nat.mod_lt _ (Nat.succ_pos 5)⟩

/-- The source's addition table of `Z_6`: the entry in row `[i]` and column `[j]` is `[i] + [j]`. -/
def sixAddTable (i j : Fin 6) : ZMod 6 := (i.val : ZMod 6) + (j.val : ZMod 6)

/-- The source's multiplication table of `Z_6`: the entry in row `[i]` and column `[j]` is
`[i] * [j]`. -/
def sixMulTable (i j : Fin 6) : ZMod 6 := (i.val : ZMod 6) * (j.val : ZMod 6)

/-- The representatives `-3, -2, -1, 0, 1, 2` of the source's alternative naming interval
`[-3, 3)`, listed in the order in which the source renames the classes `[0], …, [5]`. -/
@[expose] def negativeRepresentatives : Fin 6 → ℤ :=
  fun i ↦ (i.val : ℤ) - 3

/-- The `i`-th alternative representative is `i - 3`, i.e. the list `-3, -2, -1, 0, 1, 2`. -/
theorem negativeRepresentatives_apply (i : Fin 6) : negativeRepresentatives i = (i.val : ℤ) - 3 :=
  sorry

/-- The alternative representatives `-3, -2, -1, 0, 1, 2` name the same classes as `3, 4, 5, 0, 1, 2`;
forming residues, the interval `[-3, 3)` and the interval `[0, 6)` give the same six classes. -/
theorem negativeRepresentatives_modEq (i : Fin 6) :
    negativeRepresentatives i ≡ (i.val : ℤ) + 3 [ZMOD 6] := by
  fin_cases i <;> decide

/-- The source's residue class `[a]` modulo `6`, as an explicit set of integers
`{…, a - 6, a, a + 6, …}`. -/
def residueClass (a : ℤ) : Set ℤ := {z : ℤ | (z : ZMod 6) = (a : ZMod 6)}

/-- The source's first class `[0] = {…, -12, -6, 0, 6, 12, …}`. -/
def residueClassZero : Set ℤ := residueClass 0

/-- The source's class `[1] = {…, -11, -5, 1, 7, 13, …}`. -/
def residueClassOne : Set ℤ := residueClass 1

/-- The source's class `[2] = {…, -10, -4, 2, 8, 14, …}`. -/
def residueClassTwo : Set ℤ := residueClass 2

/-- The source's class `[3] = {…, -9, -3, 3, 9, 15, …}`. -/
def residueClassThree : Set ℤ := residueClass 3

/-- The source's class `[4] = {…, -8, -2, 4, 10, 16, …}`. -/
def residueClassFour : Set ℤ := residueClass 4

/-- The source's class `[5] = {…, -7, -1, 5, 11, 17, …}`. -/
def residueClassFive : Set ℤ := residueClass 5

/-- The displayed class `[a]` is the set of integers congruent to `a` modulo `6`, i.e. the
arithmetic progression `{…, a - 6, a, a + 6, …}`. -/
theorem mem_residueClass_iff (a z : ℤ) : z ∈ residueClass a ↔ z ≡ a [ZMOD 6] :=
  sorry

/-- The displayed class `[a]` consists exactly of the integers `z` with `z - a` a multiple of `6`. -/
theorem mem_residueClass_iff_dvd (a z : ℤ) : z ∈ residueClass a ↔ (6 : ℤ) ∣ z - a :=
  sorry

/-- The source's six displayed classes `[0], …, [5]` cover every integer. -/
theorem iUnion_residueClass_eq_univ :
    (⋃ i : Fin 6, residueClass (i.val : ℤ)) = (Set.univ : Set ℤ) :=
  sorry

/-- The literal addition-table entries agree with the table `sixAddTable`. -/
theorem sixAddEntry_eq_add (i j : Fin 6) (h : i.val + j.val < 6) :
    sixAddEntry i j h = sixAddTable i j :=
  sorry

/-- The literal multiplication-table entries agree with the table `sixMulTable`. -/
theorem sixMulEntry_eq_mul (i j : Fin 6) : sixMulEntry i j = sixMulTable i j :=
  sorry

/-- The addition-table entry in row `[i]` and column `[j]` is `[i] + [j]`. -/
theorem sixAddTable_apply (i j : Fin 6) :
    sixAddTable i j = (i.val : ZMod 6) + (j.val : ZMod 6) :=
  sorry

/-- The multiplication-table entry in row `[i]` and column `[j]` is `[i] * [j]`. -/
theorem sixMulTable_apply (i j : Fin 6) :
    sixMulTable i j = (i.val : ZMod 6) * (j.val : ZMod 6) :=
  sorry

/-- The addition table is the residue of the sum: `[i] + [j] = [i + j]` in the table. -/
theorem sixAddTable_eq_cast_add (i j : Fin 6) :
    sixAddTable i j = ((i.val + j.val : ℕ) : ZMod 6) :=
  sorry

/-- The multiplication table is the residue of the product: `[i] * [j] = [i * j]` in the table. -/
theorem sixMulTable_eq_cast_mul (i j : Fin 6) :
    sixMulTable i j = ((i.val * j.val : ℕ) : ZMod 6) :=
  sorry

/-- The source's `[-3] = [3]`: `-3` and `3` name the same residue class modulo `6`. -/
theorem negThree_rep : (-3 : ZMod 6) = (3 : ZMod 6) :=
  sorry

/-- The source's `[-2] = [4]`: `-2` and `4` name the same residue class modulo `6`. -/
theorem negTwo_rep : (-2 : ZMod 6) = (4 : ZMod 6) :=
  sorry

/-- The source's `[-1] = [5]`: `-1` and `5` name the same residue class modulo `6`. -/
theorem negOne_rep : (-1 : ZMod 6) = (5 : ZMod 6) :=
  sorry

/-- The source's `[-3] = [3]` read on the displayed integer classes: the class of `-3` is the
class of `3`. -/
theorem residueClass_negThree : residueClass (-3) = residueClass 3 :=
  sorry

/-- The source's `[-2] = [4]` read on the displayed integer classes: the class of `-2` is the
class of `4`. -/
theorem residueClass_negTwo : residueClass (-2) = residueClass 4 :=
  sorry

/-- The source's `[-1] = [5]` read on the displayed integer classes: the class of `-1` is the
class of `5`. -/
theorem residueClass_negOne : residueClass (-1) = residueClass 5 :=
  sorry

/-- The source's table entry `[2] + [3] = [5]`. -/
theorem sixAddTable_2_3 : sixAddTable 2 3 = (5 : ZMod 6) :=
  sorry

/-- The source's table entry `[5] + [4] = [3]`, the wrap-around row of the addition table. -/
theorem sixAddTable_5_4 : sixAddTable 5 4 = (3 : ZMod 6) :=
  sorry

/-- The source's table entry `[2] * [3] = [0]`. -/
theorem sixMulTable_2_3 : sixMulTable 2 3 = (0 : ZMod 6) :=
  sorry

/-- The source's table entry `[5] * [5] = [1]`. -/
theorem sixMulTable_5_5 : sixMulTable 5 5 = (1 : ZMod 6) :=
  sorry

/-- The source's table entry `[4] * [4] = [4]`. -/
theorem sixMulTable_4_4 : sixMulTable 4 4 = (4 : ZMod 6) :=
  sorry

/-- The source's table entry `[3] + [5] = [2]`. -/
theorem sixAddTable_3_5 : sixAddTable 3 5 = (2 : ZMod 6) :=
  sorry

/-- The source lists six residue classes modulo `6`, one for each residue: `[0], …, [5]` are
pairwise distinct. -/
theorem sixResidues_injective : Function.Injective sixResidues :=
  sorry

/-- The six listed classes `[0], …, [5]` exhaust `Z_6`. -/
theorem sixResidues_surjective : Function.Surjective sixResidues :=
  sorry

/-- The listed classes `[0], …, [5]` are exactly the residue classes modulo `6`. -/
theorem range_sixResidues : Set.range sixResidues = (Set.univ : Set (ZMod 6)) :=
  sorry

/-- The `i`-th listed class is `[i]`, i.e. the integer class `(i : ZMod 6)`. -/
theorem sixResidues_apply (i : Fin 6) : sixResidues i = (i.val : ZMod 6) :=
  sorry

/-- The source's multiples of `6` form the residue class `[0] = {…, -12, -6, 0, 6, 12, …}`. -/
theorem mem_sixMultiples_iff (a : ℤ) : a ∈ sixMultiples ↔ (6 : ℤ) ∣ a :=
  sorry

/-- The multiples of `6` are precisely the displayed class `[0]`. -/
theorem sixMultiples_coe_eq_residueClassZero : (sixMultiples : Set ℤ) = residueClassZero :=
  sorry

end ZMod

-- The source's six residue classes are pairwise distinct and exhaust `Z_6`; the tables are
-- evaluated at the printed entries, and the alternative representatives are the same classes.
#check @ZMod.sixResidues
#check @ZMod.sixMultiples
#check @ZMod.negThree_rep
#check @ZMod.negTwo_rep
#check @ZMod.negOne_rep
