/-
Authors: Yankun Wang
-/

module

public import Mathlib.Data.List.Range
public import Mathlib.Tactic.NormNum

/-!
# The table of `a * z mod 15` from Example 2.3.1

The concrete data of the source example (printed there as "Example 2.2"): the total function
`modFifteenTable a z = (a * z) % 15`, its displayed `6 × 15` restriction to rows `a = 1, …, 6` and
columns `z = 0, …, 14`, and the row-wise presentation of the displayed matrix. The congruence
consequences of the example belong to the source-facing target, not to this data module.
-/

public section

/-- Example 2.3.1 (1): the entry `a * z mod 15` of the table; the displayed table is the restriction
to rows `a = 1, …, 6` and columns `z = 0, …, 14`. -/
def modFifteenTable (a z : ℕ) : ℕ :=
  (a * z) % 15

/-- Example 2.3.1 (1): the table entry is the residue `(a * z) % 15` of the product `a * z`. -/
theorem modFifteenTable_apply (a z : ℕ) : modFifteenTable a z = (a * z) % 15 := sorry

/-- Example 2.3.1 (1): the table entry `(a*z) mod 15` lies in the residue range `0, …, 14`. -/
theorem modFifteenTable_lt (a z : ℕ) : modFifteenTable a z < 15 := sorry

/-- Example 2.3.1 (1): the whole displayed table, as a `6 × 15` matrix of the values `(a*z) mod 15`
for `a = 1, …, 6` and `z = 0, …, 14`. -/
def modFifteenEntries : List (List ℕ) :=
  [[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14],
   [0, 2, 4, 6, 8, 10, 12, 14, 1, 3, 5, 7, 9, 11, 13],
   [0, 3, 6, 9, 12, 0, 3, 6, 9, 12, 0, 3, 6, 9, 12],
   [0, 4, 8, 12, 1, 5, 9, 13, 2, 6, 10, 14, 3, 7, 11],
   [0, 5, 10, 0, 5, 10, 0, 5, 10, 0, 5, 10, 0, 5, 10],
   [0, 6, 12, 3, 9, 0, 6, 12, 3, 9, 0, 6, 12, 3, 9]]

/-- Example 2.3.1 (1): the displayed row of the table for the multiplier `a`, as a list over
`z = 0, …, 14`. -/
def modFifteenRow (a : ℕ) : List ℕ :=
  (List.range 15).map fun z ↦ modFifteenTable a z

/-- Example 2.3.1 (1): the displayed rows `1, …, 6` are exactly `a ↦ a * z mod 15` for
`z = 0, …, 14`. -/
theorem modFifteenEntries_eq_rows :
    modFifteenEntries = (List.range 6).map fun a ↦ modFifteenRow (a + 1) := sorry

/-- Example 2.3.1 (1): every row of the displayed table consists of residues modulo `15`. -/
theorem modFifteenEntries_rows_lt :
    ∀ r ∈ modFifteenEntries, ∀ v ∈ r, v < 15 := sorry

end
