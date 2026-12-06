/-
Authors: Yankun Wang
-/

module

public import Mathlib.Data.ZMod.Basic
public import Mathlib.Data.ZMod.Units
public import Mathlib.Data.Fin.VecNotation
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch6.Exercise_6_1_1_Latin

/-!
# Exercise 6.1: operation tables of finite abelian groups

Shoup, Exercise 6.1: a finite abelian group is completely specified by its operation table.
Part (a) asks for the operation tables of `Z_5`, `Z_5^*` and `Z_3 × Z_4^*`; part (b) shows that the
operation table of every finite abelian group is a Latin square, i.e. each element appears exactly
once in each row and column; part (c) asks to complete a partially printed table with four
elements.

Parts (a) are recorded as the concrete table functions `addTable5`, `unitTable5` and `prodTable`;
part (b) is the labeled theorem `exercise_6_1_1`. The table printed in part (c) is truncated in the
source (only the rows `a`, `b`, `c` and their first entries are visible), so no entries are invented
for it here.
-/

public section

universe u

namespace Ch6

/-- Part (a): the addition table of `Z_5`, as a function on pairs of elements of `ZMod 5`. -/
def addTable5 : ZMod 5 × ZMod 5 → ZMod 5 :=
  fun p ↦ p.1 + p.2

/-- The entry of the addition table of `Z_5` at `(x, y)` is the sum `x + y`. -/
theorem addTable5_apply (x y : ZMod 5) : addTable5 (x, y) = x + y :=
  sorry

/-- Part (a): the operation table of `Z_5^* = (ZMod 5)ˣ`, the multiplicative group of units. -/
def unitTable5 : (ZMod 5)ˣ × (ZMod 5)ˣ → (ZMod 5)ˣ :=
  fun p ↦ p.1 * p.2

/-- The entry of the operation table of `Z_5^*` indexed by `(x, y)` is the product `x * y`. -/
theorem unitTable5_apply (x y : (ZMod 5)ˣ) : unitTable5 (x, y) = x * y :=
  sorry

/-- Part (a): the addition table of `Z_3 × Z_4^*`, where `Z_4^* = (ZMod 4)ˣ` is applied
componentwise. -/
def prodTable : (ZMod 3 × (ZMod 4)ˣ) × (ZMod 3 × (ZMod 4)ˣ) → ZMod 3 × (ZMod 4)ˣ :=
  fun p ↦ (p.1.1 + p.2.1, p.1.2 * p.2.2)

/-- The entry of the operation table of `Z_3 × Z_4^*` at `(x, y)` is the sum `x.1 + y.1` in the
first coordinate and the product `x.2 * y.2` of units in the second coordinate. -/
theorem prodTable_apply (x y : ZMod 3 × (ZMod 4)ˣ) :
    prodTable (x, y) = (x.1 + y.1, x.2 * y.2) :=
  sorry

/-- Exercise 6.1.1 (b): the group operation table of every finite abelian group is a Latin square;
that is, each element of the group appears exactly once in each row and column. -/
theorem exercise_6_1_1 (G : Type u) [AddCommGroup G] [Fintype G] [DecidableEq G]
    (a b c : G) :
    (∑ x : G, if a + x = c then 1 else 0) = 1 ∧
      (∑ x : G, if x + b = c then 1 else 0) = 1 :=
  sorry

end Ch6

@[expose] public section
namespace Ch6
/-- Rows and columns are in the order 0,1,2,3,4. -/
theorem displayed_add_table_five :
    ([0,1,2,3,4] : List (ZMod 5)).map
      (fun x ↦ ([0,1,2,3,4] : List (ZMod 5)).map (fun y ↦ (addTable5 (x,y)).val)) =
      [[0,1,2,3,4], [1,2,3,4,0], [2,3,4,0,1], [3,4,0,1,2], [4,0,1,2,3]] := by sorry

noncomputable def fiveUnits : List (ZMod 5)ˣ :=
  [ZMod.unitOfCoprime 1 (by decide), ZMod.unitOfCoprime 2 (by decide),
    ZMod.unitOfCoprime 3 (by decide), ZMod.unitOfCoprime 4 (by decide)]

/-- Rows and columns are the residue classes 1,2,3,4. -/
theorem displayed_unit_table_five :
    fiveUnits.map (fun x ↦ fiveUnits.map (fun y ↦ ((unitTable5 (x,y) : (ZMod 5)ˣ) : ZMod 5).val)) =
      [[1,2,3,4], [2,4,1,3], [3,1,4,2], [4,3,2,1]] := by sorry

noncomputable def threeByFourElements : List (ZMod 3 × (ZMod 4)ˣ) :=
  ([0,1,2] : List (ZMod 3)).flatMap fun a ↦
    [((1 : (ZMod 4)ˣ)), ZMod.unitOfCoprime 3 (by decide)].map fun u ↦ (a,u)

def threeByFourCell (v : ZMod 3 × (ZMod 4)ˣ) : ℕ :=
  2 * v.1.val + if (v.2 : ZMod 4).val = 1 then 0 else 1

/-- Entry numbers follow the row order (0,1),(0,3),(1,1),(1,3),(2,1),(2,3). -/
theorem displayed_three_by_four_table :
    threeByFourElements.map (fun x ↦ threeByFourElements.map
      (fun y ↦ threeByFourCell (prodTable (x,y)))) =
      [[0,1,2,3,4,5], [1,0,3,2,5,4], [2,3,4,5,0,1], [3,2,5,4,1,0],
        [4,5,0,1,2,3], [5,4,1,0,3,2]] := by sorry

/-- Exercise 6.1(c), physical PDF p. 149. The indices 0,1,2,3 mean a,b,c,d. -/
def completedFourElementTable : Fin 4 → Fin 4 → Fin 4 :=
  ![![0,1,2,3], ![1,0,3,2], ![2,3,0,1], ![3,2,1,0]]

def ExtendsPrintedGroupTable (op : Fin 4 → Fin 4 → Fin 4) : Prop :=
  (∃ G : AddCommGroup (Fin 4), op = @Add.add (Fin 4) G.toAdd) ∧
    op 0 0 = 0 ∧ op 1 0 = 1 ∧ op 1 1 = 0 ∧ op 2 2 = 0

theorem completed_four_element_table_unique :
    ExtendsPrintedGroupTable completedFourElementTable ∧
      ∀ op, ExtendsPrintedGroupTable op → op = completedFourElementTable := by sorry

end Ch6
