/-
Authors: Yankun Wang
-/

module

public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch6.Example_6_4_5

/-! # Exercise6.3.1 (textbook Exercise6.15): the four square cosets modulo35.
The old auxiliary display repeated two cosets. The four sets below are disjoint,
with representatives1,2,3,6, and their quotient table is the Klein-four table. -/

@[expose] public section

namespace ANT.Ch6

def unit35two : (ZMod 35)ˣ := ⟨2, 18, by decide, by decide⟩
def unit35three : (ZMod 35)ˣ := ⟨3, 12, by decide, by decide⟩
def unit35six : (ZMod 35)ˣ := ⟨6, 6, by decide, by decide⟩

def squareClass35Representatives : Fin 4 → ((ZMod 35)ˣ ⧸ (unitSquareHom 35).range)
  | 0 => 1
  | 1 => QuotientGroup.mk unit35two
  | 2 => QuotientGroup.mk unit35three
  | _ => QuotientGroup.mk unit35six

theorem square_cosets_thirtyfive (u : (ZMod 35)ˣ) :
    (QuotientGroup.mk u = squareClass35Representatives 0 ↔
      (u : ZMod 35) ∈ ({1, 4, 9, 11, 16, 29} : Set (ZMod 35))) ∧
    (QuotientGroup.mk u = squareClass35Representatives 1 ↔
      (u : ZMod 35) ∈ ({2, 8, 18, 22, 23, 32} : Set (ZMod 35))) ∧
    (QuotientGroup.mk u = squareClass35Representatives 2 ↔
      (u : ZMod 35) ∈ ({3, 12, 13, 17, 27, 33} : Set (ZMod 35))) ∧
    (QuotientGroup.mk u = squareClass35Representatives 3 ↔
      (u : ZMod 35) ∈ ({6, 19, 24, 26, 31, 34} : Set (ZMod 35))) := by sorry

theorem square_classes_thirtyfive_complete :
    Function.Bijective squareClass35Representatives ∧
      Nat.card ((ZMod 35)ˣ ⧸ (unitSquareHom 35).range) = 4 := by sorry

/-- The displayed order [1],[2],[3],[6] identifies multiplication with bitwise xor,
which specifies all sixteen entries, including symmetry and the identity row. -/
theorem square_classes_thirtyfive_table (i j : Fin 4) :
    squareClass35Representatives i * squareClass35Representatives j =
      squareClass35Representatives ⟨Nat.xor i.val j.val % 4, Nat.mod_lt _ (by decide)⟩ := by sorry

end ANT.Ch6

end
