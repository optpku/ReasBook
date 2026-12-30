/-
Authors: Ziyu Wang, Zaiwen Wen
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: TropicalFatFish/ReasBook-integer-programming@d380aaa277a7a97379616d8bd2809e751c1052f4:ReasBook/Books/IntegerProgramming_Conforti_2014/README.md (Confirmed formalization attribution).
Attribution scope: project formalization contributors, confirmed by the submitter on 2026-11-04.
-/

import IntegerProgramming_Conforti_2014.Integer.Chapters.Chap07.section_7_5.ch7_sec7_5_theorem_7_26.UniformCost
import IntegerProgramming_Conforti_2014.Integer.Chapters.Chap07.section_7_5.ch7_sec7_5_theorem_7_22.Exact.Initialization

/-! The bounded feasibility call already pays for the coordinates it returns.
This argument uses the zero-objective loop, including every early exit. -/
namespace Explicit722
open EncodingSize EllipsoidCut EllipsoidCut.Grid
variable {n m : ℕ}

def payload : Option (Vec n) → ℕ
  | none => 0
  | some x => rationalVector x

lemma loop_output (p : SeparationCode n) (T k t : ℕ) (E : State n) :
    payload (Grid.loop p 0 T k t E).1 ≤ (Grid.loop p 0 T k t E).2 := by
  induction k generalizing t E with
  | zero => simp [Grid.loop,payload]
  | succ k ih =>
    rw [Grid.loop]
    cases h : (p.run E.c).1 with
    | inside => simp [payload]
    | cut a b =>
      dsimp only
      split
      · simp [payload]
      · exact (ih _ _).trans (Nat.le_add_left _ _)
    | _ => simp [payload]

lemma endpoints_output (A : Matrix (Fin m) (Fin n) ℚ) (b : Fin m → ℚ)
    (l : List (Option (Fin m))) :
    payload (endpoints A b l).1 ≤ (endpoints A b l).2 := by
  induction l with
  | nil => simp [endpoints,payload]
  | cons i l ih =>
    rw [endpoints]
    dsimp only
    split
    · dsimp only [payload,rationalVector]
      exact le_trans (Finset.sum_le_sum fun j _ => Nat.le_add_left _ _)
        ((Nat.le_add_right _ _).trans (Nat.le_add_right _ _))
    · exact ih.trans (Nat.le_add_left _ _)

theorem returned_bits (K d : ℕ) (A : Matrix (Fin m) (Fin n) ℚ) (b : Fin m → ℚ) :
    payload (decideSystem K d A b).1 ≤ (decideSystem K d A b).2 := by
  unfold decideSystem
  dsimp only
  split
  · exact ((loop_output _ _ _ _ _).trans (Nat.le_add_left _ _)).trans (Nat.le_add_left _ _)
  · exact (endpoints_output A b _).trans (Nat.le_add_left _ _)

/-- Freeze the output exactly once before serialization. -/
def freeze (v : Option (Vec n)) := v.map fun x => Vector.ofFn x

def view (v : Option (Vector ℚ n)) : Option (Vec n) := v.map fun x => x.get

lemma view_freeze (v : Option (Vec n)) : view (freeze v) = v := by
  cases v <;> simp [view,freeze,funext_iff]

end Explicit722
