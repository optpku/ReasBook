/-
Authors: Ziyu Wang, Zaiwen Wen
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: TropicalFatFish/ReasBook-integer-programming@d380aaa277a7a97379616d8bd2809e751c1052f4:ReasBook/Books/IntegerProgramming_Conforti_2014/README.md (Confirmed formalization attribution).
Attribution scope: project formalization contributors, confirmed by the submitter on 2026-11-04.
-/

/- Released under Apache 2.0 license as described in the file LICENSE. -/
import IntegerProgramming_Conforti_2014.Integer.Chapters.Chap09.section_9_1.ch9_sec9_1_2_TableSigns

/-! Select one bit from each three-bit sign record. The position is
fixed when constructing the program. Each record costs three pops and
one emission. The empty pop and halt cost two further instructions. -/
namespace FlatnessBits.MaskBit
open Polynomial

def get (j : Fin 3) (q : ℚ) : Bool :=
  ![decide (0 < q), decide (q < 0), decide (q = 0)] j

def code (j : Fin 3) : Program :=
  [.pop false 9 (if j = 0 then 3 else 1) (if j = 0 then 4 else 1),
   .pop false 9 (if j = 1 then 5 else 2) (if j = 1 then 6 else 2),
   .pop false 9 (if j = 2 then 7 else 0) (if j = 2 then 8 else 0),
   .emit false 1, .emit true 1, .emit false 2, .emit true 2,
   .emit false 0, .emit true 0, .halt]

private def tick (r : Option (Bits × ℕ)) : Option (Bits × ℕ) := do
  let x ← r
  return (x.1, x.2 + 1)

private theorem step (j : Fin 3) (a b c : Bool) (xs acc : Bits) (f : ℕ) :
    execute (code j) (f + 4) ⟨0, a :: b :: c :: xs, [], acc⟩ =
      tick (tick (tick (tick (execute (code j) f ⟨0, xs, [], ![a, b, c] j :: acc⟩)))) := by
  fin_cases j <;> cases a <;> cases b <;> cases c <;> rfl

private theorem loop (j : Fin 3) (xs : List ℚ) (acc : Bits) :
    execute (code j) (4 * xs.length + 2) ⟨0, xs.flatMap RecordSign.result, [], acc⟩ =
      some (acc.reverse ++ xs.map (get j), 4 * xs.length + 2) := by
  induction xs generalizing acc with
  | nil => rw [List.map_nil, List.append_nil]; rfl
  | cons q xs ih =>
    rw [List.length_cons, show 4 * (xs.length + 1) + 2 = 4 * xs.length + 2 + 4 by omega,
      List.flatMap_cons, RecordSign.result]
    simp only [List.cons_append, List.nil_append]
    rw [step, ih, List.reverse_cons, List.append_assoc, List.singleton_append]
    rfl

theorem execution (j : Fin 3) (xs : List ℚ) :
    run (code j) (xs.flatMap RecordSign.result) (4 * xs.length + 2) =
      some (xs.map (get j), 4 * xs.length + 2) := loop j xs []

def fuel (n : ℕ) := 2 * n + 2
noncomputable def solver (j : Fin 3) : Solver := ⟨code j, 2 * X + 2⟩

theorem fuel_eq (j : Fin 3) (n : ℕ) : (solver j).bound.eval n = fuel n := by
  simp [solver, fuel]

theorem produces (j : Fin 3) (xs : List ℚ) :
    (solver j).Produces (xs.flatMap RecordSign.result) (xs.map (get j)) := by
  have hl : (xs.flatMap RecordSign.result).length = 3 * xs.length := by
    induction xs with
    | nil => rfl
    | cons q xs ih =>
      rw [List.flatMap_cons, List.length_append, ih, List.length_cons,
        show (RecordSign.result q).length = 3 by rfl]
      omega
  refine ⟨4 * xs.length + 2, ?_⟩
  rw [fuel_eq, hl, fuel, show 2 * (3 * xs.length) + 2 = 4 * xs.length + 2 + 2 * xs.length by omega]
  exact stable (execution j xs) _

end FlatnessBits.MaskBit
