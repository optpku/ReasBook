/-
Authors: Ziyu Wang, Zaiwen Wen
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: TropicalFatFish/ReasBook-integer-programming@d380aaa277a7a97379616d8bd2809e751c1052f4:ReasBook/Books/IntegerProgramming_Conforti_2014/README.md (Confirmed formalization attribution).
Attribution scope: project formalization contributors, confirmed by the submitter on 2026-11-04.
-/

/- Released under Apache 2.0 license as described in the file LICENSE. -/
import IntegerProgramming_Conforti_2014.Integer.Chapters.Chap09.section_9_1.ch9_sec9_1_2_PrintedRoundCosts
import IntegerProgramming_Conforti_2014.Integer.Chapters.Chap09.section_9_1.ch9_sec9_1_2_QueueCount
import IntegerProgramming_Conforti_2014.Integer.Chapters.Chap09.section_9_1.ch9_sec9_1_2_DirectRow

/-! Read one rational after two unary offsets. The middle counter retained
by QueueCount.product is consumed, without adding it to the offset. -/
namespace FlatnessBits.FlatLookup
open ProgramChain QueueCount Polynomial
open SeekRow (addr)

def header : Program :=
  [.pop false 0 2 1, .push true true 0, .pop false 0 3 2,
   .pop false 0 (5 + addr 1) 4, .push true true 3]

def program := header ++ (SeekRow.code 1).map (shift header.length)
def input (j i r : ℕ) (xs : Bits) := marks j ++ false :: tape i r xs

theorem push (k : ℕ) (xs ys : Bits) {pc next : ℕ}
    (hp : program[pc]? = some (.pop false 0 next (pc + 1)))
    (hq : program[pc + 1]? = some (.push true true pc)) :
    Steps program ⟨pc,marks k ++ false :: xs,ys,[]⟩
      ⟨next,xs,marks k ++ ys,[]⟩ (2*k+1) := by
  induction k generalizing ys with
  | zero => exact step hp rfl stop
  | succ k ih =>
    rw [show 2*(k+1)+1 = 2*k+1+2 by omega,
      show marks (k+1) ++ ys = marks k ++ true :: ys by
        rw [plus,List.append_assoc]; rfl,QueueCount.succ]
    exact step hp rfl (step hq rfl (ih _))

theorem discard (i : ℕ) (xs ys : Bits) :
    Steps program ⟨2,marks i ++ false :: xs,ys,[]⟩ ⟨3,xs,ys,[]⟩ (i+1) := by
  induction i with
  | zero => exact step rfl rfl stop
  | succ i ih =>
    rw [QueueCount.succ]
    exact step rfl rfl ih

theorem counters (j i r : ℕ) (xs : Bits) :
    Steps program ⟨0,input j i r xs,[],[]⟩
      ⟨5 + addr 1,xs,marks (r + j),[]⟩ (2*j+1+(i+1)+(2*r+1)) := by
  have h := push j (tape i r xs) [] (pc:=0) (next:=2) rfl rfl
  rw [List.append_nil] at h
  rw [plus]
  exact join (join h (discard i (marks r ++ false :: xs) (marks j)))
    (push r xs (marks j) (pc:=3) (next:=5+addr 1) rfl rfl)

def unitRow (q : ℚ) : Fin 1 → ℚ := fun _ => q

theorem one (q : ℚ) : rationals (unitRow q) = rational q := by
  simp [rationals,List.ofFn_succ,unitRow]

theorem payload (qs : List ℚ) (q : ℚ) (tail : Bits) :
    let u := 1 + (rational q).length + (rational q).length +
      (qs.length + (qs.flatMap rational).length + 1)
    execute program u ⟨5 + addr 1,qs.flatMap rational ++ (rational q ++ tail),marks qs.length,[]⟩ =
      some (rational q,u) := by
  have h := DirectRow.before (qs.map unitRow) _ (DirectRow.finish (unitRow q) tail)
  simp only [List.length_map,List.flatMap_map,one] at h
  exact (relocated header (SeekRow.code 1) ⟨addr 1,_,_,[]⟩ _).trans h

def ticks (j i r : ℕ) (qs : List ℚ) (q : ℚ) :=
  1 + (rational q).length + (rational q).length +
    (qs.length + (qs.flatMap rational).length + 1) + (2*j+1+(i+1)+(2*r+1))

theorem execution (j i r : ℕ) (qs : List ℚ) (q : ℚ) (tail : Bits) (h : qs.length = r + j) :
    run program (input j i r (qs.flatMap rational ++ (rational q ++ tail))) (ticks j i r qs q) =
      some (rational q,ticks j i r qs q) := by
  have g := counters j i r (qs.flatMap rational ++ (rational q ++ tail))
  rw [← h] at g
  exact g (payload qs q tail)

def routine : BitRoutine :=
  ⟨program, fun l => 3*l+2, ⟨3*X+2, fun _ => by simp⟩⟩

theorem emits (j i r : ℕ) (qs : List ℚ) (q : ℚ) (tail : Bits) (h : qs.length = r + j) :
    routine.Emits (input j i r (qs.flatMap rational ++ (rational q ++ tail))) (rational q) := by
  refine ⟨_,run_mono (execution j i r qs q tail h) ?_⟩
  simp only [routine,ticks,input,tape,marks,List.length_append,List.length_replicate,List.length_cons]
  omega

end FlatnessBits.FlatLookup
