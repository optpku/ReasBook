/-
Authors: Ziyu Wang, Zaiwen Wen
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: TropicalFatFish/ReasBook-integer-programming@d380aaa277a7a97379616d8bd2809e751c1052f4:ReasBook/Books/IntegerProgramming_Conforti_2014/README.md (Confirmed formalization attribution).
Attribution scope: project formalization contributors, confirmed by the submitter on 2026-11-04.
-/

/- Released under Apache 2.0 license as described in the file LICENSE. -/
import IntegerProgramming_Conforti_2014.Integer.Chapters.Chap09.section_9_1.ch9_sec9_1_2_ColumnField

/-! Repeat the column program once per counter token. Consume exactly
the matrix, with an option to copy the remaining right-hand side. -/
namespace FlatnessBits.ColumnMachine
open Binary Polynomial
open ProgramChain (Steps step stop join)

variable {d : ℕ} {α : Type} (f : ℕ → Bool) (rhs : Bool) (get : α → Bits)

def matrix (xs : List (Fin d → α)) := xs.flatMap (fun v ↦ pack get (List.ofFn v))
def chosen (xs : List (Fin d → α)) := xs.flatMap (fun v ↦ pack get (select f 0 (List.ofFn v)))

theorem chosen_le (xs : List (Fin d → α)) :
    (chosen f get xs).length ≤ (matrix get xs).length := by
  induction xs with
  | nil => exact le_rfl
  | cons v xs ih =>
    simp only [chosen,matrix,List.flatMap_cons,List.length_append]
    exact Nat.add_le_add (shorter f get _ _) ih

theorem rows (xs : List (Fin d → α)) (tail acc : Bits) :
    Steps (code d f rhs)
      ⟨addr d,matrix get xs ++ tail,List.replicate xs.length true,acc⟩
      ⟨addr d,tail,[],(chosen f get xs).reverse ++ acc⟩
      (xs.length + (matrix get xs).length + (chosen f get xs).length) := by
  induction xs generalizing acc with
  | nil => exact stop
  | cons v xs ih =>
    let u := pack get (List.ofFn v)
    let w := pack get (select f 0 (List.ofFn v))
    have h : Steps (code d f rhs)
        ⟨addr d,u ++ (matrix get xs ++ tail),true::List.replicate xs.length true,acc⟩
        ⟨addr 0,u ++ (matrix get xs ++ tail),List.replicate xs.length true,acc⟩ 1 :=
      step (loop_fetch d f rhs) rfl stop
    have hr := row (d := d) f rhs get (List.ofFn v) 0 (by simp)
      (matrix get xs ++ tail) (List.replicate xs.length true) acc
    have he := join (join h hr) (ih (w.reverse ++ acc))
    rw [show matrix get (v::xs) = u ++ matrix get xs from rfl,
      show chosen f get (v::xs) = w ++ chosen f get xs from rfl,
      List.reverse_append,List.append_assoc,List.append_assoc,List.length_cons,
      List.length_append,List.length_append,List.replicate_succ]
    rw [show xs.length+1+(u.length+(matrix get xs).length)+
        (w.length+(chosen f get xs).length) = 1+(u.length+w.length)+
        (xs.length+(matrix get xs).length+(chosen f get xs).length) by omega]
    exact he

def tailCost (tail : Bits) := if rhs then 2*tail.length+3 else 2

theorem finish (d : ℕ) (tail acc : Bits) :
    execute (code d f rhs) (tailCost rhs tail) ⟨addr d,tail,[],acc⟩ =
      some (acc.reverse ++ (if rhs then tail else []),tailCost rhs tail) := by
  have hs : Steps (code d f rhs) ⟨addr d,tail,[],acc⟩
      ⟨if rhs then 5 else 4,tail,[],acc⟩ 1 := step (loop_fetch d f rhs) rfl stop
  cases rhs
  · rw [if_neg (by decide : ¬ false = true),List.append_nil]
    exact hs (f := 1) (c := 1) rfl
  · exact hs (copy_tail d f true tail acc)

def input (xs : List (Fin d → α)) (tail : Bits) : Bits :=
  List.replicate xs.length true ++ false :: (natural d ++ (matrix get xs ++ tail))

def output (xs : List (Fin d → α)) (tail : Bits) : Bits :=
  chosen f get xs ++ if rhs then tail else []

def ticks (xs : List (Fin d → α)) (tail : Bits) :=
  tailCost rhs tail + (xs.length + (matrix get xs).length + (chosen f get xs).length) +
    (natural d).length + (2*xs.length+1)

theorem execution (xs : List (Fin d → α)) (tail : Bits) :
    let t := ticks f rhs get xs tail
    run (code d f rhs) (input get xs tail) t = some (output f rhs get xs tail,t) := by
  have ha := tokens d f rhs xs.length [] (natural d ++ (matrix get xs ++ tail))
  rw [List.append_nil,FramePair.natural_frame] at ha
  have hb := skip_header d f rhs d.bits (List.replicate xs.length true) (matrix get xs ++ tail)
  have hc := rows f rhs get xs tail []
  rw [List.append_nil] at hc
  have he := ha (hb (hc (finish f rhs d tail (chosen f get xs).reverse)))
  rw [List.reverse_reverse] at he
  simpa only [ticks,input,output,FramePair.natural_frame] using he

theorem ticks_le (xs : List (Fin d → α)) (tail : Bits) :
    ticks f rhs get xs tail ≤ 3*(input get xs tail).length+2 := by
  have h := chosen_le f get xs
  simp only [ticks,input,tailCost,List.length_append,List.length_cons,List.length_replicate]
  split <;> omega

noncomputable def solver (d : ℕ) : Solver := ⟨code d f rhs,3*X+2⟩

theorem produces (xs : List (Fin d → α)) (tail : Bits) :
    (solver f rhs d).Produces (input get xs tail) (output f rhs get xs tail) := by
  refine ⟨_,run_mono (execution f rhs get xs tail) ?_⟩
  simp only [solver,eval_add,eval_mul,eval_ofNat,eval_X]
  exact ticks_le f rhs get xs tail

end FlatnessBits.ColumnMachine
