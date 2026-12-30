/-
Authors: Ziyu Wang, Zaiwen Wen
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: TropicalFatFish/ReasBook-integer-programming@d380aaa277a7a97379616d8bd2809e751c1052f4:ReasBook/Books/IntegerProgramming_Conforti_2014/README.md (Confirmed formalization attribution).
Attribution scope: project formalization contributors, confirmed by the submitter on 2026-11-04.
-/

/- Released under Apache 2.0 license as described in the file LICENSE. -/
import IntegerProgramming_Conforti_2014.Integer.Chapters.Chap09.section_9_1.ch9_sec9_1_2_TimedSelect

/-! Choose the first violated adjacent comparison from its bit tape.
All alternatives consume the entire comparison vector before touching
the variable-length integer fields. The output starts with a loop flag. -/
namespace FlatnessBits.FlagExchange
open Conforti96 RationalAdjacent PrintedRun MatrixWrite ProgramChain Stream SwapField
variable {n : ℕ}

def ignore : ℕ → Program → Program
  | 0,p => p
  | m+1,p => .pop false 1 1 1 :: (ignore m p).map (shift 1)

theorem ignored (p : Program) (bs xs ys : Bits) (t : ℕ)
    (h : run p xs t = some (ys,t)) :
    run (ignore bs.length p) (bs ++ xs) (t+bs.length) = some (ys,t+bs.length) := by
  induction bs with
  | nil => exact h
  | cons b bs ih =>
    let pre : Program := [.pop false 1 1 1]
    have hh := (relocated pre (ignore bs.length p) {left := bs ++ xs} (t+bs.length)).trans ih
    rw [List.length_cons,ignore,List.cons_append,← Nat.add_assoc]
    exact step (i := .pop false 1 1 1) rfl (by cases b <;> rfl) stop hh

def flag (b : Bool) (p : Program) : Program := .emit b 1 :: p.map (shift 1)

theorem flagged (b : Bool) (p : Program) (xs ys : Bits) (t : ℕ)
    (h : run p xs t = some (ys,t)) :
    run (flag b p) xs (t+1) = some (b::ys,t+1) := by
  have hh := (relocated [.emit b 1] p {left := xs} t).trans h
  have hw := SignBranch.write_prefix [b] hh
  have hs : Steps (flag b p) {left := xs} ⟨1,xs,[],[b]⟩ 1 :=
    step (i := .emit b 1) rfl rfl stop
  exact hs hw

def keep (d : ℕ) := program (repeatB (repeatB echo d) d)

theorem copied (V : Change n) :
    run (keep n) (enc V) (1+2*(enc V).length) = some (enc V,1+2*(enc V).length) := by
  have h := SwapRows.repeat_pass (x := @vector n) (y := @vector n)
    (cost := fun v ↦ 2*(vector v).length) SwapRows.copy (fun i ↦ V i)
  have he := complete h []
  rw [List.append_nil,← Finset.mul_sum,← flat_length] at he
  exact he

def code : List (Fin (n-1)) → Program
  | [] => flag false (keep n)
  | i::is => FieldBranch.choose (code is) (ignore is.length (flag true (SwapRows.code (n := n) i)))

def output (V : Change n) : Option (Fin (n-1)) → Bits
  | none => false :: enc V
  | some i => true :: enc (interchange V i)

def work (V : Change n) : Option (Fin (n-1)) → ℕ
  | none => 1+2*(enc V).length
  | some i => SwapRows.charge V i

variable (B : RationalBasis n) (V : Change n)

theorem exact_run (is : List (Fin (n-1))) :
    run (code (n := n) is) (is.map (bad B V) ++ enc V)
      (work V (scan B V is)+1+is.length) =
    some (output V (scan B V is),work V (scan B V is)+1+is.length) := by
  induction is with
  | nil => exact flagged false _ _ _ _ (copied V)
  | cons i is ih =>
    rw [code,List.map_cons,List.cons_append,List.length_cons,scan]
    cases h : bad B V i with
    | false =>
      simp only [Bool.false_eq_true,if_false,← Nat.add_assoc]
      exact FieldBranch.select_run _ _ false _ _ _ _ ih
    | true =>
      have hx := SwapRows.execution V i []
      rw [List.append_nil] at hx
      have ht := ignored _ (is.map (bad B V)) _ _ _ (flagged true _ _ _ _ hx)
      rw [List.length_map] at ht
      simp only [if_true,← Nat.add_assoc]
      exact FieldBranch.select_run _ _ true _ _ _ _ ht

end FlatnessBits.FlagExchange

namespace FlatnessBits.FlagExchange
open Conforti96 RationalAdjacent PrintedRun MatrixWrite ProgramChain Stream SwapField Polynomial
variable {n : ℕ}

theorem ignore_length (m : ℕ) (p : Program) : (ignore m p).length = p.length + m := by
  induction m with
  | zero => rfl
  | succ m ih => rw [ignore,List.length_cons,List.length_map,ih]; omega

theorem size (is : List (Fin (n-1))) :
    (code (n := n) is).length ≤ n*(n*9)+2 + is.length*(n*(9*n+12)+3+is.length) := by
  induction is with
  | nil =>
    have h (k : ℕ) : (echo k).length = 9 := rfl
    rw [code,flag,List.length_cons,List.length_map,keep,program,List.length_append,
      SwapRows.repeat_length (SwapRows.repeat_length h n)]
    simp
  | cons i is ih =>
    rw [code,FieldBranch.choose,List.length_append,List.length_cons,List.length_map,List.length_map,
      ignore_length,flag,List.length_cons,List.length_map,SwapRows.code_length,List.length_cons,
      Nat.succ_mul is.length]
    have h := Nat.mul_le_mul_left is.length
      (Nat.le_succ (n*(9*n+12)+3+is.length))
    rw [Nat.succ_eq_add_one] at h
    rw [← Nat.add_assoc (n*(9*n+12)+3) is.length 1]
    omega

def machine (d : ℕ) : BitRoutine where
  code := code (n := d) (List.finRange (d-1))
  fuel := fun l ↦ 6*l+3
  polynomial := ⟨6*X+3,fun _ ↦ by simp⟩

variable (B : RationalBasis n) (V : Change n)
def source := (List.finRange (n-1)).map (bad B V) ++ enc V
def ticks := work V (pick B V) + 1 + (n-1)

theorem work_bound (r : Option (Fin (n-1))) : work V r ≤ 1+6*(enc V).length+n := by
  cases r with
  | none => rw [work]; omega
  | some i => exact SwapRows.charge_bound _ _

theorem length : (source B V).length = n-1+(enc V).length := by
  rw [source,List.length_append,List.length_map,List.length_finRange]

theorem bound : ticks B V ≤ 6*(source B V).length+3 := by
  have := work_bound V (pick B V)
  rw [ticks,length]
  omega

theorem execution :
    IndexedCode.compute (machine n) (source B V) = some (output V (pick B V),ticks B V) := by
  have h := exact_run B V (List.finRange (n-1))
  rw [List.length_finRange] at h
  rw [IndexedCode.compute,IndexedCode.exact_run]
  exact run_mono h (bound B V)

end FlatnessBits.FlagExchange
