/-
Authors: Ziyu Wang, Zaiwen Wen
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: TropicalFatFish/ReasBook-integer-programming@d380aaa277a7a97379616d8bd2809e751c1052f4:ReasBook/Books/IntegerProgramming_Conforti_2014/README.md (Confirmed formalization attribution).
Attribution scope: project formalization contributors, confirmed by the submitter on 2026-11-04.
-/

/- Released under Apache 2.0 license as described in the file LICENSE. -/
import IntegerProgramming_Conforti_2014.Integer.Chapters.Chap09.section_9_1.ch9_sec9_1_2_JobCycle

namespace FlatnessBits.JobProgram
open Binary Polynomial JobCycle
open PortBatch (Pair pack)
open DescentWriter (put)

/-- All transitions, including the loop back-edge, are included in the count. -/
theorem bounds (p : Bits) (xs : List Pair) :
    total p xs ≤ 5*p.length*(pack xs).length+5*(pack xs).length ∧
    total p xs ≤ 4*(put p xs).length := by
  induction xs with
  | nil => simp [total]
  | cons z xs ih =>
    obtain ⟨a,b⟩ := z
    rw [total,charge,pack,show put p ((a,b)::xs) = LevelRecord.job p a b ++ put p xs by rfl]
    simp only [List.length_append,LevelRecord.length,SystemFrames.frame_length,Nat.mul_add,
      Nat.mul_one]
    omega

def fuel (s : ℕ) := 3*s*s + 5*s + 3

theorem budget (p : Bits) (xs : List Pair) :
    cost p xs ≤ fuel (frame p ++ pack xs).length := by
  let s := (frame p ++ pack xs).length
  have e : s = 2*p.length+1+(pack xs).length := by
    rw [← SystemFrames.frame_length,← List.length_append]
  have h := Nat.mul_le_mul (show 2*p.length ≤ s by omega)
    (show (pack xs).length ≤ s by omega)
  rw [Nat.mul_assoc] at h
  have b := (bounds p xs).1
  rw [Nat.mul_assoc] at b
  change 3*p.length+1+total p xs+2 ≤ 3*s*s + 5*s + 3
  rw [Nat.mul_assoc 3 s s]
  omega

def machine : BitRoutine where
  code := JobStack.code
  fuel := fuel
  polynomial := ⟨3*X*X + 5*X + 3, by
    intro n
    simp only [eval_add,eval_mul,eval_X,eval_ofNat,fuel]⟩

theorem executed (p : Bits) (xs : List Pair) :
    IndexedCode.compute machine (frame p ++ pack xs) = some (put p xs,cost p xs) := by
  rw [IndexedCode.compute,IndexedCode.exact_run]
  exact run_mono (exact_run p xs) (budget p xs)

theorem writes (p : Bits) (xs : List Pair) :
    machine.Emits (frame p ++ pack xs) (put p xs) :=
  ⟨_,run_mono (exact_run p xs) (budget p xs)⟩

theorem insufficient (p : Bits) (xs : List Pair) {k : ℕ}
    (hk : k < cost p xs) :
    IndexedCode.evalCode JobStack.code (frame p ++ pack xs) k = none := by
  rw [IndexedCode.exact_run]
  cases h : run JobStack.code (frame p ++ pack xs) k with
  | none => rfl
  | some r =>
    have hm := run_mono h hk.le
    rw [exact_run] at hm
    have e := Option.some.inj hm
    subst r
    exact False.elim (Nat.not_le.mpr hk (cost_bounds h).2.1)

end FlatnessBits.JobProgram
