/-
Authors: Ziyu Wang, Zaiwen Wen
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: TropicalFatFish/ReasBook-integer-programming@d380aaa277a7a97379616d8bd2809e751c1052f4:ReasBook/Books/IntegerProgramming_Conforti_2014/README.md (Confirmed formalization attribution).
Attribution scope: project formalization contributors, confirmed by the submitter on 2026-11-04.
-/

/- Released under Apache 2.0 license as described in the file LICENSE. -/
import IntegerProgramming_Conforti_2014.Integer.Chapters.Chap09.section_9_1.ch9_sec9_1_2_BitRoutine

/-! Scan masks for boundedness (all true) or full dimension (all false).
Stop immediately on the first mismatch. -/
namespace FlatnessBits.UniformBits
open Polynomial
open ProgramChain (Steps step stop)

def code (want : Bool) : Program :=
  [.pop false 1 (if want then 2 else 0) (if want then 0 else 2),
   .emit true 3,.emit false 3,.halt]

def ticks (want : Bool) : Bits → ℕ
  | [] => 3
  | b :: bs => if b = want then ticks want bs + 1 else 3

def check (want : Bool) (xs : Bits) : Option (Bool × ℕ) := do
  let ([b],t) ← run (code want) xs (xs.length+3) | none
  return (b,t)

theorem execution (want : Bool) (xs : Bits) :
    run (code want) xs (ticks want xs) =
      some ([xs.all (fun b ↦ b == want)],ticks want xs) := by
  induction xs with
  | nil => cases want <;> rfl
  | cons b xs ih =>
    by_cases h : b = want
    · subst b
      rw [ticks,if_pos rfl,List.all_cons,beq_self_eq_true,Bool.true_and]
      have hs : Steps (code want) ⟨0,want::xs,[],[]⟩ ⟨0,xs,[],[]⟩ 1 := by
        refine step (i := .pop false 1 (if want then 2 else 0) (if want then 0 else 2))
          rfl ?_ stop
        cases want <;> rfl
      exact hs ih
    · cases b <;> cases want <;> first | contradiction | rfl

theorem bound (want : Bool) (xs : Bits) : ticks want xs ≤ xs.length+3 := by
  induction xs with
  | nil => exact le_rfl
  | cons b xs ih => rw [ticks,List.length_cons]; split <;> omega

theorem certified {n : ℕ} (want : Bool) (f : Fin n → Bool) : ∃ t,
    check want (List.ofFn f) = some (decide (∀ i, f i = want),t) ∧ t ≤ n+3 := by
  have hb := bound want (List.ofFn f)
  have he := run_mono (execution want (List.ofFn f)) hb
  have ha : (List.ofFn f).all (fun b ↦ b == want) = decide (∀ i, f i = want) := by
    apply Bool.eq_iff_iff.mpr
    simp [List.all_eq_true]
  rw [ha] at he
  rw [List.length_ofFn] at hb
  refine ⟨_,?_,hb⟩
  simp only [check,he,Option.bind_eq_bind,Option.bind_some,Option.pure_def]

end FlatnessBits.UniformBits
