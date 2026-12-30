/-
Authors: Ziyu Wang, Zaiwen Wen
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: TropicalFatFish/ReasBook-integer-programming@d380aaa277a7a97379616d8bd2809e751c1052f4:ReasBook/Books/IntegerProgramming_Conforti_2014/README.md (Confirmed formalization attribution).
Attribution scope: project formalization contributors, confirmed by the submitter on 2026-11-04.
-/

/- Released under Apache 2.0 license as described in the file LICENSE. -/
import IntegerProgramming_Conforti_2014.Integer.Chapters.Chap09.section_9_1.ch9_sec9_1_2_BitRoutine

/-! In each canonical signed integer, skip the sign and inspect the first
magnitude tag. A zero ends there. A positive tag witnesses a digit and
hence a nonzero coordinate, regardless of the remaining digits. -/
namespace FlatnessBits.VectorNonzero
open Binary Polynomial
open ProgramChain (Steps step stop)

def code : Program :=
  [.pop false 2 1 1, .pop false 5 0 3, .emit false 4, .emit true 4, .halt]

def routine : BitRoutine := ⟨code,fun n ↦ n+3,⟨X+3,fun _ ↦ by simp⟩⟩

private theorem skip (xs : Bits) :
    Steps code ⟨0,integer 0 ++ xs,[],[]⟩ ⟨0,xs,[],[]⟩ 2 := by
  refine step (i := .pop false 2 1 1) rfl rfl ?_
  exact step (i := .pop false 5 0 3) rfl rfl stop

private theorem found (q : ℤ) (h : q ≠ 0) (tail : Bits) :
    run code (integer q ++ tail) 4 = some ([true],4) := by
  have ne : q.natAbs.bits ≠ [] := by
    intro he
    have hz := Nat.size_eq_bits_len q.natAbs
    rw [he,List.length_nil] at hz
    apply h
    simpa using (Nat.size_eq_zero.mp hz.symm)
  obtain ⟨b,bs,e⟩ := List.exists_cons_of_ne_nil ne
  rw [integer,natural,e]
  cases decide (q < 0) <;> rfl

def cost : List ℤ → ℕ
  | [] => 3
  | q::qs => if q = 0 then cost qs + 2 else 4

theorem execution (qs : List ℤ) : run code (qs.flatMap integer) (cost qs) =
    some ([qs.any (fun q ↦ decide (q ≠ 0))],cost qs) := by
  induction qs with
  | nil => rfl
  | cons q qs ih =>
    by_cases h : q = 0
    · subst q
      simp only [List.flatMap_cons,List.any_cons,cost,if_pos,ne_eq,not_true_eq_false,
        decide_false,Bool.false_or]
      exact skip _ ih
    · simpa [cost,h] using found q h (qs.flatMap integer)

theorem bound (qs : List ℤ) : cost qs ≤ (qs.flatMap integer).length + 3 := by
  induction qs with
  | nil => exact le_rfl
  | cons q qs ih =>
    rw [cost,List.flatMap_cons,List.length_append]
    split
    · subst q
      rw [show (integer 0).length = 2 by rfl]
      omega
    · rw [integer,List.length_cons]
      omega

theorem exact_steps {n : ℕ} (d : Fin n → ℤ) :
    run routine.code (vector d) (routine.fuel (vector d).length) =
      some ([decide (d ≠ 0)],cost (List.ofFn d)) := by
  have he : (List.ofFn d).any (fun q ↦ decide (q ≠ 0)) = decide (d ≠ 0) := by
    apply Bool.eq_iff_iff.mpr
    simp [List.any_eq_true,funext_iff]
  rw [← he]
  exact run_mono (execution _) (bound _)

theorem emits {n : ℕ} (d : Fin n → ℤ) :
    routine.Emits (vector d) [decide (d ≠ 0)] := ⟨_,exact_steps d⟩

end FlatnessBits.VectorNonzero
