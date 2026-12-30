/-
Authors: Ziyu Wang, Zaiwen Wen
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: TropicalFatFish/ReasBook-integer-programming@d380aaa277a7a97379616d8bd2809e751c1052f4:ReasBook/Books/IntegerProgramming_Conforti_2014/README.md (Confirmed formalization attribution).
Attribution scope: project formalization contributors, confirmed by the submitter on 2026-11-04.
-/

/- Released under Apache 2.0 license as described in the file LICENSE. -/
import IntegerProgramming_Conforti_2014.Integer.Chapters.Chap09.section_9_1.ch9_sec9_1_2_BitRoutine

/-! Detect the first nonzero numerator in a vector of canonical rational
fields. A zero field has exactly five bits. On a nonzero field the
machine can stop immediately after its sign and first numerator tag. -/
namespace FlatnessBits.RowNonzero
open Binary Polynomial
open ProgramChain (Steps step stop)

def code : Program :=
  [.pop false 5 1 1,.pop false 5 2 6,.pop false 5 3 3,.pop false 5 4 4,
   .pop false 5 0 0,.emit false 7,.emit true 7,.halt]

def routine : BitRoutine := ⟨code,fun n ↦ n+3,⟨X+3,fun _ ↦ by simp⟩⟩

private theorem skip (xs : Bits) :
    Steps code ⟨0,rational 0 ++ xs,[],[]⟩ ⟨0,xs,[],[]⟩ 5 := by
  refine step (i := .pop false 5 1 1) rfl rfl ?_
  refine step (i := .pop false 5 2 6) rfl rfl ?_
  refine step (i := .pop false 5 3 3) rfl rfl ?_
  refine step (i := .pop false 5 4 4) rfl rfl ?_
  exact step (i := .pop false 5 0 0) rfl rfl stop

private theorem found (q : ℚ) (h : q ≠ 0) (tail : Bits) :
    run code (rational q ++ tail) 4 = some ([true],4) := by
  have ne : q.num.natAbs.bits ≠ [] := by
    intro he
    have hz := Nat.size_eq_bits_len q.num.natAbs
    rw [he,List.length_nil] at hz
    apply h
    simpa using (Nat.size_eq_zero.mp hz.symm)
  obtain ⟨b,bs,e⟩ := List.exists_cons_of_ne_nil ne
  rw [rational,integer,natural,e]
  cases decide (q.num < 0) <;> rfl

def cost : List ℚ → ℕ
  | [] => 3
  | q::qs => if q = 0 then cost qs + 5 else 4

theorem execution (qs : List ℚ) : run code (qs.flatMap rational) (cost qs) =
    some ([qs.any (fun q ↦ decide (q ≠ 0))],cost qs) := by
  induction qs with
  | nil => rfl
  | cons q qs ih =>
    by_cases h : q = 0
    · subst q
      simp only [List.flatMap_cons,List.any_cons,cost,if_pos,ne_eq,not_true_eq_false,
        decide_false,Bool.false_or]
      exact skip _ ih
    · simpa [cost,h] using found q h (qs.flatMap rational)

theorem bound (qs : List ℚ) : cost qs ≤ (qs.flatMap rational).length + 3 := by
  induction qs with
  | nil => exact le_rfl
  | cons q qs ih =>
    rw [cost,List.flatMap_cons,List.length_append]
    split
    · subst q
      rw [show (rational 0).length = 5 by rfl]
      omega
    · rw [rational_length]
      omega

theorem emits {n : ℕ} (v : Fin n → ℚ) :
    routine.Emits (rationals v) [decide (v ≠ 0)] := by
  have he : (List.ofFn v).any (fun q ↦ decide (q ≠ 0)) = decide (v ≠ 0) := by
    apply Bool.eq_iff_iff.mpr
    simp [List.any_eq_true,funext_iff]
  rw [← he]
  exact ⟨_,run_mono (execution _) (bound _)⟩

end FlatnessBits.RowNonzero
