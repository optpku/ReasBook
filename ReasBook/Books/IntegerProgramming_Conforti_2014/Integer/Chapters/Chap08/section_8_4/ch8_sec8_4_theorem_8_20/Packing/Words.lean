/-
Authors: Ziyu Wang, Zaiwen Wen
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: TropicalFatFish/ReasBook-integer-programming@d380aaa277a7a97379616d8bd2809e751c1052f4:ReasBook/Books/IntegerProgramming_Conforti_2014/README.md (Confirmed formalization attribution).
Attribution scope: project formalization contributors, confirmed by the submitter on 2026-11-04.
-/

import IntegerProgramming_Conforti_2014.Integer.Chapters.Chap08.section_8_4.ch8_sec8_4_theorem_8_20.Charges
import IntegerProgramming_Conforti_2014.Integer.Chapters.Chap08.section_8_4.ch8_sec8_4_theorem_8_20.Target

namespace CuttingStockProblem.Cells820.Packing
open BitRun FlatnessBits

/- Little endian magnitudes. Canonical zero has an empty magnitude
and a false sign. The data path below never indexes an arbitrary word. -/
abbrev Key := List Unit
abbrev Signed := Bool × Word
def key (n : ℕ) : Key := List.replicate n ()
def reprZ (z : ℤ) : Signed := (decide (z < 0),z.natAbs.bits)

def up : Word → Work Word
  | [] => pure [true]
  | false::xs => pure (true::xs)
  | true::xs => do return false::(← up xs)

def down : Word → Work Word
  | [] => pure []
  | true::xs => pure (if xs.isEmpty then [] else false::xs)
  | false::xs => do return true::(← down xs)

lemma up_ok (n : ℕ) : (up n.bits).out = (n+1).bits := by
  induction n using Nat.binaryRec' with
  | zero => rfl
  | bit b n h ih =>
    rw [Nat.bits_append_bit n b h]
    cases b
    · rw [show Nat.bit false n = 2*n by simp [Nat.bit],Nat.bit1_bits]; rfl
    · rw [show Nat.bit true n+1 = 2*(n+1) by simp [Nat.bit]; omega,
        Nat.bit0_bits _ (by omega)]
      simp [up,ih]

lemma nonempty_bits {n : ℕ} (hn : 0 < n) : n.bits.isEmpty = false := by
  rw [List.isEmpty_eq_false_iff]
  intro e
  have h := Nat.size_eq_bits_len n
  rw [e,List.length_nil] at h
  have := Nat.size_pos.mpr hn
  omega

lemma down_ok (n : ℕ) : (down (n+1).bits).out = n.bits := by
  induction n using Nat.binaryRec' with
  | zero => rfl
  | bit b n h ih =>
    rw [Nat.bits_append_bit n b h]
    cases b
    · have hn : 0 < n := Nat.pos_of_ne_zero fun e => Bool.false_ne_true (h e)
      rw [show Nat.bit false n = 2*n by simp [Nat.bit],Nat.bit1_bits]
      simp [down,nonempty_bits hn]
    · rw [show Nat.bit true n+1 = 2*(n+1) by simp [Nat.bit]; omega,
        Nat.bit0_bits _ (by omega)]
      simp [down,ih]

lemma ud_cost (w : Word) : (up w).steps ≤ 2*w.length+1 ∧ (down w).steps ≤ 2*w.length+1 := by
  induction w with
  | nil => decide
  | cons b w ih => cases b <;> simp only [up,down,bind_steps,pure_steps,List.length_cons] <;> omega

def lower (x : Signed) : Work Signed :=
  if x.1 || x.2.isEmpty then do return (true,← up x.2)
  else do return (false,← down x.2)

@[simp] lemma reprN (n : ℕ) : reprZ (n:ℤ) = (false,n.bits) := by
  simp only [reprZ,Int.natAbs_natCast,decide_eq_false (show ¬ (n:ℤ) < 0 by omega)]

lemma lower_ok (z : ℤ) : (lower (reprZ z)).out = reprZ (z-1) := by
  cases z with
  | ofNat n =>
    cases n with
    | zero => rfl
    | succ n =>
      change (lower (reprZ ((n+1:ℕ):ℤ))).out = reprZ (((n+1:ℕ):ℤ)-1)
      rw [show ((n+1:ℕ):ℤ)-1 = n by omega,reprN,reprN]
      simp only [lower,nonempty_bits (Nat.succ_pos n),Bool.or_self, Bool.false_eq_true,
        if_false,bind_out,pure_out,down_ok]
  | negSucc n =>
    rw [show Int.negSucc n-1 = Int.negSucc (n+1) by omega]
    simp [reprZ,lower,up_ok]

def residual (B : Word) : Key → Work Signed
  | [] => pure (false,B)
  | _::xs => do lower (← residual B xs)

lemma residual_ok (B h : ℕ) : (residual B.bits (key h)).out = reprZ ((B:ℤ)-h) := by
  induction h with
  | zero => simp [key,residual,reprZ]
  | succ h ih =>
    rw [key,List.replicate_succ,residual,bind_out,← key,ih,lower_ok]
    congr 1; omega

def count {α : Type} : List α → Work Word
  | [] => pure []
  | _::xs => do up (← count xs)

lemma count_ok {α : Type} (xs : List α) : (count xs).out = xs.length.bits := by
  induction xs with
  | nil => rfl
  | cons a xs ih => simp only [count,bind_out,ih,up_ok,List.length_cons]

end CuttingStockProblem.Cells820.Packing
