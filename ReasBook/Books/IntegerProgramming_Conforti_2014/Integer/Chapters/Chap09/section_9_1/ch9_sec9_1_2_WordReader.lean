/-
Authors: Ziyu Wang, Zaiwen Wen
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: TropicalFatFish/ReasBook-integer-programming@d380aaa277a7a97379616d8bd2809e751c1052f4:ReasBook/Books/IntegerProgramming_Conforti_2014/README.md (Confirmed formalization attribution).
Attribution scope: project formalization contributors, confirmed by the submitter on 2026-11-04.
-/

/- Released under Apache 2.0 license as described in the file LICENSE. -/
import IntegerProgramming_Conforti_2014.Integer.Chapters.Chap09.section_9_5.ch9_sec9_5_exercise_9_10_Word

/-! Convert a signed, self-delimiting integer with an explicit padding tail
to a little-endian word. The program does not depend on the chosen width. -/

namespace FlatnessBits.WordReader
open Binary

def input (w : ℕ) (z : ℤ) : Bits :=
  integer z ++ List.replicate (w - z.natAbs.size) false

def budget (w : ℕ) : ℕ := 3 * w + 4

/-- States 1–3 respectively copy, wait for the first one, and complement.
States 12 and 14 extend the result by zeros and ones respectively. -/
def code : Program :=
  [.pop false 16 1 2,
   .pop false 16 12 4, .pop false 16 12 5, .pop false 16 14 6,
   .pop false 16 7 8, .pop false 16 9 10, .pop false 16 10 11,
   .emit false 1, .emit true 1, .emit false 2, .emit true 3, .emit false 3,
   .pop false 16 13 13, .emit false 12, .pop false 16 15 15, .emit true 14, .halt]

private inductive Mode where
  | copy | neg | flip

private def pc : Mode → ℕ
  | .copy => 1
  | .neg => 2
  | .flip => 3

private def value (m : Mode) (n : ℕ) : ℤ :=
  match m with
  | .copy => n
  | .neg => -(n : ℤ)
  | .flip => -(n : ℤ) - 1

private def next : Mode → Bool → Mode
  | .neg, true => .flip
  | m, _ => m

private def emitBit : Mode → Bool → Bool
  | .flip, b => !b
  | _, b => b

private theorem digit (m : Mode) (b : Bool) (n : ℕ) :
    low (value m (Nat.bit b n)) = emitBit m b ∧
    value m (Nat.bit b n) / 2 = value (next m b) n := by
  cases m <;> cases b <;> simp [low, value, Nat.bit, emitBit, next] <;> omega

private def tick (r : Option (Bits × ℕ)) : Option (Bits × ℕ) := do
  let a ← r
  return (a.1, a.2 + 1)

private theorem padding (p : ℕ) (b : Bool) (acc : Bits) :
    execute code (2*p + 2) ⟨if b then 14 else 12, List.replicate p false, [], acc⟩ =
      some (acc.reverse ++ word p (if b then -1 else 0), 2*p + 2) := by
  induction p generalizing acc with
  | zero =>
    simp only [word, List.append_nil]
    cases b <;> rfl
  | succ p ih =>
    have he : execute code (2*p + 2 + 2)
        ⟨if b then 14 else 12, false :: List.replicate p false, [], acc⟩ =
        tick (tick (execute code (2*p + 2)
          ⟨if b then 14 else 12, List.replicate p false, [], b :: acc⟩)) := by
      cases b <;> rfl
    rw [show 2*(p+1) + 2 = 2*p + 2 + 2 by omega, List.replicate_succ, he,
      ih, word, List.reverse_cons, List.append_assoc, List.singleton_append]
    cases b <;> rfl

private theorem digits (n p : ℕ) (m : Mode) (acc : Bits) :
    execute code (3*n.size + 2*p + 3)
      ⟨pc m, natural n ++ List.replicate p false, [], acc⟩ =
    some (acc.reverse ++ word (n.size + p) (value m n), 3*n.size + 2*p + 3) := by
  induction n using Nat.binaryRec' generalizing m acc with
  | zero =>
    have hp := padding p (emitBit m false) acc
    simp only [Nat.size_zero, mul_zero, zero_add]
    have he : execute code (2*p + 3) ⟨pc m, natural 0 ++ List.replicate p false, [], acc⟩ =
        tick (execute code (2*p + 2)
          ⟨if emitBit m false then 14 else 12, List.replicate p false, [], acc⟩) := by
      cases m <;> rfl
    rw [he,hp]
    cases m <;> rfl
  | bit b n h ih =>
    have hs : (Nat.bit b n).size = n.size + 1 := by
      rw [← Nat.size_eq_bits_len, Nat.bits_append_bit n b h, List.length_cons,
        Nat.size_eq_bits_len]
    have hn : natural (Nat.bit b n) = true :: b :: natural n := by
      simp [natural, Nat.bits_append_bit n b h]
    let f := 3*n.size + 2*p + 3
    have he : execute code (f + 3)
        ⟨pc m, true :: b :: (natural n ++ List.replicate p false), [], acc⟩ =
        tick (tick (tick (execute code f
          ⟨pc (next m b), natural n ++ List.replicate p false, [], emitBit m b :: acc⟩))) := by
      cases m <;> cases b <;> rfl
    rw [hs, show 3*(n.size+1) + 2*p + 3 = f + 3 by unfold f; omega, hn,
      List.cons_append, List.cons_append, he, show f = 3*n.size + 2*p + 3 from rfl, ih,
      show n.size + 1 + p = n.size + p + 1 by omega,
      word, (digit m b n).1, (digit m b n).2, List.reverse_cons, List.append_assoc,
      List.singleton_append]
    rfl

theorem exact_execution (w : ℕ) (z : ℤ) (h : z.natAbs.size ≤ w) :
    run code (input w z) (budget w) =
      some (word w z, 2*w + z.natAbs.size + 4) := by
  let m : Mode := if z < 0 then .neg else .copy
  have hm : value m z.natAbs = z := by
    unfold m
    by_cases hz : z < 0
    · simp [hz, value, abs_of_neg hz]
    · simp [hz, value, abs_of_nonneg (le_of_not_gt hz)]
  let p := w - z.natAbs.size
  let f := 3*z.natAbs.size + 2*p + 3
  have he : run code (input w z) (f+1) =
      tick (execute code f ⟨pc m, natural z.natAbs ++ List.replicate p false, [], []⟩) := by
    have hpc : pc m = if decide (z < 0) then 2 else 1 := by
      by_cases hz : z < 0 <;> simp [hz, m, pc]
    rw [hpc]
    unfold input integer
    cases decide (z < 0) <;> rfl
  have hr : run code (input w z) (f+1) = some (word w z, f+1) := by
    have hd := digits z.natAbs p m []
    rw [hm, Nat.add_sub_of_le h] at hd
    rw [he,hd]
    rfl
  have hf : f+1 = 2*w + z.natAbs.size + 4 := by unfold f p; omega
  have hb : budget w = f+1+p := by unfold budget f p; omega
  rw [hb, ← hf]
  exact stable hr p

theorem execution (w : ℕ) (z : ℤ) (h : z.natAbs.size ≤ w) :
    ∃ t, run code (input w z) (budget w) = some (word w z,t) ∧ t ≤ budget w :=
  ⟨_, exact_execution w z h, by unfold budget; omega⟩

end FlatnessBits.WordReader
