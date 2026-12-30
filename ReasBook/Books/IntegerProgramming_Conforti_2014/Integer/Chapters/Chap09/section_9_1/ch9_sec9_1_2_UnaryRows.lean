/-
Authors: Ziyu Wang, Zaiwen Wen
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: TropicalFatFish/ReasBook-integer-programming@d380aaa277a7a97379616d8bd2809e751c1052f4:ReasBook/Books/IntegerProgramming_Conforti_2014/README.md (Confirmed formalization attribution).
Attribution scope: project formalization contributors, confirmed by the submitter on 2026-11-04.
-/

/- Released under Apache 2.0 license as described in the file LICENSE. -/
import IntegerProgramming_Conforti_2014.Integer.Chapters.Chap09.section_9_1.ch9_sec9_1_2_FrameLift

/-! Turn a binary row count into one marker per row and a terminator.
The running time is linear in the row count, which may be exponential
in the length of the binary field alone. -/
namespace FlatnessBits.UnaryRows
open ProgramChain (Steps step stop join)

def code : Program :=
  [.pop false 3 1 2, .push true false 0, .push true true 0,
   .pop true 12 4 5, .push true false 6, .push true false 8,
   .pop false 9 7 7, .push true true 10, .push true true 6,
   .pop true 3 3 11, .push true true 6, .push false true 9,
   .pop false 14 13 13, .emit true 12, .emit false 15, .halt]

private def marks (m : ℕ) := List.replicate m true

private theorem gather (x r : Bits) :
    Steps code ⟨0,x,r,[]⟩ ⟨3,[],x.reverse ++ r,[]⟩ (2 * x.length + 1) := by
  induction x generalizing r with
  | nil => exact step (i := .pop false 3 1 2) rfl rfl stop
  | cons b x ih =>
    rw [List.length_cons, show 2*(x.length+1)+1 = 2*x.length+1+2 by omega,
      List.reverse_cons, List.append_assoc, List.singleton_append]
    cases b
    · refine step (i := .pop false 3 1 2) rfl rfl ?_
      exact step (i := .push true false 0) rfl rfl (ih _)
    · refine step (i := .pop false 3 1 2) rfl rfl ?_
      exact step (i := .push true true 0) rfl rfl (ih _)

/-- Each marker taken from the left adds two above the right delimiter. -/
private theorem double (m k : ℕ) (r : Bits) :
    Steps code ⟨6,marks m,marks k ++ r,[]⟩
      ⟨9,[],marks (2*m+k) ++ r,[]⟩ (3*m+1) := by
  induction m generalizing k with
  | zero =>
    rw [Nat.mul_zero, Nat.zero_add]
    exact step (i := .pop false 9 7 7) rfl rfl stop
  | succ m ih =>
    rw [show 3*(m+1)+1 = 3*m+1+3 by omega,
      show 2*(m+1)+k = 2*m+(k+2) by omega]
    refine step (i := .pop false 9 7 7) rfl rfl ?_
    refine step (i := .push true true 10) rfl rfl ?_
    exact step (i := .push true true 6) rfl rfl (ih (k+2))

private theorem restore (m k : ℕ) (r : Bits) :
    Steps code ⟨9,marks k,marks m ++ (false :: r),[]⟩
      ⟨3,marks (m+k),r,[]⟩ (2*m+1) := by
  induction m generalizing k with
  | zero =>
    rw [Nat.zero_add]
    exact step (i := .pop true 3 3 11) rfl rfl stop
  | succ m ih =>
    rw [show 2*(m+1)+1 = 2*m+1+2 by omega, show m+1+k = m+(k+1) by omega]
    refine step (i := .pop true 3 3 11) rfl rfl ?_
    exact step (i := .push false true 9) rfl rfl (ih (k+1))

private theorem digit (b : Bool) (m : ℕ) (r : Bits) :
    Steps code ⟨3,marks m,b::r,[]⟩ ⟨3,marks (Nat.bit b m),r,[]⟩
      (7*m+4+3*b.toNat) := by
  cases b
  · rw [show Nat.bit false m = 2*m+0 by simp [Nat.bit],
      show 7*m+4+3*false.toNat = 3*m+1+(2*(2*m+0)+1)+2 by simp; omega]
    refine step (i := .pop true 12 4 5) rfl rfl ?_
    refine step (i := .push true false 6) rfl rfl ?_
    exact join (double m 0 (false::r)) (restore _ 0 r)
  · rw [show Nat.bit true m = 2*m+1 by simp [Nat.bit],
      show 7*m+4+3*true.toNat = 3*m+1+(2*(2*m+1)+1)+3 by simp; omega]
    refine step (i := .pop true 12 4 5) rfl rfl ?_
    refine step (i := .push true false 8) rfl rfl ?_
    refine step (i := .push true true 6) rfl rfl ?_
    exact join (double m 1 (false::r)) (restore _ 0 r)

private theorem read (m : ℕ) (r : Bits) :
    ∃ c, Steps code ⟨3,[],m.bits.reverse ++ r,[]⟩ ⟨3,marks m,r,[]⟩ c ∧ c ≤ 11*m := by
  induction m using Nat.binaryRec' generalizing r with
  | zero => exact ⟨0,stop,le_rfl⟩
  | bit b m h ih =>
    obtain ⟨c,hc,hb⟩ := ih (b::r)
    rw [Nat.bits_append_bit m b h,List.reverse_cons,List.append_assoc,List.singleton_append]
    refine ⟨_,join hc (digit b m r),?_⟩
    cases b <;> simp [Nat.bit] at * <;> omega

private theorem output (m : ℕ) (acc : Bits) :
    execute code (2*m+3) ⟨12,marks m,[],acc⟩ =
      some (acc.reverse ++ (marks m ++ [false]),2*m+3) := by
  induction m generalizing acc with
  | zero =>
    change some ((false::acc).reverse,3) = _
    rw [List.reverse_cons]
    rfl
  | succ m ih =>
    have ht := step (p := code) (s := ⟨12,marks (m+1),[],acc⟩)
      (i := .pop false 14 13 13) rfl rfl
      (step (i := .emit true 12) rfl rfl stop)
    have hw := ht (ih (true::acc))
    rw [show 2*(m+1)+3 = 2*m+3+(0+1+1) by omega]
    simpa only [List.reverse_cons,List.append_assoc,List.singleton_append, marks,
      List.replicate_succ, List.cons_append] using hw

theorem linear (m : ℕ) :
    ∃ t, run code m.bits t = some (List.replicate m true ++ [false], t) ∧ t ≤ 15 * m + 5 := by
  have hg := gather m.bits []
  obtain ⟨c,hc,hb⟩ := read m []
  have hout := step (p := code) (s := ⟨3,marks m,[],[]⟩)
    (i := .pop true 12 4 5) rfl rfl stop
  have hr := hg (hc (hout (output m [])))
  have hs : m.size ≤ m := Nat.size_le.mpr Nat.lt_two_pow_self
  refine ⟨_,hr,?_⟩
  rw [Nat.size_eq_bits_len]
  omega

theorem execution (m : ℕ) :
    ∃ t, run code m.bits t = some (List.replicate m true ++ [false], t) ∧ t ≤ 32 * m + 16 := by
  obtain ⟨t,h,hb⟩ := linear m
  exact ⟨t,h,by omega⟩

end FlatnessBits.UnaryRows
