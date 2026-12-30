/-
Authors: Ziyu Wang, Zaiwen Wen
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: TropicalFatFish/ReasBook-integer-programming@d380aaa277a7a97379616d8bd2809e751c1052f4:ReasBook/Books/IntegerProgramming_Conforti_2014/README.md (Confirmed formalization attribution).
Attribution scope: project formalization contributors, confirmed by the submitter on 2026-11-04.
-/

/- Released under Apache 2.0 license as described in the file LICENSE. -/
import IntegerProgramming_Conforti_2014.Integer.Chapters.Chap09.section_9_1.ch9_sec9_1_2_BitRoutine

/-! Increment the two little-endian fields in a system header. The
dimension is read from the input, so the program is uniform in it. -/
namespace FlatnessBits.GraphHeader
open Binary Polynomial FramePair
open ProgramChain (Steps step stop)

/-- Carry until the first zero, then copy. End of input with a carry
writes a fresh leading one. -/
def code : Program :=
  [.pop false 1 2 3, .emit true 7, .emit true 4, .emit false 0,
   .pop false 7 5 6, .emit false 4, .emit true 4, .halt]

def succBits : BitRoutine :=
  ⟨code,fun l ↦ 2*l+3,⟨2*X+3,fun l ↦ by simp⟩⟩

private theorem copy (xs acc : Bits) :
    execute code (2*xs.length+2) ⟨4,xs,[],acc⟩ =
      some (acc.reverse ++ xs,2*xs.length+2) := by
  induction xs generalizing acc with
  | nil =>
    rw [List.append_nil]
    rfl
  | cons b xs ih =>
    have hs : Steps code ⟨4,b::xs,[],acc⟩ ⟨4,xs,[],b::acc⟩ 2 := by
      refine step (i := .pop false 7 5 6) rfl rfl ?_
      cases b
      · exact step (i := .emit false 4) rfl rfl stop
      · exact step (i := .emit true 4) rfl rfl stop
    rw [List.length_cons,show 2*(xs.length+1)+2 = 2*xs.length+2+2 by omega]
    simpa only [List.reverse_cons,List.append_assoc,List.singleton_append] using hs (ih _)

private theorem carry (m : ℕ) (acc : Bits) :
    ∃ t, execute code t ⟨0,m.bits,[],acc⟩ = some (acc.reverse ++ (m+1).bits,t) ∧
      t ≤ 2*m.bits.length+3 := by
  induction m using Nat.binaryRec' generalizing acc with
  | zero =>
    refine ⟨3,?_,le_rfl⟩
    rw [Nat.one_bits,← List.reverse_cons]
    rfl
  | bit b m h ih =>
    rw [Nat.bits_append_bit _ _ h,List.length_cons]
    cases b
    · rw [show Nat.bit false m + 1 = 2*m+1 by simp [Nat.bit],Nat.bit1_bits]
      have hs : Steps code ⟨0,false::m.bits,[],acc⟩ ⟨4,m.bits,[],true::acc⟩ 2 :=
        step (i := .pop false 1 2 3) rfl rfl (step (i := .emit true 4) rfl rfl stop)
      have he := hs (copy m.bits _)
      rw [List.reverse_cons,List.append_assoc,List.singleton_append] at he
      exact ⟨_,he,by omega⟩
    · rw [show Nat.bit true m + 1 = 2*(m+1) by simp [Nat.bit]; omega,
        Nat.bit0_bits _ (by omega)]
      have hs : Steps code ⟨0,true::m.bits,[],acc⟩ ⟨0,m.bits,[],false::acc⟩ 2 :=
        step (i := .pop false 1 2 3) rfl rfl (step (i := .emit false 0) rfl rfl stop)
      obtain ⟨t,ht,hb⟩ := ih (false::acc)
      rw [List.reverse_cons,List.append_assoc,List.singleton_append] at ht
      exact ⟨_,hs ht,by omega⟩

theorem succ_spec (m : ℕ) : succBits.Emits m.bits (m+1).bits := by
  obtain ⟨t,ht,hb⟩ := carry m []
  exact ⟨t,run_mono (p := code) (x := m.bits) ht hb⟩

def inc := BitRoutine.head true succBits

theorem inc_spec (m : ℕ) (tail : Bits) :
    inc.Emits (natural m ++ tail) (natural (m+1) ++ tail) := by
  rw [natural_frame,natural_frame]
  exact BitRoutine.first true tail (succ_spec m)

def routine (_n : ℕ) : BitRoutine := inc.seq (inc.seq inc.tail)

theorem emits (n m : ℕ) (tail : Bits) :
    (routine n).Emits (natural m ++ natural n ++ tail)
      (natural (m+2) ++ natural (n+1) ++ tail) := by
  rw [List.append_assoc,List.append_assoc]
  refine BitRoutine.chain (inc_spec m _) (BitRoutine.chain (inc_spec (m+1) _) ?_)
  rw [natural_frame (m+2)]
  exact BitRoutine.second _ (inc_spec n tail)

end FlatnessBits.GraphHeader
