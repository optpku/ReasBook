/-
Authors: Ziyu Wang, Zaiwen Wen
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: TropicalFatFish/ReasBook-integer-programming@d380aaa277a7a97379616d8bd2809e751c1052f4:ReasBook/Books/IntegerProgramming_Conforti_2014/README.md (Confirmed formalization attribution).
Attribution scope: project formalization contributors, confirmed by the submitter on 2026-11-04.
-/

/- Released under Apache 2.0 license as described in the file LICENSE. -/
import IntegerProgramming_Conforti_2014.Integer.Chapters.Chap09.section_9_1.ch9_sec9_1_2_SerialProduct

/-! The input writer and product are both executed. No call from the host
occurs between the multiplier digits, and no lengths are read for fuel. -/
namespace FlatnessBits.SerialProduct
open Binary

theorem halts (xs ys : Bits) :
    TotalRun.Halts code (WireJoin.assemble xs ys).1 := by
  rw [WireJoin.assemble_eq,QueueOutput.assembled]
  exact ⟨_,_,_,raw xs ys⟩

def multiply (xs ys : Bits) : Bits × ℕ :=
  let a := WireJoin.assemble xs ys
  let b := TotalRun.run code a.1 (halts xs ys)
  (b.1,a.2+b.2)

def time (k w : ℕ) := (7*k+2*w+8)+ticks k w

theorem formula (xs ys : Bits) :
    multiply xs ys = (word ys.length (unsigned xs*decode ys),time xs.length ys.length) := by
  have hr : run code (WireJoin.assemble xs ys).1 (ticks xs.length ys.length) =
      some (word ys.length (unsigned xs*decode ys),ticks xs.length ys.length) := by
    rw [WireJoin.assemble_eq,QueueOutput.assembled]
    exact raw xs ys
  simp only [multiply,TotalRun.agrees (halts xs ys) hr]
  rw [WireJoin.assemble_eq,QueueOutput.assembled]
  rfl

theorem times_word (w : ℕ) (x y : ℤ) :
    multiply (word w x) (word w y) = (word w (x*y),time w w) := by
  have hr : run code (WireJoin.assemble (word w x) (word w y)).1 (ticks w w) =
      some (word w (x*y),ticks w w) := by
    rw [WireJoin.assemble_eq,QueueOutput.assembled]
    exact words w x y
  have he := TotalRun.agrees (halts (word w x) (word w y)) hr
  simp only [multiply,he]
  rw [WireJoin.assemble_eq,QueueOutput.assembled,word_length,word_length]
  rfl

theorem comparison (xs ys : Bits) :
    let a := multiply xs ys
    let b := ColumnFeed.multiply xs ys
    let k := xs.length
    let w := ys.length
    a.1 = b.1 ∧ a.2 = b.2+k*(7*w+8)+12*w+11 := by
  have h := (ColumnLedger.evidence xs ys).2.2
  simp only [formula,h,time,ticks,ColumnRows.time]
  refine ⟨?_,by ring⟩
  clear h
  induction xs with
  | nil =>
    have hc := clear_eq ys
    simp [unsigned,ColumnFeed.initial,hc]
  | cons b xs ih =>
    rw [ColumnFeed.next_digit]
    dsimp only
    rw [← ih]
    have he := ColumnSum.shift_word ys.length (unsigned xs*decode ys) (decode ys) b
    rw [ColumnLedger.reencode] at he
    rw [he]
    have hval : unsigned (b::xs)*decode ys =
        2*(unsigned xs*decode ys)+(if b then decode ys else 0) := by
      cases b <;> simp [unsigned,ColumnSum.bit] <;> ring
    rw [hval]
where
  clear_eq (ys : Bits) : ColumnSum.clear ys = (word ys.length 0,2*ys.length+2) := by
    have he := ColumnSum.clear_word ys.length (decode ys)
    rwa [ColumnLedger.reencode] at he

end FlatnessBits.SerialProduct
