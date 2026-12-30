/-
Authors: Ziyu Wang, Zaiwen Wen
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: TropicalFatFish/ReasBook-integer-programming@d380aaa277a7a97379616d8bd2809e751c1052f4:ReasBook/Books/IntegerProgramming_Conforti_2014/README.md (Confirmed formalization attribution).
Attribution scope: project formalization contributors, confirmed by the submitter on 2026-11-04.
-/

/- Released under Apache 2.0 license as described in the file LICENSE. -/
import IntegerProgramming_Conforti_2014.Integer.Chapters.Chap09.section_9_1.ch9_sec9_1_2_ColumnSearch

/-! Machine-call evidence for the fixed-width product. The last two
indices count calls and the total number of bits present in their two
input stacks. These sizes do not claim to measure host instructions. -/
namespace FlatnessBits.ColumnLedger
open Binary ColumnSum ColumnFeed

theorem reencode (xs : Bits) : word xs.length (decode xs) = xs := by
  induction xs with
  | nil => rfl
  | cons b xs ih =>
    cases xs with
    | nil => cases b <;> rfl
    | cons d ds =>
      rw [List.length_cons,decode]
      simp only [List.isEmpty_cons,Bool.false_eq_true,↓reduceIte]
      cases b <;> simp only [word,low,↓reduceIte,Bool.false_eq_true]
      all_goals
        apply List.cons.injEq _ _ _ _ |>.mpr
        constructor
        · simp
        · rw [show (_ + 2*decode (d::ds))/2 = decode (d::ds) by omega]
          exact ih

/-- An exact execution of the product recursion. A nonempty step
retains the prepared right stack while evaluating the smaller product.
All operand lengths in the last index are taken from the actual stacks. -/
inductive Record : Bits → Bits → Bits → ℕ → ℕ → ℕ → Prop
  | seed {y z : Bits} {t c : ℕ}
      (rd : trace reader 3 ⟨0,[],y,[]⟩ = some (⟨3,[],y,[]⟩,t))
      (wr : execute code c ⟨clearPC,y,[],[]⟩ = some (z,c)) :
      Record [] y z (t+c) 2 (y.length+y.length)
  | digit {b : Bool} {xs y a z : Bits} {t u c count size : ℕ}
      (rd : trace reader 3 ⟨0,b::xs,y,[]⟩ = some (⟨4,xs,b::y,[]⟩,t))
      (sub : Record xs y a u count size)
      (wr : execute code c ⟨0,a,b::y,[]⟩ = some (z,c)) :
      Record (b::xs) y z (t+u+c) (count+2)
        ((b::xs).length+y.length+size+(a.length+(b::y).length))

def volume : ℕ → ℕ → ℕ
  | 0,w => w+w
  | k+1,w => k+1+w+volume k w+(w+(w+1))

theorem volume_eq (k w : ℕ) :
    2*volume k w = k*(k+1)+2*k*(3*w+1)+4*w := by
  induction k with
  | zero => simp [volume];ring
  | succ k ih => rw [volume];nlinarith

theorem shift_raw (a y : Bits) (g : Bool) (h : a.length = y.length) :
    let z := shiftAdd a g y
    execute code z.2 ⟨0,a,g::y,[]⟩ = some z ∧ z.1.length = y.length ∧ z.2 = 3*y.length+3 := by
  have ha := reencode a
  rw [h] at ha
  have he := shift_run y.length (decode a) (decode y) g
  have ht := shift_word y.length (decode a) (decode y) g
  rw [ha,reencode] at he ht
  simp only [ht,he,word_length,and_self]

theorem evidence (x y : Bits) :
    let a := ColumnFeed.multiply x y
    Record x y a.1 a.2 (2*x.length+2) (volume x.length y.length) ∧
      a.1.length = y.length ∧ a.2 = ColumnRows.time x.length y.length := by
  induction x with
  | nil =>
    have he := clears y []
    have hc := TotalRun.simulation (p:=code) (s:=⟨clearPC,y,[],[]⟩)
      (show TotalRun.Terminates code _ from ⟨_,by rw [he];rfl⟩) he
    change clear y = _ at hc
    simp only [initial,hc,List.reverse_nil,List.nil_append,List.length_nil,volume,word_length]
    refine ⟨Record.seed rfl he, True.intro, ?_⟩
    unfold ColumnRows.time
    omega
  | cons b xs ih =>
    obtain ⟨hr,hl,ht⟩ := ih
    obtain ⟨he,hw,hc⟩ := shift_raw (ColumnFeed.multiply xs y).1 y b hl
    simp only [next_digit,List.length_cons,volume]
    have rd : trace reader 3 ⟨0,b::xs,y,[]⟩ = some (⟨4,xs,b::y,[]⟩,3) := by cases b <;> rfl
    have recd := Record.digit rd hr he
    simp only [List.length_cons,hl] at recd
    rw [show 2*(xs.length+1)+2=2*xs.length+2+2 by omega]
    refine ⟨recd,hw,?_⟩
    rw [ht,hc]
    unfold ColumnRows.time
    ring

theorem equal_width (w : ℕ) (x y : ℤ) :
    let t := ColumnRows.time w w
    Record (word w x) (word w y) (word w (x*y)) t (2*w+2) (volume w w) ∧
      volume w w ≤ 2*t := by
  have h := (evidence (word w x) (word w y)).1
  simp only [ColumnRows.times_word,word_length] at h
  refine ⟨h,?_⟩
  unfold ColumnRows.time
  nlinarith [volume_eq w w]

end FlatnessBits.ColumnLedger

namespace FlatnessBits.ColumnLedger
open Binary ColumnSum ColumnFeed

/-- Any recorded run uses the exact time and operand volume.
No correctness or width assumption on the argument stacks is needed. -/
theorem unique {xs ys z : Bits} {t calls size : ℕ}
    (h : Record xs ys z t calls size) :
    (z,t) = ColumnFeed.multiply xs ys ∧ calls = 2*xs.length+2 ∧
      size = volume xs.length ys.length := by
  induction h with
  | @seed y z t c rd wr =>
    have ht : t = 2 := (Prod.mk.inj (Option.some.inj
      (rd.symm.trans (show trace reader 3 ⟨0,[],y,[]⟩ = some (⟨3,[],y,[]⟩,2) from rfl)))).2
    have hc : clear y = (z,c) := TotalRun.simulation _ wr
    rw [initial,hc,ht]
    exact ⟨rfl,rfl,rfl⟩
  | @digit b xs y a z t u c calls size rd sub wr ih =>
    have rd' : trace reader 3 ⟨0,b::xs,y,[]⟩ = some (⟨4,xs,b::y,[]⟩,3) := by cases b <;> rfl
    have ht := (Prod.mk.inj (Option.some.inj (rd.symm.trans rd'))).2
    have hc : shiftAdd a b y = (z,c) := TotalRun.simulation _ wr
    have hl := (evidence xs y).2.1
    rw [← ih.1] at hl
    change a.length = y.length at hl
    simp only [next_digit,← ih.1,hc,ht,List.length_cons,ih.2.1,ih.2.2,hl,volume]
    exact ⟨True.intro,rfl,True.intro⟩

end FlatnessBits.ColumnLedger
