/-
Authors: Ziyu Wang, Zaiwen Wen
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: TropicalFatFish/ReasBook-integer-programming@d380aaa277a7a97379616d8bd2809e751c1052f4:ReasBook/Books/IntegerProgramming_Conforti_2014/README.md (Confirmed formalization attribution).
Attribution scope: project formalization contributors, confirmed by the submitter on 2026-11-04.
-/

/- Released under Apache 2.0 license as described in the file LICENSE. -/
import IntegerProgramming_Conforti_2014.Integer.Chapters.Chap09.section_9_1.ch9_sec9_1_2_SharedMarkerSearch

/-! Fixed-width arithmetic for (9.9), with both operands on stacks.
PC 0 reads the multiplier digit from the right stack. PC 1 starts
ordinary addition. Each column consumes two bits and emits one.
The carry, previous left digit and multiplier digit live in the PC. -/
namespace FlatnessBits.ColumnSum
open Binary ProgramChain

def code : Program :=
  [.pop true 11 3 7, .pop false 11 12 13, .pop false 11 14 15,
   .pop false 11 16 17, .pop false 11 18 19, .pop false 11 20 21,
   .pop false 11 22 23, .pop false 11 24 25, .pop false 11 26 27,
   .pop false 11 28 29, .pop false 11 30 31, .halt,
   .pop true 11 32 33, .pop true 11 33 34, .pop true 11 33 34,
   .pop true 11 34 35, .pop true 11 36 36, .pop true 11 37 37,
   .pop true 11 38 38, .pop true 11 39 39, .pop true 11 38 38,
   .pop true 11 39 39, .pop true 11 40 40, .pop true 11 41 41,
   .pop true 11 42 43, .pop true 11 44 45, .pop true 11 43 46,
   .pop true 11 45 47, .pop true 11 43 46, .pop true 11 45 47,
   .pop true 11 46 48, .pop true 11 47 49, .emit false 1,
   .emit true 1, .emit false 2, .emit true 2,
   .emit false 3, .emit false 5, .emit true 3,
   .emit true 5, .emit false 4, .emit false 6,
   .emit false 7, .emit true 7, .emit false 9,
   .emit true 9, .emit false 8, .emit false 10,
   .emit true 8, .emit true 10, .pop false 11 51 51,
   .emit false 50]

def clearPC : ℕ := 50

abbrev Mode := Option (Bool × Bool)

def start : Mode → ℕ
  | none => 1
  | some (false,false) => 3
  | some (false,true) => 5
  | some (true,false) => 7
  | some (true,true) => 9

def pc (m : Mode) (c : Bool) := start m + c.toNat

def advanceMode (m : Mode) (a : Bool) : Mode := m.map fun q ↦ (q.1,a)

def first (m : Mode) (a : Bool) := match m with
  | none => a
  | some (_,p) => p

def second (m : Mode) (b : Bool) := match m with
  | none => b
  | some (g,_) => g && b

def carry (a b c : Bool) := (a && b) || (c && (a || b))

def bit (b : Bool) : ℤ := if b then 1 else 0

def value (m : Mode) (x y : ℤ) : ℤ := match m with
  | none => x+y
  | some (g,p) => 2*x+bit p+(if g then y else 0)

set_option maxHeartbeats 1600000 in
theorem column (m : Mode) (a b c : Bool) (xs ys acc : Bits) :
    Steps code ⟨pc m c,a::xs,b::ys,acc⟩
      ⟨pc (advanceMode m a) (carry (first m a) (second m b) c),xs,ys,
        (first m a ^^ second m b ^^ c)::acc⟩ 3 := by
  rcases m with _ | ⟨_|_,_|_⟩ <;> cases a <;> cases b <;> cases c <;>
    exact step rfl rfl (step rfl rfl (step rfl rfl stop))

theorem digits (m : Mode) (x y : ℤ) (c : Bool) :
    let a := first m (low x)
    let b := second m (low y)
    low (value m x y + bit c) = (a ^^ b ^^ c) ∧
      (value m x y + bit c)/2 =
        value (advanceMode m (low x)) (x/2) (y/2) + bit (carry a b c) := by
  rcases m with _ | ⟨_|_,_|_⟩ <;> cases c <;>
    by_cases hx : x%2 = 1 <;> by_cases hy : y%2 = 1 <;>
    simp [value, first, second, advanceMode, bit, carry, low, hx, hy] <;> omega

theorem loop (m : Mode) (w : ℕ) (x y : ℤ) (c : Bool) (acc : Bits) :
    execute code (3*w+2) ⟨pc m c,word w x,word w y,acc⟩ =
      some (acc.reverse ++ word w (value m x y + bit c),3*w+2) := by
  induction w generalizing m x y c acc with
  | zero =>
    simp only [word, List.append_nil]
    rcases m with _ | ⟨_|_,_|_⟩ <;> cases c <;> rfl
  | succ w ih =>
    rw [show 3*(w+1)+2=3*w+2+3 by omega,word,word,word,(digits m x y c).1,(digits m x y c).2]
    apply column
    simpa only [List.reverse_cons,List.append_assoc,List.singleton_append] using
      ih (advanceMode m (low x)) (x/2) (y/2) (carry (first m (low x)) (second m (low y)) c)
        ((first m (low x) ^^ second m (low y) ^^ c)::acc)

theorem clears (xs acc : Bits) :
    execute code (2*xs.length+2) ⟨clearPC,xs,[],acc⟩ =
      some (acc.reverse ++ word xs.length 0,2*xs.length+2) := by
  induction xs generalizing acc with
  | nil => simp only [List.length_nil,word,List.append_nil];rfl
  | cons a xs ih =>
    have h : Steps code ⟨clearPC,a::xs,[],acc⟩ ⟨clearPC,xs,[],false::acc⟩ 2 :=
      step rfl (by cases a <;> rfl) (step rfl rfl stop)
    rw [List.length_cons,show 2*(xs.length+1)+2=2*xs.length+2+2 by omega]
    simpa [word,low] using h (ih (false::acc))

theorem enters (g : Bool) (xs ys : Bits) :
    Steps code ⟨0,xs,g::ys,[]⟩ ⟨pc (some (g,false)) false,xs,ys,[]⟩ 1 := by
  cases g <;> exact step rfl rfl stop

theorem terminates {s t : Config} {n : ℕ} (h : Steps code s t n)
    (ht : TotalRun.Terminates code t) : TotalRun.Terminates code s := by
  obtain ⟨f,hf⟩ := ht
  cases he : execute code f t with
  | none => simp [he] at hf
  | some z =>
    obtain ⟨bs,k⟩ := z
    exact ⟨f+n,by rw [h he];rfl⟩

theorem halts (xs ys : Bits) (m : Mode) (c : Bool) (acc : Bits) :
    TotalRun.Terminates code ⟨pc m c,xs,ys,acc⟩ := by
  induction xs generalizing ys m c acc with
  | nil =>
    refine ⟨2,?_⟩
    rcases m with _ | ⟨_|_,_|_⟩ <;> cases c <;> rfl
  | cons a xs ih =>
    cases ys with
    | nil =>
      refine ⟨3,?_⟩
      rcases m with _ | ⟨_|_,_|_⟩ <;> cases c <;> cases a <;> rfl
    | cons b ys => exact terminates (column m a b c xs ys acc) (ih _ _ _ _)

def clear (xs : Bits) := TotalRun.follow code ⟨clearPC,xs,[],[]⟩
  ⟨_,by rw [clears];rfl⟩
def plus (xs ys : Bits) := TotalRun.follow code ⟨1,xs,ys,[]⟩ (halts xs ys none false [])
def shiftAdd (xs : Bits) (g : Bool) (ys : Bits) := TotalRun.follow code ⟨0,xs,g::ys,[]⟩
  (terminates (enters g xs ys) (halts _ _ _ _ _))

theorem clear_word (w : ℕ) (y : ℤ) :
    clear (word w y) = (word w 0,2*w+2) := by
  unfold clear
  apply TotalRun.simulation
  simpa only [word_length,List.reverse_nil,List.nil_append] using clears (word w y) []

theorem plus_word (w : ℕ) (x y : ℤ) :
    plus (word w x) (word w y) = (word w (x+y),3*w+2) := by
  unfold plus
  apply TotalRun.simulation
  simpa [bit,value] using loop none w x y false []

theorem shift_run (w : ℕ) (x y : ℤ) (g : Bool) :
    execute code (3*w+3) ⟨0,word w x,g::word w y,[]⟩ =
      some (word w (2*x+(if g then y else 0)),3*w+3) := by
  apply enters
  simpa [bit,value] using loop (some (g,false)) w x y false []

theorem shift_word (w : ℕ) (x y : ℤ) (g : Bool) :
    shiftAdd (word w x) g (word w y) = (word w (2*x+(if g then y else 0)),3*w+3) :=
  TotalRun.simulation _ (shift_run w x y g)

end FlatnessBits.ColumnSum
