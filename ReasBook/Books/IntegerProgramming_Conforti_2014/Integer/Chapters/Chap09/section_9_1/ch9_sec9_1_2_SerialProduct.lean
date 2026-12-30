/-
Authors: Ziyu Wang, Zaiwen Wen
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: TropicalFatFish/ReasBook-integer-programming@d380aaa277a7a97379616d8bd2809e751c1052f4:ReasBook/Books/IntegerProgramming_Conforti_2014/README.md (Confirmed formalization attribution).
Attribution scope: project formalization contributors, confirmed by the submitter on 2026-11-04.
-/

/- Released under Apache 2.0 license as described in the file LICENSE. -/
import IntegerProgramming_Conforti_2014.Integer.Chapters.Chap09.section_9_1.ch9_sec9_1_2_ColumnLedger

/-! Serial execution of the shift and add multiplication used in (9.9).
The left stack initially contains a framed multiplier and a raw word.
Each pass stores both the partial sum and the unchanged right operand
above a delimiter. Only the final pass emits output. -/
namespace FlatnessBits.SerialProduct
open Binary ProgramChain
open ColumnSum (carry)

def code : Program :=
  [.pop false 0 4 1, .pop false 0 2 3, .push true false 0,
   .push true true 0, .push true false 5, .pop false 11 6 7,
   .push true false 8, .push true false 9, .push true false 10,
   .push true true 10, .push true true 5, .pop true 0 18 12,
   .pop true 0 13 14, .push false false 15, .push false true 15,
   .pop true 0 16 17, .push false false 11, .push false true 11,
   .pop true 21 19 20, .push true false 27, .push true false 31,
   .pop false 26 22 23, .pop false 0 24 24, .pop false 0 25 25,
   .emit false 21, .emit true 21, .halt,
   .pop false 11 35 36, .pop false 11 37 38, .pop false 11 39 40,
   .pop false 11 41 42, .pop false 11 43 44, .pop false 11 45 46,
   .pop false 11 47 48, .pop false 11 49 50, .pop false 0 53 55,
   .pop false 0 58 60, .pop false 0 61 62, .pop false 0 63 64,
   .pop false 0 61 62, .pop false 0 63 64, .pop false 0 67 69,
   .pop false 0 72 74, .pop false 0 77 79, .pop false 0 82 84,
   .pop false 0 85 88, .pop false 0 89 92, .pop false 0 85 88,
   .pop false 0 89 92, .pop false 0 94 95, .pop false 0 97 98,
   .push true true 27, .push true false 51, .push true false 52,
   .push true true 51, .push true false 54, .push true true 29,
   .push true false 56, .push true false 57, .push true true 56,
   .push true false 59, .push true true 52, .push true true 54,
   .push true true 57, .push true true 59, .push true true 28,
   .push true false 65, .push true false 66, .push true true 65,
   .push true false 68, .push true true 30, .push true false 70,
   .push true false 71, .push true true 70, .push true false 73,
   .push true true 31, .push true false 75, .push true false 76,
   .push true true 75, .push true true 78, .push true true 33,
   .push true false 80, .push true false 81, .push true true 80,
   .push true true 83, .push true true 76, .push true true 32,
   .push true true 86, .push true false 87, .push true true 81,
   .push true true 34, .push true true 90, .push true false 91,
   .push true false 86, .push true false 93, .push true true 87,
   .push true false 90, .push true false 96, .push true true 91]

def pairs : ℕ → ℤ → ℤ → Bits
  | 0,_,_ => []
  | n+1,x,y => low x :: low y :: pairs n (x/2) (y/2)

def trail : ℕ → ℤ → ℤ → Bits → Bits
  | 0,_,_,r => r
  | n+1,x,y,r => trail n (x/2) (y/2) (true::low y::low x::r)

theorem load (xs ys r : Bits) :
    Steps code ⟨0,frame xs ++ ys,r,[]⟩ ⟨4,ys,xs.reverse ++ r,[]⟩ (3*xs.length+1) := by
  induction xs generalizing r with
  | nil => exact step rfl rfl stop
  | cons b xs ih =>
    rw [List.length_cons,show 3*(xs.length+1)+1=3*xs.length+1+3 by omega,
      List.reverse_cons,List.append_assoc,List.singleton_append]
    cases b <;> exact step rfl rfl (step rfl rfl (step rfl rfl (ih _)))

theorem seed (w : ℕ) (y : ℤ) (r : Bits) :
    Steps code ⟨5,word w y,r,[]⟩ ⟨11,[],trail w 0 y r,[]⟩ (4*w+1) := by
  induction w generalizing y r with
  | zero => exact step rfl rfl stop
  | succ w ih =>
    rw [show 4*(w+1)+1=4*w+1+4 by omega,word,trail]
    cases low y <;> exact step rfl rfl (step rfl rfl (step rfl rfl (step rfl rfl (ih _ _))))

theorem back (w : ℕ) (x y : ℤ) (l r : Bits) :
    Steps code ⟨11,l,trail w x y r,[]⟩ ⟨11,pairs w x y ++ l,r,[]⟩ (5*w) := by
  induction w generalizing x y l r with
  | zero => exact stop
  | succ w ih =>
    rw [Nat.mul_succ,trail,pairs]
    refine join (ih (x/2) (y/2) l _) ?_
    cases low x <;> cases low y <;>
      exact step rfl rfl (step rfl rfl (step rfl rfl (step rfl rfl (step rfl rfl stop))))

theorem restored (w : ℕ) (x y : ℤ) (r : Bits) :
    Steps code ⟨11,[],trail w x y (false::r),[]⟩ ⟨18,pairs w x y,r,[]⟩ (5*w+1) := by
  have h := back w x y [] (false::r)
  rw [List.append_nil] at h
  exact join h (step rfl rfl stop)

def state (g p c : Bool) := 27+4*g.toNat+2*p.toNat+c.toNat

set_option maxHeartbeats 2400000 in
theorem column (g p c a b : Bool) (xs r : Bits) :
    Steps code ⟨state g p c,a::b::xs,r,[]⟩
      ⟨state g a (carry p (g && b) c),xs,true::b::(p ^^ (g && b) ^^ c)::r,[]⟩ 5 := by
  cases g <;> cases p <;> cases c <;> cases a <;> cases b <;>
    exact step rfl rfl (step rfl rfl (step rfl rfl (step rfl rfl (step rfl rfl stop))))

theorem pass (g p c : Bool) (w : ℕ) (x y : ℤ) (r : Bits) :
    Steps code ⟨state g p c,pairs w x y,r,[]⟩
      ⟨11,[],trail w (ColumnSum.value (some (g,p)) x y+ColumnSum.bit c) y r,[]⟩ (5*w+1) := by
  induction w generalizing p c x y r with
  | zero => cases g <;> cases p <;> cases c <;> exact step rfl rfl stop
  | succ w ih =>
    have hd := ColumnSum.digits (some (g,p)) x y c
    rw [show 5*(w+1)+1=5+(5*w+1) by omega,pairs,trail,hd.1,hd.2]
    exact join (column g p c (low x) (low y) _ _) (ih (low x) _ _ _ _)

end FlatnessBits.SerialProduct

namespace FlatnessBits.SerialProduct
open Binary ProgramChain

theorem prepare (w : ℕ) (y : ℤ) (r : Bits) :
    Steps code ⟨4,word w y,r,[]⟩ ⟨18,pairs w 0 y,r,[]⟩ (9*w+3) := by
  rw [show 9*w+3=(4*w+1+(5*w+1))+1 by omega]
  exact step rfl rfl (join (seed w y (false::r)) (restored w 0 y r))

theorem cycle (g : Bool) (w : ℕ) (x y : ℤ) (r : Bits) :
    Steps code ⟨18,pairs w x y,g::r,[]⟩
      ⟨18,pairs w (2*x+(if g then y else 0)) y,r,[]⟩ (10*w+4) := by
  have h := pass g false false w x y (false::r)
  simp only [ColumnSum.value,ColumnSum.bit,Bool.false_eq_true,↓reduceIte,add_zero] at h
  have q := join h (restored _ _ _ _)
  rw [show 10*w+4=(5*w+1+(5*w+1))+2 by omega]
  cases g <;> exact step rfl rfl (step rfl rfl q)

theorem drain (w : ℕ) (x y : ℤ) (acc : Bits) :
    execute code (3*w+2) ⟨21,pairs w x y,[],acc⟩ =
      some (acc.reverse ++ word w x,3*w+2) := by
  induction w generalizing x y acc with
  | zero => simp only [pairs,word,List.append_nil];rfl
  | succ w ih =>
    have h : Steps code ⟨21,pairs (w+1) x y,[],acc⟩
        ⟨21,pairs w (x/2) (y/2),[],low x::acc⟩ 3 := by
      rw [pairs]
      cases low x <;> cases low y <;> exact step rfl rfl (step rfl rfl (step rfl rfl stop))
    rw [show 3*(w+1)+2=3*w+2+3 by omega,word]
    simpa only [List.reverse_cons,List.append_assoc,List.singleton_append] using h (ih _ _ _)

theorem finish (w : ℕ) (x y : ℤ) :
    execute code (3*w+3) ⟨18,pairs w x y,[],[]⟩ = some (word w x,3*w+3) := by
  have h : Steps code ⟨18,pairs w x y,[],[]⟩ ⟨21,pairs w x y,[],[]⟩ 1 := step rfl rfl stop
  exact h (drain w x y [])

def unsigned : Bits → ℤ
  | [] => 0
  | b::xs => ColumnSum.bit b+2*unsigned xs

theorem scan (xs : Bits) (w : ℕ) (y : ℤ) (r : Bits) :
    Steps code ⟨18,pairs w 0 y,xs.reverse ++ r,[]⟩
      ⟨18,pairs w (unsigned xs*y) y,r,[]⟩ (xs.length*(10*w+4)) := by
  induction xs generalizing r with
  | nil => simp only [List.reverse_nil,List.nil_append,unsigned,zero_mul,List.length_nil];exact stop
  | cons b xs ih =>
    have e : unsigned (b::xs)*y = 2*(unsigned xs*y)+(if b then y else 0) := by
      cases b <;> simp [unsigned,ColumnSum.bit] <;> ring
    rw [List.reverse_cons,List.append_assoc,List.singleton_append,List.length_cons,Nat.succ_mul,e]
    exact join (ih (b::r)) (cycle b w _ _ r)

def ticks (k w : ℕ) := k*(10*w+7)+12*w+7

theorem execution (xs : Bits) (w : ℕ) (y : ℤ) :
    run code (frame xs ++ word w y) (ticks xs.length w) =
      some (word w (unsigned xs*y),ticks xs.length w) := by
  have h := join (load xs (word w y) []) (prepare w y _)
  have e := join h (scan xs w y [])
  rw [show ticks xs.length w=3*w+3+(3*xs.length+1+(9*w+3)+xs.length*(10*w+4)) by
    unfold ticks;ring]
  exact e (finish _ _ _)

theorem raw (xs ys : Bits) :
    run code (frame xs ++ ys) (ticks xs.length ys.length) =
      some (word ys.length (unsigned xs*decode ys),ticks xs.length ys.length) := by
  have h := execution xs ys.length (decode ys)
  rwa [ColumnLedger.reencode] at h

theorem residue (k : ℕ) (x : ℤ) : unsigned (word k x) = x % 2^k := by
  induction k generalizing x with
  | zero => simp [unsigned,word]
  | succ k ih =>
    rw [word,unsigned,ih]
    have h : ColumnSum.bit (low x)=x%2 := by
      by_cases e : x%2=1 <;> simp [ColumnSum.bit,low,e]; omega
    rw [h,pow_succ,mul_comm (2^k),Int.emod_def,Int.emod_def,Int.emod_def,
      Int.ediv_ediv_of_nonneg (by decide : (0:ℤ) ≤ 2)]
    ring

theorem words (w : ℕ) (x y : ℤ) :
    run code (frame (word w x) ++ word w y) (ticks w w) =
      some (word w (x*y),ticks w w) := by
  have h := execution (word w x) w y
  rw [word_length,residue,Int.emod_def,
    show (x-2^w*(x/2^w))*y=x*y+2^w*(-(x/2^w)*y) by ring,word_add_period] at h
  exact h

theorem deadline (xs ys : Bits) (fuel : ℕ) :
    let t := ticks xs.length ys.length
    run code (frame xs ++ ys) fuel =
      if t ≤ fuel then some (word ys.length (unsigned xs*decode ys),t) else none := by
  have he := raw xs ys
  dsimp only
  split
  · exact run_mono he (by assumption)
  · cases h : run code (frame xs ++ ys) fuel with
    | none => rfl
    | some z =>
      obtain rfl := run_unique h he
      have := (cost_bounds h).2.1
      omega

open Polynomial

noncomputable def solver : Solver := ⟨code,X*(10*X+7)+12*X+7⟩

theorem produces (w : ℕ) (x y : ℤ) :
    solver.Produces (frame (word w x) ++ word w y) (word w (x*y)) := by
  refine ⟨_,run_mono (words w x y) ?_⟩
  simp only [solver,eval_add,eval_mul,eval_X,eval_ofNat,ticks,List.length_append,word_length]
  gcongr <;> omega

end FlatnessBits.SerialProduct
