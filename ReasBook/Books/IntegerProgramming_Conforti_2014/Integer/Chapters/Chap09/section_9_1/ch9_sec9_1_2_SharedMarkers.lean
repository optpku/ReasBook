/-
Authors: Ziyu Wang, Zaiwen Wen
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: TropicalFatFish/ReasBook-integer-programming@d380aaa277a7a97379616d8bd2809e751c1052f4:ReasBook/Books/IntegerProgramming_Conforti_2014/README.md (Confirmed formalization attribution).
Attribution scope: project formalization contributors, confirmed by the submitter on 2026-11-04.
-/

/- Released under Apache 2.0 license as described in the file LICENSE. -/
import IntegerProgramming_Conforti_2014.Integer.Chapters.Chap09.section_9_1.ch9_sec9_1_2_RawSearch

/-! Read every signed field with the same workspace. The right stack
contains one true marker per digit already emitted in the current field,
followed by one false marker per unused slot. A sentinel protects the
unread left suffix while the machine moves markers. -/
namespace FlatnessBits.SharedMarkers
open ProgramChain Binary
open CompactSigned (State pc bit start signed)

def code : Program :=
  [.pop false 51 1 2, .push true false 0,
   .pop false 3 4 5, .halt,
   .pop false 51 7 9, .pop false 51 7 16, .pop false 51 8 23,
   .push false true 30, .push false true 31,
   .push false true 10, .pop true 51 12 11, .push false false 10,
   .pop false 51 13 14, .push true true 12, .push true true 15, .pop false 51 45 46,
   .push false true 17, .pop true 51 19 18, .push false false 17,
   .pop false 51 20 21, .push true true 19, .push true true 22, .pop false 51 47 48,
   .push false true 24, .pop true 51 26 25, .push false false 24,
   .pop false 51 27 28, .push true true 26, .push true true 29, .pop false 51 48 49,
   .pop true 50 43 34, .pop true 50 44 35, .emit false 34, .emit true 35,
   .push false false 30, .push false false 31, .pop false 51 37 2, .push true false 36,
   .emit false 4, .emit true 4, .emit false 5, .emit true 6, .emit false 6,
   .emit true 32, .emit true 33, .emit true 38, .emit true 39, .emit true 40,
   .emit true 41, .emit true 42, .emit false 36]

def zeros (n : ℕ) : Bits := List.replicate n false
def ones (n : ℕ) : Bits := List.replicate n true
def hold (i : ℕ) (xs : Bits) := zeros i ++ (true :: xs)
def bank (u f : ℕ) := ones u ++ zeros f

theorem load (w j : ℕ) (xs : Bits) :
    Steps code ⟨0,hold w xs,zeros j,[]⟩ ⟨2,xs,zeros (w+j),[]⟩ (2*w+1) := by
  induction w generalizing j with
  | zero =>
    rw [Nat.zero_add]
    exact step rfl rfl stop
  | succ w ih =>
    rw [show 2*(w+1)+1=2*w+1+2 by omega,show w+1+j=w+(j+1) by omega]
    exact step rfl rfl (step rfl rfl (ih (j+1)))

def mode : State → ℕ
  | .copy => 9
  | .waitOne => 16
  | .invert => 23

theorem expose (m : State) (u i f : ℕ) (xs acc : Bits) :
    Steps code ⟨mode m+1,hold i xs,bank u (f+1),acc⟩
      ⟨mode m+3,hold (u+i) xs,zeros f,acc⟩ (2*u+1) := by
  induction u generalizing i with
  | zero =>
    rw [Nat.zero_add]
    cases m <;> exact step rfl rfl stop
  | succ u ih =>
    rw [show 2*(u+1)+1=2*u+1+2 by omega,show u+1+i=u+(i+1) by omega]
    specialize ih (i+1)
    cases m <;> exact step rfl rfl (step rfl rfl ih)

theorem cover (m : State) (i u f : ℕ) (xs acc : Bits) :
    Steps code ⟨mode m+3,hold i xs,bank u f,acc⟩
      ⟨mode m+6,xs,bank (i+u+1) f,acc⟩ (2*i+2) := by
  induction i generalizing u with
  | zero =>
    rw [Nat.zero_add]
    cases m <;> exact step rfl rfl (step rfl rfl stop)
  | succ i ih =>
    rw [show 2*(i+1)+2=2*i+2+2 by omega,show i+1+u=i+(u+1) by omega]
    specialize ih (u+1)
    cases m <;> exact step rfl rfl (step rfl rfl ih)

theorem digit (m : State) (b : Bool) (u f : ℕ) (xs acc : Bits) :
    Steps code ⟨pc m+3,true :: b :: xs,bank u (f+1),acc⟩
      ⟨pc (CompactSigned.step m b)+3,xs,bank (u+1) f,bit m b :: true :: acc⟩ (4*u+8) := by
  have a : Steps code ⟨pc m+3,true :: b :: xs,bank u (f+1),acc⟩
      ⟨mode m+1,hold 0 (b :: xs),bank u (f+1),acc⟩ 2 := by
    cases m <;> exact step rfl rfl (step rfl rfl stop)
  have d : Steps code ⟨mode m+6,b :: xs,bank (u+1) f,acc⟩
      ⟨pc (CompactSigned.step m b)+3,xs,bank (u+1) f,bit m b :: true :: acc⟩ 3 := by
    cases m <;> cases b <;> exact step rfl rfl (step rfl rfl (step rfl rfl stop))
  rw [show 4*u+8=2+((2*u+1)+((2*u+2)+3)) by omega]
  exact join a (join (expose m u 0 f _ _) (join (cover m u 0 f _ _) d))

theorem reset (i j : ℕ) (xs acc : Bits) :
    Steps code ⟨36,hold i xs,zeros j,acc⟩ ⟨2,xs,zeros (i+j),acc⟩ (2*i+1) := by
  induction i generalizing j with
  | zero => rw [Nat.zero_add];exact step rfl rfl stop
  | succ i ih =>
    rw [show 2*(i+1)+1=2*i+1+2 by omega,show i+1+j=i+(j+1) by omega]
    exact step rfl rfl (step rfl rfl (ih (j+1)))

def padPC (m : State) : ℕ := if bit m false then 31 else 30

theorem unused (m : State) (f i : ℕ) (xs acc : Bits) :
    Steps code ⟨padPC m,hold i xs,zeros f,acc⟩
      ⟨36,hold (f+i) xs,[],(frame (word f (signed m 0))).reverse ++ acc⟩ (4*f+2) := by
  induction f generalizing i acc with
  | zero =>
    rw [Nat.zero_add]
    cases m <;> exact step rfl rfl (step rfl rfl stop)
  | succ f ih =>
    rw [show 4*(f+1)+2=4*f+2+4 by omega,show f+1+i=f+(i+1) by omega,
      word,frame,List.reverse_cons,List.reverse_cons,List.append_assoc,List.append_assoc,List.singleton_append,List.singleton_append]
    specialize ih (i+1) (bit m false :: true :: acc)
    cases m <;> exact step rfl rfl (step rfl rfl (step rfl rfl (step rfl rfl ih)))

theorem spent (m : State) (u i f : ℕ) (xs acc : Bits) :
    Steps code ⟨padPC m,hold i xs,bank u f,acc⟩
      ⟨padPC m,hold (u+i) xs,zeros f,acc⟩ (2*u) := by
  induction u generalizing i with
  | zero => rw [Nat.zero_add];exact stop
  | succ u ih =>
    rw [show 2*(u+1)=2*u+2 by omega,show u+1+i=u+(i+1) by omega]
    specialize ih (i+1)
    cases m <;> exact step rfl rfl (step rfl rfl ih)

theorem finish (m : State) (u f : ℕ) (xs acc : Bits) :
    Steps code ⟨pc m+3,false :: xs,bank u f,acc⟩
      ⟨2,xs,zeros (u+f),(frame (word f (signed m 0))).reverse ++ acc⟩ (4*u+6*f+5) := by
  have a : Steps code ⟨pc m+3,false :: xs,bank u f,acc⟩
      ⟨padPC m,hold 0 xs,bank u f,acc⟩ 2 := by
    cases m <;> exact step rfl rfl (step rfl rfl stop)
  rw [show 4*u+6*f+5=2+(2*u+((4*f+2)+(2*(f+u)+1))) by omega,Nat.add_comm u f]
  exact join a (join (spent m u 0 f _ _) (join (unused m f u _ _) (reset (f+u) 0 _ _)))

def ticks (u f d : ℕ) := 2*d^2+4*u*d+4*d+4*u+6*f+5

theorem loop (bs xs acc : Bits) (m : State) (u f : ℕ) (h : bs.length ≤ f) :
    Steps code ⟨pc m+3,frame bs ++ xs,bank u f,acc⟩
      ⟨2,xs,zeros (u+f),(frame (word f (signed m (bs.foldr Nat.bit 0)))).reverse ++ acc⟩
      (ticks u f bs.length) := by
  induction bs generalizing m u f acc with
  | nil =>
    simpa [ticks,frame] using finish m u f xs acc
  | cons b bs ih =>
    cases f with
    | zero => simp at h
    | succ f =>
      have law (a : ℕ) : low (signed m (Nat.bit b a)) = bit m b ∧
          signed m (Nat.bit b a) / 2 = signed (CompactSigned.step m b) a := by
        cases m <;> cases b <;> simp [signed,Nat.bit,CompactSigned.step,bit,low] <;> omega
      rw [List.length_cons,List.foldr_cons,word,(law _).1,(law _).2,frame,frame,List.reverse_cons,List.reverse_cons,List.append_assoc,List.singleton_append,
        List.append_assoc,List.singleton_append,show u+(f+1)=u+1+f by omega,
        show ticks u (f+1) (bs.length+1)=4*u+8+ticks (u+1) f bs.length by unfold ticks;ring]
      exact join (digit m b u f _ _) (ih _ _ _ _ (Nat.le_of_succ_le_succ h))

def fieldCost (w : ℕ) (z : ℤ) := 2*z.natAbs.size^2+4*z.natAbs.size+6*w+6

theorem field (z : ℤ) (xs acc : Bits) (w : ℕ) (h : z.natAbs.size ≤ w) :
    Steps code ⟨2,integer z ++ xs,zeros w,acc⟩
      ⟨2,xs,zeros w,(frame (word w z)).reverse ++ acc⟩ (fieldCost w z) := by
  let b := decide (z < 0)
  have hz : signed (start b) (z.natAbs.bits.foldr Nat.bit 0) = z := by
    have e (n : ℕ) : n.bits.foldr Nat.bit 0 = n := by
      induction n using Nat.binaryRec' with
      | zero => rfl
      | bit a n ha ih => rw [Nat.bits_append_bit n a ha,List.foldr_cons,ih]
    rw [e]
    unfold start b
    split <;> simp_all only [signed,decide_eq_true_eq,not_lt] <;> omega
  have hh : z.natAbs.bits.length ≤ w := by rwa [Nat.size_eq_bits_len]
  have he := loop z.natAbs.bits xs acc (start b) 0 w hh
  rw [hz,Nat.zero_add,Nat.size_eq_bits_len] at he
  rw [integer,FramePair.natural_frame,List.cons_append,
    show fieldCost w z=ticks 0 w z.natAbs.size+1 by unfold ticks fieldCost;ring]
  change Steps code ⟨2,b :: _,_,_⟩ _ _
  unfold b at he ⊢
  cases hb : decide (z < 0) <;> rw [hb] at he <;> exact step rfl rfl he

def input (zs : List ℤ) := zs.flatMap integer
def output (w : ℕ) (zs : List ℤ) := zs.flatMap (frame ∘ word w)

def charge (w : ℕ) : List ℤ → ℕ
  | [] => 0
  | z::zs => fieldCost w z + charge w zs

theorem length (z : ℤ) (zs : List ℤ) :
    (input (z::zs)).length = 2*z.natAbs.size+2+(input zs).length := by
  simp only [input,List.flatMap_cons,integer,List.length_append,List.length_cons,natural_length]

theorem batch (w : ℕ) (zs : List ℤ) (tail acc : Bits) (h : (input zs).length ≤ w) :
    Steps code ⟨2,input zs ++ tail,zeros w,acc⟩
      ⟨2,tail,zeros w,(output w zs).reverse ++ acc⟩ (charge w zs) := by
  induction zs generalizing acc with
  | nil => exact stop
  | cons z zs ih =>
    rw [length] at h
    rw [charge,show input (z::zs) = integer z ++ input zs from rfl,List.append_assoc,
      show output w (z::zs) = frame (word w z) ++ output w zs from rfl,List.reverse_append,List.append_assoc]
    exact join (field z _ _ w (by omega)) (ih _ (by omega))

def time (w : ℕ) (zs : List ℤ) := 2*w+1+charge w zs+2

theorem execution (w : ℕ) (zs : List ℤ) (h : (input zs).length ≤ w) :
    run code (hold w (input zs)) (time w zs) = some (output w zs,time w zs) := by
  have a := load w 0 (input zs)
  have b := batch w zs [] [] h
  rw [List.append_nil,List.append_nil] at b
  have e : execute code 2 ⟨2,[],zeros w,(output w zs).reverse⟩ = some (output w zs,2) := by
    change some ((output w zs).reverse.reverse,2) = _
    rw [List.reverse_reverse]
  rw [time,Nat.add_comm _ 2]
  exact (join a b) e

theorem bound (w : ℕ) (zs : List ℤ) (h : (input zs).length ≤ w) :
    charge w zs ≤ (5*w+5)*(input zs).length := by
  induction zs with
  | nil => exact Nat.zero_le _
  | cons z zs ih =>
    rw [length] at h
    rw [charge,length,Nat.mul_add (5*w+5)]
    refine Nat.add_le_add ?_ (ih (by omega))
    have hs : z.natAbs.size^2 ≤ w*z.natAbs.size := by
      rw [sq];exact Nat.mul_le_mul_right _ (by omega)
    unfold fieldCost
    nlinarith

open Polynomial
noncomputable def solver : Solver := ⟨code,5*X^2+7*X+3⟩

theorem produces (w : ℕ) (zs : List ℤ) (h : (input zs).length ≤ w) :
    solver.Produces (hold w (input zs)) (output w zs) := by
  refine ⟨_,run_mono (execution w zs h) ?_⟩
  have e : w ≤ (hold w (input zs)).length := by simp [hold,zeros]
  refine le_trans ?_ (evalMono solver.bound e)
  simp only [solver,eval_add,eval_mul,eval_pow,eval_X,eval_ofNat,time]
  have hc := (bound w zs h).trans (Nat.mul_le_mul_left (5*w+5) h)
  nlinarith

end FlatnessBits.SharedMarkers
