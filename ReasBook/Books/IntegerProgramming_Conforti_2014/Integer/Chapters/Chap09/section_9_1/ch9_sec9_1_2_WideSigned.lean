/-
Authors: Ziyu Wang, Zaiwen Wen
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: TropicalFatFish/ReasBook-integer-programming@d380aaa277a7a97379616d8bd2809e751c1052f4:ReasBook/Books/IntegerProgramming_Conforti_2014/README.md (Confirmed formalization attribution).
Attribution scope: project formalization contributors, confirmed by the submitter on 2026-11-04.
-/

/- Released under Apache 2.0 license as described in the file LICENSE. -/
import IntegerProgramming_Conforti_2014.Integer.Chapters.Chap09.section_9_1.ch9_sec9_1_2_CompactSigned

/-! The right stack carries one arbitrary marker per desired output bit.
Every digit consumes a marker. At the delimiter the machine sign-extends
into the unused markers and returns the unread left stack. -/
namespace FlatnessBits.WideSigned
open CompactSigned Binary ReadDigits
def machine : Program :=
  [.pop false 20 1 2,
   .pop false 20 15 4, .pop false 20 15 5, .pop false 20 17 6,
   .pop true 20 7 7, .pop true 20 8 8, .pop true 20 9 9,
   .pop false 20 10 11, .pop false 20 12 13, .pop false 20 13 14,
   .emit false 1, .emit true 1, .emit false 2, .emit true 3, .emit false 3,
   .pop true 19 16 16, .emit false 15,
   .pop true 19 18 18, .emit true 17, .halt]

private def tick (r : Option (Bits × Bits × ℕ)) := do
  let (a,b,c) ← r
  return (a,b,c+1)

theorem fill (m : State) (r rest acc : Bits) :
    trace machine (2*r.length+2)
      ⟨if bit m false then 17 else 15,rest,r,acc⟩ =
      some (acc.reverse ++ word r.length (signed m 0),rest,2*r.length+2) := by
  induction r generalizing acc with
  | nil => rw [List.length_nil,word,List.append_nil];cases m <;> rfl
  | cons b r ih =>
    let f := 2*r.length+2
    have he : trace machine (f+2) ⟨if bit m false then 17 else 15,rest,b::r,acc⟩ =
        tick (tick (trace machine f ⟨if bit m false then 17 else 15,rest,r,bit m false::acc⟩)) := by
      cases m <;> cases b <;> rfl
    rw [List.length_cons,show 2*(r.length+1)+2=f+2 by unfold f;omega,he,
      show f = 2*r.length+2 from rfl,ih,List.reverse_cons,List.append_assoc,
      List.singleton_append,word]
    cases m <;> rfl

theorem loop (bs r rest acc : Bits) (m : State) (h : bs.length ≤ r.length) :
    trace machine (2*r.length+2*bs.length+3) ⟨pc m,frame bs ++ rest,r,acc⟩ =
      some (acc.reverse ++ word r.length (signed m (bs.foldr Nat.bit 0)),rest,
        2*r.length+2*bs.length+3) := by
  induction bs generalizing r acc m with
  | nil =>
    have he : trace machine (2*r.length+3) ⟨pc m,false::rest,r,acc⟩ =
        tick (trace machine (2*r.length+2) ⟨if bit m false then 17 else 15,rest,r,acc⟩) := by
      cases m <;> rfl
    simp only [List.length_nil,Nat.mul_zero,Nat.add_zero,frame,List.singleton_append,
      he,fill,List.foldr_nil]
    rfl
  | cons b bs ih =>
    cases r with
    | nil => simp at h
    | cons a r =>
      let f := 2*r.length+2*bs.length+3
      have he : trace machine (f+4) ⟨pc m,true::b::(frame bs ++ rest),a::r,acc⟩ =
          tick (tick (tick (tick (trace machine f
            ⟨pc (step m b),frame bs ++ rest,r,bit m b :: acc⟩)))) := by
        cases m <;> cases a <;> cases b <;> rfl
      have digit (n : ℕ) : low (signed m (Nat.bit b n)) = bit m b ∧
          signed m (Nat.bit b n) / 2 = signed (step m b) n := by
        cases m <;> cases b <;> simp [signed,Nat.bit,step,bit,low] <;> omega
      rw [List.length_cons,List.length_cons,
        show 2*(r.length+1)+2*(bs.length+1)+3=f+4 by unfold f;omega,
        frame,List.cons_append,List.cons_append,he,show f = 2*r.length+2*bs.length+3 from rfl,
        ih _ _ _ (Nat.le_of_succ_le_succ h),List.reverse_cons,List.append_assoc,
        List.singleton_append,List.foldr_cons,word,(digit _).1,(digit _).2]
      rfl

def pad : Bits → Bool → Bits → ℕ → Bits × ℕ
  | [],_,acc,t => (acc.reverse,t+2)
  | _::r,b,acc,t => pad r b (b::acc) (t+2)

def scan : Bits → Bits → State → Bits → ℕ → Option (Bits × Bits × ℕ)
  | false::rest,r,m,acc,t =>
    let y := pad r (bit m false) acc (t+1)
    some (y.1,rest,y.2)
  | true::b::xs,_::r,m,acc,t => scan xs r (step m b) (bit m b::acc) (t+4)
  | _,_,_,_,_ => none

def read (r : Bits) : ReadSystem.Parser Bits
  | [] => none
  | b::xs => scan xs r (start b) [] 1

theorem padded (m : State) (r acc : Bits) (t : ℕ) :
    pad r (bit m false) acc t = (acc.reverse ++ word r.length (signed m 0),t+2*r.length+2) := by
  induction r generalizing acc t with
  | nil => simp [word,pad]
  | cons b r ih =>
    rw [pad,ih,List.length_cons,List.reverse_cons,List.append_assoc,List.singleton_append,
      word,show t+2+2*r.length+2 = t+2*(r.length+1)+2 by omega]
    cases m <;> rfl

theorem scanned (bs r rest acc : Bits) (m : State) (t : ℕ) (h : bs.length ≤ r.length) :
    scan (frame bs ++ rest) r m acc t =
      some (acc.reverse ++ word r.length (signed m (bs.foldr Nat.bit 0)),rest,
        t+2*r.length+2*bs.length+3) := by
  induction bs generalizing r acc m t with
  | nil =>
    simp only [frame,List.singleton_append,scan,padded,List.length_nil,List.foldr_nil]
    congr 3
    omega
  | cons b bs ih =>
    cases r with
    | nil => simp at h
    | cons a r =>
      have digit (n : ℕ) : low (signed m (Nat.bit b n)) = bit m b ∧
          signed m (Nat.bit b n) / 2 = signed (step m b) n := by
        cases m <;> cases b <;> simp [signed,Nat.bit,step,bit,low] <;> omega
      rw [frame,List.cons_append,List.cons_append,scan,ih _ _ _ _ (Nat.le_of_succ_le_succ h),
        List.reverse_cons,List.append_assoc,List.singleton_append,List.length_cons,
        List.length_cons,List.foldr_cons,word,(digit _).1,(digit _).2]
      congr 3
      omega

def ticks (r : Bits) (z : ℤ) := 2*r.length+2*z.natAbs.size+4

theorem field (z : ℤ) (r ys : Bits) (h : EncodingSize.integer z ≤ r.length) :
    read r (integer z ++ ys) = some (word r.length z,ys,ticks r z) ∧
    trace machine (ticks r z) ⟨0,integer z ++ ys,r,[]⟩ =
      some (word r.length z,ys,ticks r z) := by
  let b := decide (z < 0)
  have hz : signed (start b) (z.natAbs.bits.foldr Nat.bit 0) = z := by
    have f (n : ℕ) : n.bits.foldr Nat.bit 0 = n := by
      induction n using Nat.binaryRec' with
      | zero => rfl
      | bit a n ha ih => rw [Nat.bits_append_bit n a ha,List.foldr_cons,ih]
    rw [f]
    unfold start b
    split <;> simp_all only [signed,decide_eq_true_eq,not_lt] <;> omega
  rw [EncodingSize.integer_eq] at h
  have le : z.natAbs.bits.length ≤ r.length := by rw [Nat.size_eq_bits_len];omega
  have pop : trace machine (ticks r z) ⟨0,integer z ++ ys,r,[]⟩ =
      tick (trace machine (2*r.length+2*z.natAbs.bits.length+3)
        ⟨pc (start b),frame z.natAbs.bits ++ ys,r,[]⟩) := by
    rw [ticks,integer,FramePair.natural_frame,List.cons_append,Nat.size_eq_bits_len]
    change trace machine _ ⟨0,b::_,r,[]⟩ = _
    cases b <;> rfl
  rw [pop,loop _ _ _ _ _ le,hz,integer,FramePair.natural_frame,List.cons_append,read,
    scanned _ _ _ _ _ _ le,hz,Nat.size_eq_bits_len,ticks,
    show 1+2*r.length+2*z.natAbs.size+3 = 2*r.length+2*z.natAbs.size+4 by omega]
  exact ⟨rfl,rfl⟩

end FlatnessBits.WideSigned
