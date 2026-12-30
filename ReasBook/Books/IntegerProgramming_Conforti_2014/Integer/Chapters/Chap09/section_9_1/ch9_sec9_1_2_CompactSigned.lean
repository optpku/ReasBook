/-
Authors: Ziyu Wang, Zaiwen Wen
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: TropicalFatFish/ReasBook-integer-programming@d380aaa277a7a97379616d8bd2809e751c1052f4:ReasBook/Books/IntegerProgramming_Conforti_2014/README.md (Confirmed formalization attribution).
Attribution scope: project formalization contributors, confirmed by the submitter on 2026-11-04.
-/

/- Released under Apache 2.0 license as described in the file LICENSE. -/
import IntegerProgramming_Conforti_2014.Integer.Chapters.Chap09.section_9_1.ch9_sec9_1_2_SharedDimension

/-! A signed field is converted directly to its little-endian two's-complement
word. The delimiter triggers a single sign extension. The trailing fields are
never used as padding. The finite program handles zero and both signs. -/
namespace FlatnessBits.CompactSigned
open Binary ReadDigits SignedTape

inductive State where
  | copy | waitOne | invert

def code : Program :=
  [.pop false 15 1 2,
   .pop false 15 12 4, .pop false 15 12 5, .pop false 15 13 6,
   .pop false 15 7 8, .pop false 15 9 10, .pop false 15 10 11,
   .emit false 1, .emit true 1, .emit false 2, .emit true 3, .emit false 3,
   .emit false 14, .emit true 14, .halt]

def pc : State → ℕ
  | .copy => 1
  | .waitOne => 2
  | .invert => 3

def start (s : Bool) : State := if s then .waitOne else .copy

def step : State → Bool → State
  | .waitOne,true => .invert
  | m,_ => m

def bit : State → Bool → Bool
  | .invert,b => !b
  | _,b => b

def emit (m : State) : Bits → Bits
  | [] => [bit m false]
  | b::bs => bit m b :: emit (step m b) bs

def signed : State → ℕ → ℤ
  | .copy,n => n
  | .waitOne,n => -(n : ℤ)
  | .invert,n => -(n : ℤ)-1

theorem convert (m : State) (bs : Bits) :
    emit m bs = word (bs.length+1) (signed m (bs.foldr Nat.bit 0)) := by
  induction bs generalizing m with
  | nil => cases m <;> rfl
  | cons b bs ih =>
    have digit (n : ℕ) : low (signed m (Nat.bit b n)) = bit m b ∧
        signed m (Nat.bit b n) / 2 = signed (step m b) n := by
      cases m <;> cases b <;> simp [signed,Nat.bit,low,step,bit] <;> omega
    rw [emit,List.length_cons,List.foldr_cons,word,(digit _).1,(digit _).2,ih]

theorem nonempty (m : State) (bs : Bits) : (emit m bs).isEmpty = false := by
  cases bs <;> rfl

theorem decoded (m : State) (bs : Bits) :
    decode (emit m bs) = signed m (bs.foldr Nat.bit 0) := by
  induction bs generalizing m with
  | nil => cases m <;> rfl
  | cons b bs ih =>
    rw [emit,decode,nonempty,ih,List.foldr_cons]
    cases m <;> cases b <;> simp [signed,Nat.bit,step,bit] <;> omega

def convertWord (w : Word) := emit (start w.1) w.2

theorem view (w : Word) : decode (convertWord w) = value w := by
  rw [convertWord,decoded]
  rcases w with ⟨_ | _,bs⟩ <;> rfl

private def tick (r : Option (Bits × Bits × ℕ)) := do
  let (a,b,c) ← r
  return (a,b,c+1)

theorem loop (bs ys acc : Bits) (m : State) :
    trace code (3*bs.length+3) ⟨pc m,frame bs ++ ys,[],acc⟩ =
      some (acc.reverse ++ emit m bs,ys,3*bs.length+3) := by
  induction bs generalizing m acc with
  | nil =>
    rw [emit, ← List.reverse_cons]
    cases m <;> rfl
  | cons b bs ih =>
    let f := 3*bs.length+3
    have h : trace code (f+3) ⟨pc m,true::b::(frame bs ++ ys),[],acc⟩ =
        tick (tick (tick (trace code f
          ⟨pc (step m b),frame bs ++ ys,[],bit m b :: acc⟩))) := by
      cases m <;> cases b <;> rfl
    rw [List.length_cons,show 3*(bs.length+1)+3 = f+3 by unfold f;omega,
      frame,List.cons_append,List.cons_append,h,show f = 3*bs.length+3 from rfl,
      ih,List.reverse_cons,List.append_assoc,List.singleton_append,emit]
    rfl

theorem trace_word (w : Word) (ys : Bits) :
    trace code (3*w.2.length+4) ⟨0,put w ++ ys,[],[]⟩ =
      some (convertWord w,ys,3*w.2.length+4) := by
  have h : trace code (3*w.2.length+4) ⟨0,put w ++ ys,[],[]⟩ =
      tick (trace code (3*w.2.length+3) ⟨pc (start w.1),frame w.2 ++ ys,[],[]⟩) := by
    rcases w with ⟨_ | _,bs⟩ <;> rfl
  rw [h,loop]
  rfl

def scan : Bits → State → Bits → ℕ → Option (Bits × Bits × ℕ)
  | [],_,_,_ => none
  | [true],_,_,_ => none
  | false::xs,m,acc,t => some ((bit m false::acc).reverse,xs,t+3)
  | true::b::xs,m,acc,t => scan xs (step m b) (bit m b::acc) (t+3)

def read : ReadSystem.Parser Bits
  | [] => none
  | s::xs => scan xs (start s) [] 1

theorem scan_iff (xs : Bits) (m : State) (acc : Bits) (i : ℕ) (ds ys : Bits) (t : ℕ) :
    scan xs m acc i = some (ds,ys,t) ↔
      ∃ bs, xs = frame bs ++ ys ∧ ds = acc.reverse ++ emit m bs ∧
      t = i+3*bs.length+3 := by
  constructor
  · intro h
    induction xs,m,acc,i using scan.induct with
    | case1 | case2 => contradiction
    | case3 xs m acc i =>
      simp only [scan,Option.some.injEq,Prod.mk.injEq] at h
      obtain ⟨rfl,rfl,rfl⟩ := h
      exact ⟨[],rfl,List.reverse_cons,by simp⟩
    | case4 b xs m acc i ih =>
      rw [scan] at h
      obtain ⟨bs,rfl,rfl,rfl⟩ := ih h
      refine ⟨b::bs,rfl,?_,?_⟩
      · rw [emit,List.reverse_cons,List.append_assoc,List.singleton_append]
      · rw [List.length_cons];omega
  · rintro ⟨bs,rfl,rfl,rfl⟩
    induction bs generalizing m acc i with
    | nil => simp [frame,scan,emit]
    | cons b bs ih =>
      rw [frame,List.cons_append,List.cons_append,scan,ih,List.reverse_cons,
        List.append_assoc,List.singleton_append,emit,List.length_cons]
      congr 3
      omega

theorem read_iff (xs ds ys : Bits) (t : ℕ) :
    read xs = some (ds,ys,t) ↔
      ∃ w, xs = put w ++ ys ∧ ds = convertWord w ∧ t = 3*w.2.length+4 := by
  constructor
  · intro h
    cases xs with
    | nil => contradiction
    | cons s xs =>
      obtain ⟨bs,rfl,rfl,rfl⟩ := (scan_iff xs (start s) [] 1 ds ys t).mp h
      exact ⟨(s,bs),rfl,rfl,by dsimp;omega⟩
  · rintro ⟨w,rfl,rfl,rfl⟩
    rw [put,List.cons_append,read,scan_iff]
    exact ⟨w.2,rfl,rfl,by omega⟩

theorem measured {xs ds ys : Bits} {t : ℕ} (h : read xs = some (ds,ys,t)) :
    trace code t ⟨0,xs,[],[]⟩ = some (ds,ys,t) ∧
    2*t + 3*ys.length = 3*xs.length + 2 ∧
    2*ds.length + ys.length = xs.length := by
  obtain ⟨w,rfl,rfl,rfl⟩ := (read_iff _ _ _ _).mp h
  refine ⟨trace_word w ys,?_⟩
  rw [put,List.length_append,List.length_cons,SystemFrames.frame_length,
    convertWord,convert,word_length]
  omega

theorem raw (xs : Bits) :
    read xs = (take xs).map fun x ↦ (convertWord x.1,x.2) := by
  apply Option.ext
  rintro ⟨ds,ys,t⟩
  rw [read_iff,Option.map_eq_some_iff]
  constructor
  · rintro ⟨w,rfl,rfl,rfl⟩
    exact ⟨(w,ys,_),(take_iff _ _ _ _).mpr ⟨rfl,rfl⟩,rfl⟩
  · rintro ⟨⟨w,zs,i⟩,hw,he⟩
    cases he
    obtain ⟨rfl,rfl⟩ := (take_iff _ _ _ _).mp hw
    exact ⟨w,rfl,rfl,rfl⟩

def int : ReadSystem.Parser ℤ := fun xs ↦
  (read xs).map fun y ↦ (decode y.1,y.2)

theorem int_eq : int = ReadDigits.int := by
  funext xs
  rw [int,raw,← DirectPath.int_eq,← one_value]
  rcases take xs with _ | ⟨w,ys,t⟩ <;> simp [view]

theorem field (z : ℤ) (ys : Bits) :
    read (integer z ++ ys) =
      some (word (EncodingSize.integer z) z,ys,3*z.natAbs.size+4) := by
  let w : Word := (decide (z < 0),z.natAbs.bits)
  have he : integer z = put w := by
    rw [integer,FramePair.natural_frame]
    rfl
  have hv := ReadDigits.int_spec z ys
  rw [← int_eq,int,he,raw,(take_iff _ w ys _).mpr ⟨rfl,rfl⟩] at hv
  have hz : decode (convertWord w) = z := (Prod.mk.inj (Option.some.inj hv)).1
  rw [view] at hz
  have hv' : signed (start w.1) (w.2.foldr Nat.bit 0) = z := by
    rw [← decoded]
    exact (view w).trans hz
  have hl : w.2.length = z.natAbs.size := Nat.size_eq_bits_len _
  rw [he,raw,(take_iff _ w ys _).mpr ⟨rfl,rfl⟩,Option.map_some]
  simp only [convertWord,convert,hv',hl,EncodingSize.integer_eq]

end FlatnessBits.CompactSigned
