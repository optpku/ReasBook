/-
Authors: Ziyu Wang, Zaiwen Wen
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: TropicalFatFish/ReasBook-integer-programming@d380aaa277a7a97379616d8bd2809e751c1052f4:ReasBook/Books/IntegerProgramming_Conforti_2014/README.md (Confirmed formalization attribution).
Attribution scope: project formalization contributors, confirmed by the submitter on 2026-11-04.
-/

/- Released under Apache 2.0 license as described in the file LICENSE. -/
import IntegerProgramming_Conforti_2014.Integer.Chapters.Chap09.section_9_1.ch9_sec9_1_2_FramePair
import IntegerProgramming_Conforti_2014.Integer.Chapters.Chap09.section_9_1.ch9_sec9_1_2_SystemFrames

/-! A single program for a stream of sign bits and unsigned words of varying
widths. A sign has tag one. A magnitude has tag zero and a framed MSB-first
payload. Discard its leading zeros, then drain the significant bits in
the reverse order with the textbook markers. -/
namespace FlatnessBits.MagnitudeStream
open Binary
open ProgramChain (Steps join)

def code : Program :=
  [.pop false 14 1 10, .pop false 14 8 2, .pop false 14 1 3, .push true true 4,
   .pop false 14 8 5, .pop false 14 6 3, .push true false 4, .emit true 9,
   .pop true 13 7 11, .emit false 8, .pop false 14 13 15, .emit true 12,
   .emit true 8, .emit false 0, .halt, .emit true 0]

private def tick (r : Option (Bits × ℕ)) : Option (Bits × ℕ) := do
  let a ← r
  return (a.1,a.2+1)

private theorem drain (xs tail acc : Bits) :
    Steps code ⟨8,tail,xs,acc⟩ ⟨0,tail,[],(frame xs).reverse ++ acc⟩ (3*xs.length+2) := by
  induction xs generalizing acc with
  | nil =>
    intro f c o h
    change tick (tick (execute code f ⟨0,tail,[],false::acc⟩)) = _
    change execute code f ⟨0,tail,[],false::acc⟩ = _ at h
    rw [h]
    rfl
  | cons b xs ih =>
    have one : Steps code ⟨8,tail,b::xs,acc⟩ ⟨8,tail,xs,b::true::acc⟩ 3 := by
      intro f c o h
      have he : execute code (f+3) ⟨8,tail,b::xs,acc⟩ =
          tick (tick (tick (execute code f ⟨8,tail,xs,b::true::acc⟩))) := by cases b <;> rfl
      rw [he,h]
      rfl
    rw [List.length_cons,show 3*(xs.length+1)+2 = 3+(3*xs.length+2) by omega]
    simp only [frame,List.reverse_cons,List.append_assoc,List.singleton_append]
    exact join one (ih _)

private theorem load (xs tail stack acc : Bits) :
    Steps code ⟨4,frame xs ++ tail,stack,acc⟩
      ⟨8,tail,xs.reverse ++ stack,acc⟩ (3*xs.length+1) := by
  induction xs generalizing stack with
  | nil =>
    intro f c o h
    change tick (execute code f ⟨8,tail,stack,acc⟩) = _
    change execute code f ⟨8,tail,stack,acc⟩ = _ at h
    rw [h]
    rfl
  | cons b xs ih =>
    have one : Steps code ⟨4,frame (b::xs) ++ tail,stack,acc⟩
        ⟨4,frame xs ++ tail,b::stack,acc⟩ 3 := by
      intro f c o h
      have he : execute code (f+3) ⟨4,frame (b::xs) ++ tail,stack,acc⟩ =
          tick (tick (tick (execute code f ⟨4,frame xs ++ tail,b::stack,acc⟩))) := by
        cases b <;> rfl
      rw [he,h]
      rfl
    rw [List.length_cons,show 3*(xs.length+1)+1 = 3+(3*xs.length+1) by omega,
      List.reverse_cons,List.append_assoc,List.singleton_append]
    exact join one (ih _)

private theorem skip (a p : ℕ) (tail acc : Bits) :
    Steps code ⟨1,frame (List.replicate p false ++ a.bits.reverse) ++ tail,[],acc⟩
      ⟨8,tail,a.bits,acc⟩ (3*a.size+1+2*p) := by
  induction p with
  | zero =>
    have hl := load a.bits.reverse tail [] acc
    rw [List.reverse_reverse,List.append_nil,List.length_reverse,Nat.size_eq_bits_len] at hl
    simp only [List.replicate_zero,List.nil_append,Nat.mul_zero,Nat.add_zero]
    intro f c o h
    have he := hl h
    simp only [← Nat.add_assoc] at he ⊢
    rcases EmitNatural.leading a with e | ⟨xs,e⟩
    · rw [e] at he ⊢
      exact he
    · rw [e] at he ⊢
      generalize f + 3*a.size = k at he ⊢
      cases k <;> exact he
  | succ p ih =>
    have one : Steps code
        ⟨1,frame (List.replicate (p+1) false ++ a.bits.reverse) ++ tail,[],acc⟩
        ⟨1,frame (List.replicate p false ++ a.bits.reverse) ++ tail,[],acc⟩ 2 := by
      intro f c o h
      rw [List.replicate_succ]
      change tick (tick (execute code f
        ⟨1,frame (List.replicate p false ++ a.bits.reverse) ++ tail,[],acc⟩)) = _
      rw [h]
      rfl
    rw [show 3*a.size+1+2*(p+1) = 2+(3*a.size+1+2*p) by omega]
    exact join one ih

inductive Field where
  | sign (b : Bool)
  | mag (a padding : ℕ)

def raw : Field → Bits
  | .sign b => [true,b]
  | .mag a p => false :: frame (word (a.size+p) a).reverse

def output : Field → Bits
  | .sign b => [b]
  | .mag a _ => natural a

def ticks : Field → ℕ
  | .sign _ => 3
  | .mag a p => 6*a.size+2*p+4

theorem field (x : Field) (tail acc : Bits) :
    Steps code ⟨0,raw x ++ tail,[],acc⟩
      ⟨0,tail,[],(output x).reverse ++ acc⟩ (ticks x) := by
  cases x with
  | sign b =>
    intro f c o h
    have he : execute code (f+3) ⟨0,raw (.sign b) ++ tail,[],acc⟩ =
        tick (tick (tick (execute code f ⟨0,tail,[],b::acc⟩))) := by cases b <;> rfl
    change execute code f ⟨0,tail,[],b::acc⟩ = _ at h
    rw [ticks,he,h]
    rfl
  | mag a p =>
    have first : Steps code ⟨0,raw (.mag a p) ++ tail,[],acc⟩
        ⟨1,frame (List.replicate p false ++ a.bits.reverse) ++ tail,[],acc⟩ 1 := by
      rw [raw,EmitNatural.padded,List.reverse_append,List.reverse_replicate]
      intro f c o h
      change tick (execute code f
        ⟨1,frame (List.replicate p false ++ a.bits.reverse) ++ tail,[],acc⟩) = _
      rw [h]
      rfl
    have d := drain a.bits tail acc
    rw [Nat.size_eq_bits_len] at d
    rw [ticks,output,FramePair.natural_frame,
      show 6*a.size+2*p+4 = 1+((3*a.size+1+2*p)+(3*a.size+2)) by omega]
    exact join first (join (skip a p tail acc) d)

def cost (xs : List Field) := (xs.map ticks).sum + 2

theorem stream (xs : List Field) (acc : Bits) :
    execute code (cost xs) ⟨0,xs.flatMap raw,[],acc⟩ =
      some (acc.reverse ++ xs.flatMap output,cost xs) := by
  induction xs generalizing acc with
  | nil => simp only [List.flatMap_nil,List.append_nil]; rfl
  | cons x xs ih =>
    have he := field x (xs.flatMap raw) acc (ih _)
    rw [List.reverse_append,List.reverse_reverse,List.append_assoc] at he
    have ht : cost (x::xs) = cost xs + ticks x := by
      simp only [cost,List.map_cons,List.sum_cons]; omega
    rw [List.flatMap_cons,List.flatMap_cons,ht]
    exact he

theorem bound (xs : List Field) : cost xs ≤ 3*(xs.flatMap raw).length+2 := by
  induction xs with
  | nil => simp [cost]
  | cons x xs ih =>
    have hx : ticks x ≤ 3*(raw x).length := by
      cases x with
      | sign b => simp [ticks,raw]
      | mag a p =>
        rw [ticks,raw,List.length_cons,SystemFrames.frame_length,List.length_reverse,word_length]
        omega
    simp only [cost,List.map_cons,List.sum_cons,List.flatMap_cons,List.length_append] at ih ⊢
    omega

def emit (bs : Bits) := run code bs (3*bs.length+2)

theorem execution (xs : List Field) :
    emit (xs.flatMap raw) = some (xs.flatMap output,cost xs) := by
  obtain ⟨k,hk⟩ := Nat.exists_eq_add_of_le (bound xs)
  rw [emit,hk]
  exact stable (stream xs []) k

end FlatnessBits.MagnitudeStream
