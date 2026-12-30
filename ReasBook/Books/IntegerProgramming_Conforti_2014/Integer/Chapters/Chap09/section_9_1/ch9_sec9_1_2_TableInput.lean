/-
Authors: Ziyu Wang, Zaiwen Wen
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: TropicalFatFish/ReasBook-integer-programming@d380aaa277a7a97379616d8bd2809e751c1052f4:ReasBook/Books/IntegerProgramming_Conforti_2014/README.md (Confirmed formalization attribution).
Attribution scope: project formalization contributors, confirmed by the submitter on 2026-11-04.
-/

/- Released under Apache 2.0 license as described in the file LICENSE. -/
import IntegerProgramming_Conforti_2014.Integer.Chapters.Chap09.section_9_1.ch9_sec9_1_2_ReadRecord

/-! Read an entire canonically encoded system into binary records in
linear time. The two header words are copied by the same machine. -/
namespace FlatnessBits.TableInput
open Binary Polynomial FramePair SystemFrames
open ProgramChain (Steps join)

theorem unsigned_bits (a : ℕ) : word a.size a = a.bits := by
  induction a using Nat.binaryRec' with
  | zero => rfl
  | bit b a h ih =>
    have hs : (Nat.bit b a).size = a.size+1 := by
      rw [← Nat.size_eq_bits_len,Nat.bits_append_bit a b h,List.length_cons,Nat.size_eq_bits_len]
    have hb : low (Nat.bit b a) = b ∧ (Nat.bit b a : ℤ) / 2 = (a : ℤ) := by
      cases b <;> simp [low,Nat.bit]; omega
    rw [hs,word,hb.1,hb.2,ih,Nat.bits_append_bit a b h]

theorem layout (q : ℚ) :
    frame (record q) = PairPadding.tags (frame (word (EncodingSize.integer q.num) q.num)) ++
      frame q.den.bits := by
  rw [record,unsigned_bits,frame_eq,frame_eq q.den.bits]
  simp only [List.flatMap_append,List.append_assoc,PairPadding.tags]

def cost (q : ℚ) := 6*q.num.natAbs.size+8+(4*q.den.size+2)

theorem field (q : ℚ) (tail acc : Bits) :
    Steps ReadRecord.code ⟨0,rational q ++ tail,[],acc⟩
      ⟨0,tail,[],(frame (record q)).reverse ++ acc⟩ (cost q) := by
  rw [layout,List.reverse_append,List.append_assoc,rational,List.append_assoc,natural_frame]
  unfold cost
  rw [← Nat.size_eq_bits_len q.den]
  exact join (ReadRecord.numerator _ _ _) (ReadRecord.denominator _ _ _)

def ticks (xs : List ℚ) := (xs.map cost).sum+2

theorem table (xs : List ℚ) (acc : Bits) :
    execute ReadRecord.code (ticks xs) ⟨0,xs.flatMap rational,[],acc⟩ =
      some (acc.reverse ++ xs.flatMap (frame ∘ record),ticks xs) := by
  induction xs generalizing acc with
  | nil => simp only [List.flatMap_nil,List.append_nil]; rfl
  | cons q xs ih =>
    have he := field q (xs.flatMap rational) acc (ih _)
    rw [List.reverse_append,List.reverse_reverse,List.append_assoc] at he
    have ht : ticks (q::xs) = ticks xs + cost q := by
      simp only [ticks,List.map_cons,List.sum_cons]; omega
    rw [List.flatMap_cons,List.flatMap_cons,Function.comp_apply,ht]
    exact he

theorem table_bound (xs : List ℚ) : ticks xs ≤ 4*(xs.flatMap rational).length+2 := by
  induction xs with
  | nil => exact le_rfl
  | cons q xs ih =>
    have ht : ticks (q::xs) = ticks xs + cost q := by
      simp only [ticks,List.map_cons,List.sum_cons]; omega
    rw [ht,cost,List.flatMap_cons,List.length_append,rational,List.length_append,integer,
      List.length_cons,natural_length,natural_length]
    omega

def code := FrameTail.code (FrameTail.code ReadRecord.code)
def time (s : SystemReader.Input) :=
  ticks (entries s)+FrameTail.overhead s.n.size+FrameTail.overhead s.m.size

theorem execution (s : SystemReader.Input) :
    run code s.encode (time s) = some (TableOutput.input s,time s) := by
  have h : run ReadRecord.code ((entries s).flatMap rational) (ticks (entries s)) =
      some ((entries s).flatMap (frame ∘ record),ticks (entries s)) := table _ []
  rw [TableOutput.input,encode,List.append_assoc,List.append_assoc,natural_frame,natural_frame]
  simpa only [Nat.size_eq_bits_len,time] using
    FrameTail.execution s.m.bits (FrameTail.execution s.n.bits h)

theorem time_bound (s : SystemReader.Input) : time s ≤ 4*s.encode.length+2 := by
  have h := table_bound (entries s)
  simp only [time,FrameTail.overhead,encode,List.length_append,natural_length]
  omega

noncomputable def solver : Solver := ⟨code,4*X+2⟩

theorem produces (s : SystemReader.Input) : solver.Produces s.encode (TableOutput.input s) := by
  refine ⟨_,run_mono (execution s) ?_⟩
  simp only [solver,eval_add,eval_mul,eval_ofNat,eval_X]
  exact time_bound s

theorem textbook {m d : ℕ} (A : Matrix (Fin m) (Fin d) ℚ) (b : Fin m → ℚ) :
    time ⟨m,d,A,b⟩ ≤ 20*rational_linear_system_encoding_size A b + 8*d.size+10 := by
  have ht := time_bound ⟨m,d,A,b⟩
  change time _ ≤ 4*(system A b).length+2 at ht
  have := (size_bounds A b).2
  omega

end FlatnessBits.TableInput
