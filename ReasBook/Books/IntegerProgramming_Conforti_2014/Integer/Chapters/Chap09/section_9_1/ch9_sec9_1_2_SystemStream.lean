/-
Authors: Ziyu Wang, Zaiwen Wen
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: TropicalFatFish/ReasBook-integer-programming@d380aaa277a7a97379616d8bd2809e751c1052f4:ReasBook/Books/IntegerProgramming_Conforti_2014/README.md (Confirmed formalization attribution).
Attribution scope: project formalization contributors, confirmed by the submitter on 2026-11-04.
-/

/- Released under Apache 2.0 license as described in the file LICENSE. -/
import IntegerProgramming_Conforti_2014.Integer.Chapters.Chap09.section_9_1.ch9_sec9_1_2_MagnitudeStream

/-! One execution emits the dimensions, matrix and right hand side.
Both unsigned words in each entry have the same width as in EmitSystem.
The estimate includes all inter-field transitions and the final halt.
Constructing the input stream from host arrays is a separate task. -/
namespace FlatnessBits.SystemStream
open MagnitudeStream SystemFrames

def fields (q : ℚ) : List Field :=
  [.sign (decide (q.num < 0)), .mag q.num.natAbs (q.den.size+1),
   .mag q.den (q.num.natAbs.size+1)]

def layout (s : SystemReader.Input) : List Field :=
  .mag s.m 0 :: .mag s.n 0 :: (entries s).flatMap fields

def input (s : SystemReader.Input) := (layout s).flatMap raw

theorem widths (q : ℚ) :
    (fields q).flatMap raw = [true,decide (q.num < 0)] ++
      (false :: Binary.frame (Binary.word (EncodingSize.rational q) q.num.natAbs).reverse) ++
      (false :: Binary.frame (Binary.word (EncodingSize.rational q) q.den).reverse) := by
  have ha : q.num.natAbs.size+(q.den.size+1) = EncodingSize.rational q := by
    rw [EncodingSize.rational_eq]; omega
  have hd : q.den.size+(q.num.natAbs.size+1) = EncodingSize.rational q := by
    rw [EncodingSize.rational_eq]; omega
  simp only [fields,List.flatMap_cons,List.flatMap_nil,raw,ha,hd,List.append_assoc,List.append_nil]

theorem encoded (s : SystemReader.Input) : (layout s).flatMap output = s.encode := by
  have hf (q : ℚ) : (fields q).flatMap output = rational q := by
    simp [fields,output,rational,integer]
  rw [layout,encode,List.flatMap_cons,List.flatMap_cons,List.flatMap_assoc]
  simp only [output,hf,List.append_assoc]

theorem table_size (qs : List ℚ) :
    ((qs.flatMap fields).flatMap raw).length = 2*(qs.flatMap rational).length + 4*qs.length := by
  induction qs with
  | nil => rfl
  | cons q qs ih =>
    rw [List.flatMap_cons,List.flatMap_append,List.length_append,widths,List.length_cons,
      List.flatMap_cons]
    simp only [List.length_append,rational_length,List.length_cons,List.length_nil,frame_length,
      List.length_reverse,Binary.word_length]
    omega

theorem input_size (s : SystemReader.Input) : (input s).length ≤ 4*s.encode.length := by
  have h := table_size (entries s)
  have hl : 3*(entries s).length ≤ ((entries s).flatMap rational).length := by
    generalize entries s = qs
    induction qs with
    | nil => simp
    | cons q qs ih =>
      rw [List.length_cons,List.flatMap_cons,List.length_append,rational_length,EncodingSize.rational_eq]
      omega
  simp only [input,layout,List.flatMap_cons,List.length_append,raw,List.length_cons,frame_length,
    List.length_reverse,Binary.word_length,encode,natural_length]
  omega

theorem table_ticks (qs : List ℚ) :
    ((qs.flatMap fields).map ticks).sum = 4*(qs.flatMap rational).length+3*qs.length ∧
      3*qs.length ≤ (qs.flatMap rational).length := by
  induction qs with
  | nil => simp
  | cons q qs ih =>
    rw [List.flatMap_cons,List.map_append,List.sum_append,List.flatMap_cons,List.length_append,
      rational_length,EncodingSize.rational_eq,List.length_cons]
    simp only [fields,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,ticks] at ih ⊢
    omega

theorem exact_ticks (s : SystemReader.Input) :
    cost (layout s) = 3*((natural s.m).length+(natural s.n).length) + 4 +
      4*((entries s).flatMap rational).length + 3*(s.m*s.n+s.m) := by
  simp only [cost,layout,List.map_cons,List.sum_cons,ticks,(table_ticks (entries s)).1,count,
    natural_length]
  omega

theorem linear (s : SystemReader.Input) : cost (layout s) ≤ 5*s.encode.length := by
  have h := (table_ticks (entries s)).2
  rw [count] at h
  rw [exact_ticks,encode,List.length_append,List.length_append,natural_length,natural_length]
  omega

theorem execution (s : SystemReader.Input) :
    emit (input s) = some (s.encode,cost (layout s)) := by
  rw [input,MagnitudeStream.execution,encoded]

end FlatnessBits.SystemStream
