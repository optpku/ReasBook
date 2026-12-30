/-
Authors: Ziyu Wang, Zaiwen Wen
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: TropicalFatFish/ReasBook-integer-programming@d380aaa277a7a97379616d8bd2809e751c1052f4:ReasBook/Books/IntegerProgramming_Conforti_2014/README.md (Confirmed formalization attribution).
Attribution scope: project formalization contributors, confirmed by the submitter on 2026-11-04.
-/

/- Released under Apache 2.0 license as described in the file LICENSE. -/
import IntegerProgramming_Conforti_2014.Integer.Chapters.Chap09.section_9_1.ch9_sec9_1_2_LowHistory

/-! Read the original canonical system directly. An entry has a
signed numerator and an unsigned denominator. Each one supplies
the other's padding length. No width or shape is passed separately. -/
namespace FlatnessBits.LowHeader
open Binary ProgramChain
open ChildFormat (marks)

def code : Program :=
  [.emit true 1, .emit false 2, .pop false 66 8 3, .pop false 66 4 6,
   .emit true 5, .emit false 2, .emit true 7, .emit true 2, .emit false 9,
   .emit true 10, .emit false 11, .pop false 66 17 12, .pop false 66 13 15,
   .emit true 14, .emit false 11, .emit true 16, .emit true 11, .emit false 18,
   .pop false 65 19 22, .emit true 20, .emit true 21, .emit false 25,
   .emit true 23, .emit true 24, .emit true 25, .emit true 26, .emit false 27,
   .pop false 66 34 28, .pop false 66 29 31, .emit true 30, .emit false 33,
   .emit true 32, .emit true 33, .push true true 27, .push true false 35,
   .pop false 66 42 36, .pop false 66 37 38, .push true false 39, .push true true 39,
   .push true true 40, .emit true 41, .emit false 35, .emit true 43, .emit false 44,
   .emit false 45, .emit true 46, .emit false 61, .pop true 66 52 48,
   .pop true 66 49 50, .push false false 51, .push false true 51, .push false true 47,
   .pop false 66 58 53, .pop false 66 54 56, .emit true 55, .emit false 52,
   .emit true 57, .emit true 52, .pop true 62 59 59, .emit true 60, .emit false 58,
   .push false false 47, .emit true 63, .emit false 64, .emit false 18, .halt]

theorem copy (i j : ℕ) (h : (i = 2 ∧ j = 9) ∨ (i = 11 ∧ j = 18))
    (xs tail acc : Bits) :
    Steps code ⟨i, frame xs ++ tail, [], acc⟩
      ⟨j, tail, [], (frame xs).reverse ++ acc⟩ (4*xs.length+2) := by
  induction xs generalizing acc with
  | nil => rcases h with ⟨rfl, rfl⟩|⟨rfl, rfl⟩ <;> exact step rfl rfl (step rfl rfl stop)
  | cons b xs ih =>
    have ht : Steps code ⟨i, frame (b::xs) ++ tail, [], acc⟩
        ⟨i, frame xs ++ tail, [], b::true::acc⟩ 4 := by
      rcases h with ⟨rfl, rfl⟩|⟨rfl, rfl⟩ <;> cases b <;>
        exact step rfl rfl (step rfl rfl (step rfl rfl (step rfl rfl stop)))
    rw [List.length_cons, show 4*(xs.length+1)+2 = 4+(4*xs.length+2) by omega]
    simpa [frame] using join ht (ih _)

theorem num (xs tail r acc : Bits) :
    Steps code ⟨27, frame xs ++ tail, r, acc⟩
      ⟨35, tail, false::(List.replicate xs.length true ++ r), (marks xs).reverse ++ acc⟩
      (5*xs.length+2) := by
  induction xs generalizing r acc with
  | nil => exact step rfl rfl (step rfl rfl stop)
  | cons b xs ih =>
    have h : Steps code ⟨27, frame (b::xs) ++ tail, r, acc⟩
        ⟨27, frame xs ++ tail, true::r, b::true::acc⟩ 5 := by
      cases b <;> exact step rfl rfl (step rfl rfl (step rfl rfl (step rfl rfl (step rfl rfl stop))))
    rw [List.length_cons, List.replicate_succ', show 5*(xs.length+1)+2 = 5+(5*xs.length+2) by omega]
    simpa [marks, List.append_assoc] using join h (ih _ _)

def pad (n : ℕ) := marks (List.replicate n false)

theorem den (xs tail r acc : Bits) :
    Steps code ⟨35, frame xs ++ tail, r, acc⟩
      ⟨47, false::tail, marks xs.reverse ++ r,
        (pad xs.length ++ [true,false,false,true,false]).reverse ++ acc⟩ (6*xs.length+7) := by
  induction xs generalizing r acc with
  | nil => exact step rfl rfl (step rfl rfl (step rfl rfl (step rfl rfl
      (step rfl rfl (step rfl rfl (step rfl rfl stop))))))
  | cons b xs ih =>
    have h : Steps code ⟨35, frame (b::xs) ++ tail, r, acc⟩
        ⟨35, frame xs ++ tail, true::b::r, false::true::acc⟩ 6 := by
      cases b <;> exact step rfl rfl (step rfl rfl (step rfl rfl
        (step rfl rfl (step rfl rfl (step rfl rfl stop)))))
    rw [List.length_cons, show 6*(xs.length+1)+7 = 6+(6*xs.length+7) by omega]
    simpa [pad, List.replicate_succ, marks, List.append_assoc] using join h (ih _ _)

theorem back (xs l r acc : Bits) :
    Steps code ⟨47, l, marks xs ++ false::r, acc⟩
      ⟨52, marks xs.reverse ++ l, r, acc⟩ (4*xs.length+1) := by
  induction xs generalizing l with
  | nil => exact step rfl rfl stop
  | cons b xs ih =>
    have h : Steps code ⟨47, l, marks (b::xs) ++ false::r, acc⟩
        ⟨47, true::b::l, marks xs ++ false::r, acc⟩ 4 := by
      cases b <;> exact step rfl rfl (step rfl rfl (step rfl rfl (step rfl rfl stop)))
    rw [List.length_cons, show 4*(xs.length+1)+1 = 4+(4*xs.length+1) by omega]
    simpa [marks, List.append_assoc] using join h (ih _)

theorem drain (xs tail r acc : Bits) :
    Steps code ⟨52, marks xs ++ false::tail, r, acc⟩
      ⟨58, tail, r, (marks xs).reverse ++ acc⟩ (4*xs.length+1) := by
  induction xs generalizing acc with
  | nil => exact step rfl rfl stop
  | cons b xs ih =>
    have h : Steps code ⟨52, marks (b::xs) ++ false::tail, r, acc⟩
        ⟨52, marks xs ++ false::tail, r, b::true::acc⟩ 4 := by
      cases b <;> exact step rfl rfl (step rfl rfl (step rfl rfl (step rfl rfl stop)))
    rw [List.length_cons, show 4*(xs.length+1)+1 = 4+(4*xs.length+1) by omega]
    simpa [marks, List.append_assoc] using join h (ih _)

theorem rest (n : ℕ) (tail acc : Bits) :
    Steps code ⟨58, tail, List.replicate n true, acc⟩
      ⟨18, tail, [], (pad n ++ [true,false,false]).reverse ++ acc⟩ (3*n+4) := by
  induction n generalizing acc with
  | zero => exact step rfl rfl (step rfl rfl (step rfl rfl (step rfl rfl stop)))
  | succ n ih =>
    have h : Steps code ⟨58, tail, List.replicate (n+1) true, acc⟩
        ⟨58, tail, List.replicate n true, false::true::acc⟩ 3 :=
      step rfl rfl (step rfl rfl (step rfl rfl stop))
    rw [show 3*(n+1)+4 = 3+(3*n+4) by omega]
    simpa [pad, marks, List.replicate_succ, List.append_assoc] using join h (ih _)

end FlatnessBits.LowHeader

namespace FlatnessBits.LowHeader
open Binary ProgramChain Polynomial
open ChildFormat (marks)
open LowField (token)

def pair (b : Bool) (xs ys : Bits) :=
  [true,true,b,true,false] ++ marks xs ++ (pad ys.length ++ [true,false,false,true,false]) ++
    marks ys ++ (pad xs.length ++ [true,false,false])

theorem read_pair (b : Bool) (xs ys tail acc : Bits) :
    Steps code ⟨18, b::(frame xs ++ frame ys ++ tail), [], acc⟩
      ⟨18, tail, [], (pair b xs ys).reverse ++ acc⟩ (8*xs.length+14*ys.length+21) := by
  have h : Steps code ⟨18, b::(frame xs ++ frame ys ++ tail), [], acc⟩
      ⟨27, frame xs ++ (frame ys ++ tail), [], false::true::b::true::true::acc⟩ 6 := by
    rw [List.append_assoc]
    cases b <;> exact step rfl rfl (step rfl rfl (step rfl rfl
      (step rfl rfl (step rfl rfl (step rfl rfl stop)))))
  have hn := join h (num xs _ _ _)
  rw [List.append_nil] at hn
  have hd := join hn (den ys _ _ _)
  have hb := join hd (back ys.reverse _ _ _)
  rw [List.reverse_reverse, List.length_reverse] at hb
  have he := join (join hb (drain ys _ _ _)) (rest xs.length _ _)
  rw [show 8*xs.length+14*ys.length+21 =
    6+(5*xs.length+2)+(6*ys.length+7)+(4*ys.length+1)+(4*ys.length+1)+(3*xs.length+4) by omega]
  simpa [pair, List.append_assoc] using he

theorem raw (x y : ℕ) :
    token (.mag x (y.size+1)) =
      [true,false] ++ marks x.bits ++ pad y.bits.length ++ [true,false,false] := by
  rw [token, EmitNatural.padded, FramePair.frame_eq, Nat.size_eq_bits_len,
    List.replicate_succ' (n := y.size)]
  simp [marks, pad, List.append_assoc]

def entry (x : ℚ) := (SystemStream.fields x).flatMap token
def fee (x : ℚ) := 8*x.num.natAbs.size+14*x.den.size+21

theorem read_entry (q : ℚ) (tail acc : Bits) :
    Steps code ⟨18, rational q ++ tail, [], acc⟩
      ⟨18, tail, [], (entry q).reverse ++ acc⟩ (fee q) := by
  have he : entry q = pair (decide (q.num < 0)) q.num.natAbs.bits q.den.bits := by
    simp only [entry, SystemStream.fields, List.flatMap_cons, List.flatMap_nil, raw,
      pair, List.append_assoc, List.cons_append, List.nil_append, List.append_nil]
    rfl
  rw [he, rational, integer, FramePair.natural_frame, FramePair.natural_frame]
  simpa only [fee, Nat.size_eq_bits_len, List.cons_append] using
    read_pair (decide (q.num < 0)) q.num.natAbs.bits q.den.bits tail acc

theorem read_all (qs : List ℚ) (acc : Bits) :
    execute code ((qs.map fee).sum+2) ⟨18, qs.flatMap rational, [], acc⟩ =
      some (acc.reverse ++ qs.flatMap entry, (qs.map fee).sum+2) := by
  induction qs generalizing acc with
  | nil => simp only [List.map_nil, List.flatMap_nil, List.append_nil];rfl
  | cons q qs ih =>
    rw [List.map_cons, List.sum_cons, show fee q+(qs.map fee).sum+2 =
      (qs.map fee).sum+2+fee q by omega]
    simpa [List.append_assoc] using read_entry q (qs.flatMap rational) acc (ih _)

theorem header (i j : ℕ) (h : (i = 0 ∧ j = 9) ∨ (i = 9 ∧ j = 18))
    (n : ℕ) (tail acc : Bits) :
    Steps code ⟨i, natural n ++ tail, [], acc⟩
      ⟨j, tail, [], (token (.mag n 0)).reverse ++ acc⟩ (4*n.size+4) := by
  have hx : Steps code ⟨i, natural n ++ tail, [], acc⟩
      ⟨i+2, frame n.bits ++ tail, [], false::true::acc⟩ 2 := by
    rw [FramePair.natural_frame]
    rcases h with ⟨rfl, rfl⟩|⟨rfl, rfl⟩ <;> exact step rfl rfl (step rfl rfl stop)
  have hc := copy (i+2) j (by omega) n.bits tail (false::true::acc)
  rw [Nat.size_eq_bits_len] at hc
  rw [show 4*n.size+4 = 2+(4*n.size+2) by omega]
  rw [token, EmitNatural.padded]
  simpa [List.append_assoc] using join hx hc

end FlatnessBits.LowHeader

namespace FlatnessBits.LowHeader
open Binary SystemFrames SystemReader Polynomial

def cost (s : Input) :=
  4*s.m.size+4+(4*s.n.size+4)+((entries s).map fee).sum+2

theorem execution (s : Input) :
    run code s.encode (cost s) = some ((SystemStream.layout s).flatMap LowField.token, cost s) := by
  have h := header 0 9 (Or.inl ⟨rfl, rfl⟩) s.m (natural s.n ++ (entries s).flatMap rational) []
  have g := header 9 18 (Or.inr ⟨rfl, rfl⟩) s.n ((entries s).flatMap rational)
    ((LowField.token (.mag s.m 0)).reverse ++ [])
  have e := ProgramChain.join h g (read_all (entries s) _)
  rw [cost, show 4*s.m.size+4+(4*s.n.size+4)+((entries s).map fee).sum+2 =
      ((entries s).map fee).sum+2+(4*s.m.size+4+(4*s.n.size+4)) by omega]
  simpa only [run, encode, SystemStream.layout, List.flatMap_cons, List.flatMap_assoc,
    entry, List.reverse_append, List.reverse_reverse, List.append_nil, List.append_assoc] using e

theorem linear (s : Input) : cost s ≤ 7*s.encode.length+2 := by
  have hc (qs : List ℚ) : (qs.map fee).sum ≤ 7*(qs.flatMap rational).length := by
    induction qs with
    | nil => exact le_rfl
    | cons q qs ih =>
      rw [List.map_cons, List.sum_cons, List.flatMap_cons, List.length_append,
        rational_length, EncodingSize.rational_eq, fee]
      omega
  have := hc (entries s)
  rw [cost, encode, List.length_append, List.length_append, natural_length, natural_length]
  omega

def machine : BitRoutine := ⟨code, fun l ↦ 7*l+2, 7*X+2, fun _ ↦ by simp⟩

theorem computed (s : Input) :
    IndexedCode.compute machine s.encode =
      some ((SystemStream.layout s).flatMap LowField.token, cost s) := by
  rw [IndexedCode.compute, IndexedCode.exact_run]
  exact run_mono (execution s) (linear s)

/-- Drop-in replacement of the typed system writer on an existing
encoded system. This does not assume that new systems are already
encoded in the recursive solver. -/
theorem agrees (s : Input) (acc : Bits) (t : ℕ) :
    ∃ ys c u, IndexedCode.compute machine s.encode = some (ys, c) ∧
      LowTable.header s (acc, t) = (ys.reverse ++ acc, t+u) ∧
      ys.length < c ∧ c ≤ 7*s.encode.length+2 ∧ u ≤ 4*ys.length := by
  obtain ⟨u, hu, _, hv⟩ := LowTable.header_ok s
  have he := execution s
  obtain ⟨_, _, hl⟩ := cost_bounds he
  exact ⟨_, _, u, computed s, hu _, by simpa using hl, linear s, hv⟩

end FlatnessBits.LowHeader
