/-
Authors: Ziyu Wang, Zaiwen Wen
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: TropicalFatFish/ReasBook-integer-programming@d380aaa277a7a97379616d8bd2809e751c1052f4:ReasBook/Books/IntegerProgramming_Conforti_2014/README.md (Confirmed formalization attribution).
Attribution scope: project formalization contributors, confirmed by the submitter on 2026-11-04.
-/

/- Released under Apache 2.0 license as described in the file LICENSE. -/
import IntegerProgramming_Conforti_2014.Integer.Chapters.Chap09.section_9_1.ch9_sec9_1_2_ChildSearch

/-! The little-endian reader keeps zeros on the spare stack until
a one commits them. End of field discards only the pending zeros. -/
namespace FlatnessBits.LowField
open Binary ProgramChain
open ChildFormat (marks)

/-- State 5 reads the next delimiter. States 7 and 10 discard and
commit pending zeros, respectively. The right stack is empty at
both entry and exit of a field. -/
def code : Program :=
  [.pop false 35 1 4, .pop false 42 2 3, .emit false 0, .pop false 42 25 26,
   .pop false 42 5 6, .pop false 42 7 8, .pop false 42 21 23, .pop true 19 7 42,
   .pop false 42 9 10, .push true false 5, .pop true 11 15 42, .emit true 12,
   .emit true 13, .emit true 14, .emit true 5, .emit true 16,
   .emit true 17, .emit true 18, .emit false 10, .emit true 20,
   .emit false 0, .emit true 22, .emit false 0, .emit true 24,
   .emit true 0, .emit true 27, .emit true 28, .emit false 29,
   .emit true 29, .pop false 42 40 30, .pop false 42 31 32, .emit true 33,
   .emit true 34, .emit true 36, .emit true 37, .halt,
   .emit true 38, .emit true 39, .emit false 29, .emit true 29, .emit true 41, .emit false 2]

def zeros (n : ℕ) : Bits := List.replicate n false

def escaped (xs : Bits) := marks (marks xs)

theorem append (xs ys : Bits) : escaped (xs ++ ys) = escaped xs ++ escaped ys := by
  simp [escaped, marks]

theorem flush (n : ℕ) (tail acc : Bits) :
    Steps code ⟨10, tail, zeros n, acc⟩
      ⟨5, tail, [], (escaped (zeros n ++ [true])).reverse ++ acc⟩ (5*n+5) := by
  induction n generalizing acc with
  | zero => exact step rfl rfl (step rfl rfl (step rfl rfl (step rfl rfl (step rfl rfl stop))))
  | succ n ih =>
    have h : Steps code ⟨10, tail, zeros (n+1), acc⟩
        ⟨10, tail, zeros n, false::true::true::true::acc⟩ 5 :=
      step rfl rfl (step rfl rfl (step rfl rfl (step rfl rfl (step rfl rfl stop))))
    rw [show 5*(n+1)+5 = 5+(5*n+5) by omega]
    simpa [zeros, List.replicate_succ, escaped, marks, List.append_assoc] using join h (ih _)

theorem clear (n : ℕ) (tail acc : Bits) :
    Steps code ⟨7, tail, zeros n, acc⟩ ⟨0, tail, [], false::true::acc⟩ (n+3) := by
  induction n with
  | zero => exact step rfl rfl (step rfl rfl (step rfl rfl stop))
  | succ n ih =>
    rw [show n+1+3 = (n+3)+1 by omega]
    exact step rfl rfl ih

theorem padding (p n : ℕ) (tail acc : Bits) :
    Steps code ⟨5, frame (zeros p) ++ tail, zeros n, acc⟩
      ⟨0, tail, [], false::true::acc⟩ (4*p+n+4) := by
  induction p generalizing n with
  | zero =>
    rw [show 4*0+n+4 = (n+3)+1 by omega]
    exact step rfl rfl (clear n tail acc)
  | succ p ih =>
    have h : Steps code ⟨5, frame (zeros (p+1)) ++ tail, zeros n, acc⟩
        ⟨5, frame (zeros p) ++ tail, zeros (n+1), acc⟩ 3 :=
      step rfl rfl (step rfl rfl (step rfl rfl stop))
    rw [show 4*(p+1)+n+4 = 3+(4*p+(n+1)+4) by omega]
    exact join h (ih _)

theorem significant (xs : Bits) (hc : xs.reverse.head? ≠ some false)
    (n : ℕ) (hn : xs = [] → n = 0) (tail acc : Bits) :
    Steps code ⟨5, marks xs ++ tail, zeros n, acc⟩
      ⟨5, tail, [], (escaped (zeros n ++ xs)).reverse ++ acc⟩
      (7*xs.length+xs.count false+5*n) := by
  induction xs generalizing n acc with
  | nil =>
    rw [hn rfl]
    exact stop
  | cons b xs ih =>
    have h : xs.reverse.head? ≠ some false := by
      rw [List.reverse_cons] at hc
      cases he : xs.reverse with
      | nil => simp
      | cons u us => rw [he] at hc;exact hc
    cases b with
    | false =>
      have hne : xs = [] → n+1 = 0 := by intro e;subst xs;contradiction
      have hs : Steps code ⟨5, marks (false::xs) ++ tail, zeros n, acc⟩
          ⟨5, marks xs ++ tail, zeros (n+1), acc⟩ 3 :=
        step rfl rfl (step rfl rfl (step rfl rfl stop))
      have hz : zeros (n+1) = zeros n ++ [false] := List.replicate_succ' ..
      rw [List.length_cons, List.count_cons_self,
        show 7*(xs.length+1)+(xs.count false+1)+5*n = 3+(7*xs.length+xs.count false+5*(n+1)) by omega]
      simpa only [hz, List.append_assoc, List.singleton_append] using join hs (ih h _ hne _)
    | true =>
      have hs : Steps code ⟨5, marks (true::xs) ++ tail, zeros n, acc⟩
          ⟨10, marks xs ++ tail, zeros n, acc⟩ 2 := step rfl rfl (step rfl rfl stop)
      have he := join (join hs (flush _ _ _)) (ih h 0 (fun _ ↦ rfl) _)
      rw [List.length_cons, List.count_cons_of_ne (by decide : true ≠ false),
        show 7*(xs.length+1)+xs.count false+5*n = 2+(5*n+5)+(7*xs.length+xs.count false+5*0) by omega]
      rw [show zeros n ++ true::xs = (zeros n ++ [true]) ++ xs by simp, append]
      simpa only [show zeros 0 = [] from rfl, List.nil_append, List.reverse_append, List.append_assoc]
        using he

end FlatnessBits.LowField

namespace FlatnessBits.LowField
open Binary ProgramChain
open ChildFormat (marks split_frame)
open MagnitudeStream (Field output)

def token : Field → Bits
  | .sign b => [true, true, b]
  | .mag a p => true :: false :: frame (word (a.size+p) a)

def ticks : Field → ℕ
  | .sign _ => 5
  | .mag a p => 7*a.size+a.bits.count false+4*p+6

theorem number (x : Field) (tail acc : Bits) :
    Steps code ⟨0, token x ++ tail, [], acc⟩
      ⟨0, tail, [], (marks (output x)).reverse ++ acc⟩ (ticks x) := by
  cases x with
  | sign b =>
    cases b <;> exact step rfl rfl (step rfl rfl (step rfl rfl (step rfl rfl (step rfl rfl stop))))
  | mag a p =>
    have hc : a.bits.reverse.head? ≠ some false := by
      rcases EmitNatural.leading a with e|⟨xs, e⟩ <;> simp [e]
    have h : Steps code ⟨0, token (.mag a p) ++ tail, [], acc⟩
        ⟨5, marks a.bits ++ (frame (zeros p) ++ tail), [], acc⟩ 2 := by
      rw [token, EmitNatural.padded, split_frame, List.cons_append, List.cons_append, List.append_assoc]
      exact step rfl rfl (step rfl rfl stop)
    have d := significant a.bits hc 0 (fun _ ↦ rfl) (frame (zeros p) ++ tail) acc
    rw [Nat.size_eq_bits_len] at d
    have q := join (join h d) (padding p 0 tail _)
    rw [ticks, output, FramePair.natural_frame,
      show 7*a.size+a.bits.count false+4*p+6 =
        2+(7*a.size+a.bits.count false+5*0)+(4*p+0+4) by omega]
    simpa only [FramePair.frame_eq, escaped, marks, show zeros 0 = [] from rfl,
      List.nil_append, List.flatMap_append, List.flatMap_cons, List.flatMap_nil,
      List.reverse_append, List.append_assoc, List.append_nil, List.cons_append] using q

theorem numbers (fs : List Field) (tail acc : Bits) :
    Steps code ⟨0, fs.flatMap token ++ tail, [], acc⟩
      ⟨0, tail, [], (marks (fs.flatMap output)).reverse ++ acc⟩ (fs.map ticks).sum := by
  induction fs generalizing acc with
  | nil => exact stop
  | cons a fs ih =>
    rw [List.map_cons, List.sum_cons]
    simpa [marks, List.append_assoc] using join (number a (fs.flatMap token ++ tail) acc) (ih _)

theorem token_size (fs : List Field) :
    (fs.flatMap token).length = (fs.flatMap ChildFormat.token).length := by
  induction fs with
  | nil => rfl
  | cons f fs ih =>
    rw [List.flatMap_cons, List.flatMap_cons, List.length_append, List.length_append, ih]
    cases f <;> simp [token, ChildFormat.token, MagnitudeStream.raw, SystemFrames.frame_length]

end FlatnessBits.LowField
