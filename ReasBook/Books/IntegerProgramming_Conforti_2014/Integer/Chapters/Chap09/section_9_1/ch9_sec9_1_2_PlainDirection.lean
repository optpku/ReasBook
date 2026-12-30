/-
Authors: Ziyu Wang, Zaiwen Wen
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: TropicalFatFish/ReasBook-integer-programming@d380aaa277a7a97379616d8bd2809e751c1052f4:ReasBook/Books/IntegerProgramming_Conforti_2014/README.md (Confirmed formalization attribution).
Attribution scope: project formalization contributors, confirmed by the submitter on 2026-11-04.
-/

/- Released under Apache 2.0 license as described in the file LICENSE. -/
import IntegerProgramming_Conforti_2014.Integer.Chapters.Chap09.section_9_1.ch9_sec9_1_2_PlainFrame

/-! Cost of reading and re-framing a direction for projection. The bound
also holds for every accepted nonminimal input (including negative zero).
Only the canonical encoding goes into the extrema program. -/
namespace FlatnessBits.PlainDirection
open SignedTape ReadSystem

theorem payload_size (bs : Bits) : (bs.foldr Nat.bit 0).size ≤ bs.length := by
  induction bs with
  | nil => exact le_rfl
  | cons b bs ih =>
    rw [List.foldr_cons, List.length_cons]
    by_cases h : Nat.bit b (bs.foldr Nat.bit 0) = 0
    · simp [h]
    · rw [Nat.size_bit h]
      omega

theorem encoded (w : Word) : (integer (value w)).length ≤ (put w).length := by
  have h := payload_size w.2
  obtain ⟨b,bs⟩ := w
  cases b <;> simp [integer, value, put, SystemFrames.frame_length, natural_length] at h ⊢ <;>
    omega

theorem digits {n : ℕ} (ws : Fin n → Word) :
    (vector (value ∘ ws)).length ≤ (tape ws).length := by
  have h (l : List Word) :
      ((l.map value).flatMap integer).length ≤ (l.flatMap put).length := by
    induction l with
    | nil => exact le_rfl
    | cons a l ih =>
      rw [List.map_cons, List.flatMap_cons, List.flatMap_cons, List.length_append,
        List.length_append]
      exact Nat.add_le_add (encoded a) ih
  simpa only [vector, tape, List.map_ofFn] using h (List.ofFn ws)

theorem read_cost {n : ℕ} {xs tail : Bits} {u : ℕ} {d : Fin n → ℤ}
    (h : many CompactSigned.int n xs = some (d, tail, u)) : (vector d).length ≤ u := by
  rw [CompactSigned.int_eq, ← DirectPath.int_eq, ← many_value] at h
  obtain ⟨⟨ws,zs,t⟩,he,hg⟩ := Option.map_eq_some_iff.mp h
  cases hg
  obtain ⟨_,rfl⟩ := (many_iff _ _ _ _).mp he
  have := SignedTape.size ws
  exact (digits ws).trans (by omega)

end FlatnessBits.PlainDirection

namespace FlatnessBits.PlainDirection
open LowBuffer SystemReader
open PlainTape (wrapField header Written)
open QueueFields (Output)

def prefixWord {n : ℕ} (d : Fin n → ℤ) := wrapField (each PlainTape.signed d) ([],0)
def write (s : Input) (d : Fin s.n → ℤ) : Output :=
  let a := header s (prefixWord d)
  WireJoin.move a.1 [] a.2

theorem prefix_ok {n : ℕ} (d : Fin n → ℤ) :
    PlainTape.Sealed (each PlainTape.signed d) (vector d) ([],0) (prefixWord d) :=
  PlainTape.sealed (PlainTape.visit PlainTape.int_ok d) _

theorem written (s : Input) (d : Fin s.n → ℤ) :
    let a := header s (prefixWord d)
    let z := write s d
    let xs := Binary.frame (vector d) ++ s.encode
    PlainTape.Trace (prefixWord d) a ∧
    z.1 = xs ∧
    run BitRoutine.reverse.code a.1 (BitRoutine.reverse.fuel a.1.length) = some (xs, z.2-a.2) ∧
    5*xs.length+3 ≤ z.2 ∧ z.2 ≤ 20*(vector d).length+8*s.encode.length+13 := by
  have h := prefix_ok d
  have hp := h.bounds
  obtain ⟨t,ht,hl,hu⟩ := (PlainTape.header_ok s).cost
  refine ⟨(PlainTape.header_ok s).trace _, ?_⟩
  dsimp only
  rw [WireJoin.reverse_execution]
  simp only [write, ht, h.output, List.append_nil, WireJoin.move_eq, List.reverse_append,
    List.reverse_reverse, List.length_append, List.length_reverse, SystemFrames.frame_length,
    List.length_nil, Option.some.injEq, Prod.mk.injEq] at hp ⊢
  exact ⟨True.intro,⟨True.intro,by omega⟩,by omega,by omega⟩

end FlatnessBits.PlainDirection
