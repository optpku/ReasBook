/-
Authors: Ziyu Wang, Zaiwen Wen
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: TropicalFatFish/ReasBook-integer-programming@d380aaa277a7a97379616d8bd2809e751c1052f4:ReasBook/Books/IntegerProgramming_Conforti_2014/README.md (Confirmed formalization attribution).
Attribution scope: project formalization contributors, confirmed by the submitter on 2026-11-04.
-/

/- Released under Apache 2.0 license as described in the file LICENSE. -/
import IntegerProgramming_Conforti_2014.Integer.Chapters.Chap09.section_9_1.ch9_sec9_1_2_PlainTape

namespace FlatnessBits.PlainTape
open LowBuffer Binary LiftPath
open QueueFields (Output)
variable {k n : ℕ}

def path : {j : ℕ} → LiftPath.Path k j → Writer
  | _, .stop => id
  | _, .step D o rest => path rest ∘ LowTable.table signed D o

theorem path_ok (p : LiftPath.Path k n) : Written (path p) (ResidualPath.encode p) := by
  rw [← QueuePathWriter.data]
  induction p with
  | stop => exact skip
  | step D o rest ih =>
    rw [path, QueuePathWriter.fields, List.flatMap_append]
    exact join (grid int_ok D o) ih

def extra (o : Option Bits) := enclose (o.getD []) ∘ put [o.isSome]
def body (r : Residual k) := extra r.ellipsoid ∘ path r.path

theorem extra_ok (o : Option Bits) : Written (extra o) (ResidualFrame.pack o) :=
  join (bit _) (chunk _)

theorem body_ok (r : Residual k) :
    Written (body r) (ResidualPath.encode r.path ++ ResidualFrame.pack r.ellipsoid) :=
  join (path_ok _) (extra_ok _)

/-- Flush the reversed stack once. The previous packet never enters the reversal. -/
def finish (f : Writer) : Output :=
  let a := f ([],0)
  WireJoin.move a.1 [] a.2

structure Flush (f : Writer) (xs : Bits) : Prop where
  input : Trace ([],0) (f ([],0))
  output : (finish f).1 = xs
  execution : run BitRoutine.reverse.code (f ([],0)).1
    (BitRoutine.reverse.fuel (f ([],0)).1.length) =
      some (xs, (finish f).2 - (f ([],0)).2)
  bounds : 5*xs.length+3 ≤ (finish f).2 ∧ (finish f).2 ≤ 8*xs.length+3

theorem flushed {f : Writer} {xs : Bits} (h : Written f xs) : Flush f xs := by
  obtain ⟨t, ht, hl, hu⟩ := h.cost
  refine ⟨h.trace _, ?_, ?_, ?_⟩
  · simp [finish, ht, WireJoin.move_eq]
  · rw [WireJoin.reverse_execution]
    simp [finish, ht, WireJoin.move_eq]
    omega
  · simp only [finish, ht, WireJoin.move_eq, List.append_nil, List.length_reverse,
      List.length_nil, Nat.zero_add]
    constructor <;> omega

def wrapField (f : Writer) : Writer := fun a ↦
  let v := finish f
  enclose v.1 (a.1, a.2+v.2)

structure Sealed (f : Writer) (xs : Bits) (a b : Output) : Prop where
  inner : Flush f xs
  outer : Trace (a.1,a.2+(finish f).2) b
  output : b.1 = (frame xs).reverse ++ a.1
  charge : b.2 = a.2+(finish f).2+(3*xs.length+3)
  bounds : a.2+4*(frame xs).length ≤ b.2 ∧ b.2 ≤ a.2+6*(frame xs).length

theorem sealed {f : Writer} {xs : Bits} (h : Written f xs) (a : Output) :
    Sealed f xs a (wrapField f a) := by
  have hf := flushed h
  have hc : wrapField f a = ((frame xs).reverse ++ a.1, a.2+(finish f).2+(3*xs.length+3)) := by
    simp only [wrapField, hf.output, enclose, framed]
  refine ⟨hf, (chunk _).trace _, by rw [hc], by rw [hc], ?_⟩
  have := hf.bounds
  rw [hc, SystemFrames.frame_length]
  dsimp only
  omega

/-- Use a canonical producer as the source of the earlier field converter
when a consumer explicitly needs padded fields. No width is an input. -/
theorem converted (s : SystemReader.Input) :
    let a := finish (header s)
    Flush (header s) s.encode ∧
    IndexedCode.compute LowHeader.machine a.1 =
      some ((SystemStream.layout s).flatMap LowField.token, LowHeader.cost s) ∧
    a.2 + LowHeader.cost s ≤ 15*s.encode.length+5 := by
  have hf := flushed (header_ok s)
  have h := LowHeader.linear s
  have := hf.bounds
  exact ⟨hf, by rw [hf.output, LowHeader.computed], by omega⟩

end FlatnessBits.PlainTape
