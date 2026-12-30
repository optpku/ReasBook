/-
Authors: Ziyu Wang, Zaiwen Wen
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: TropicalFatFish/ReasBook-integer-programming@d380aaa277a7a97379616d8bd2809e751c1052f4:ReasBook/Books/IntegerProgramming_Conforti_2014/README.md (Confirmed formalization attribution).
Attribution scope: project formalization contributors, confirmed by the submitter on 2026-11-04.
-/

/- Released under Apache 2.0 license as described in the file LICENSE. -/
import IntegerProgramming_Conforti_2014.Integer.Chapters.Chap09.section_9_1.ch9_sec9_1_2_DescentBudget

namespace FlatnessBits.DescentWriter
open Binary BitRoutine FieldBranch GraphJoin FieldOps
open PortBatch (Pair pack rest checked kept closed close)

def body := together ((together peek (drop.seq peek)).seq (DescentPacket.wrap false))
  (drop.seq (drop.seq peek))

theorem assemble (p a b t : Bits) :
    body.Emits (frame p ++ (frame a ++ (frame b ++ t))) (frame (p ++ a) ++ b) :=
  concat (chain (concat (peeked _ _) (chain (dropped _ _) (peeked _ _)))
      (DescentPacket.framed _))
    (chain (dropped _ _) (chain (dropped _ _) (peeked _ _)))

def step (next : BitRoutine) :=
  duplicate.seq (rest.tail.seq ((head true body).seq next.tail))

theorem sent {p a b t u : Bits} {next : BitRoutine}
    (h : next.Emits (frame p ++ t) u) :
    (step next).Emits (frame p ++ (frame a ++ (frame b ++ t))) (frame (frame (p ++ a) ++ b) ++ u) :=
  chain (dup _) (chain (second _ (kept _ _ _ _))
    (chain (first true _ (assemble _ _ _ _)) (second _ h)))

def loop : ℕ → BitRoutine
  | 0 => drop.seq closed
  | i+1 => PortBatch.guard.seq (branch erase (step (loop i)))

theorem empty (p : Bits) (i : ℕ) : (loop i).Emits (frame p ++ []) [] := by
  cases i with
  | zero => exact chain (dropped _ _) close
  | succ i =>
    rw [loop]
    exact chain (checked _ _) (selected _ _ false ⟨1,rfl⟩)

def put (p : Bits) (xs : List Pair) :=
  xs.flatMap fun y => frame (frame (p ++ y.1) ++ y.2)

theorem fill (p : Bits) (xs : List Pair) (i : ℕ) (h : xs.length ≤ i) :
    (loop i).Emits (frame p ++ pack xs) (put p xs) := by
  induction xs generalizing i with
  | nil => exact empty p i
  | cons x xs ih =>
    obtain ⟨a,b⟩ := x
    cases i with
    | zero => simp at h
    | succ i =>
      rw [loop,pack,put,List.flatMap_cons]
      refine chain (checked _ _) ?_
      have ht : (!(frame a ++ (frame b ++ pack xs)).isEmpty) = true := by
        cases a <;> rfl
      rw [ht]
      exact selected _ _ true (sent (ih i (Nat.le_of_succ_le_succ h)))

theorem volume (p : Bits) (xs : List Pair) : (pack xs).length ≤ (put p xs).length := by
  unfold put
  induction xs with
  | nil => exact le_rfl
  | cons x xs ih =>
    obtain ⟨a,b⟩ := x
    simp only [pack,List.flatMap_cons,List.length_append,SystemFrames.frame_length]
    omega

end FlatnessBits.DescentWriter
