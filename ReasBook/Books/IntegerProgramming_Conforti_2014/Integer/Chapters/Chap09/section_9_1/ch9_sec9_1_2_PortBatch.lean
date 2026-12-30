/-
Authors: Ziyu Wang, Zaiwen Wen
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: TropicalFatFish/ReasBook-integer-programming@d380aaa277a7a97379616d8bd2809e751c1052f4:ReasBook/Books/IntegerProgramming_Conforti_2014/README.md (Confirmed formalization attribution).
Attribution scope: project formalization contributors, confirmed by the submitter on 2026-11-04.
-/

/- Released under Apache 2.0 license as described in the file LICENSE. -/
import IntegerProgramming_Conforti_2014.Integer.Chapters.Chap09.section_9_1.ch9_sec9_1_2_PortPoint

namespace FlatnessBits.PortBatch
open BitRoutine FieldOps Binary GraphJoin FieldBranch
abbrev Pair := Bits × Bits

def pack : List Pair → Bits
  | [] => []
  | (a,b)::xs => frame a ++ (frame b ++ pack xs)

def put (p : Bits) : List Pair → Bits
  | [] => []
  | (a,b)::xs => frame (a ++ (p ++ b)) ++ put p xs

def body := together (drop.seq peek) (together peek (drop.seq (drop.seq peek)))

theorem assemble (p a b t : Bits) :
    body.Emits (frame p ++ (frame a ++ (frame b ++ t))) (a ++ (p ++ b)) :=
  concat (chain (dropped _ _) (peeked _ _))
    (concat (peeked _ _) (chain (dropped _ _) (chain (dropped _ _) (peeked _ _))))

def rest := (drop.seq drop).tail

theorem kept (p a b t : Bits) :
    rest.Emits (frame p ++ (frame a ++ (frame b ++ t))) (frame p ++ t) :=
  second p (chain (dropped _ _) (dropped _ _))

def test : BitRoutine :=
  ⟨[.pop false 1 2 2,.emit false 3,.emit true 3,.halt], fun _ => 3,
    ⟨3, by intro n; simp⟩⟩

theorem tested (t : Bits) : test.Emits t [!t.isEmpty] := by
  cases t with
  | nil => exact ⟨3,rfl⟩
  | cons b bs => cases b <;> exact ⟨3,rfl⟩

def guard := together (drop.seq test) MatrixCommit.copyBits

theorem checked (p t : Bits) :
    guard.Emits (frame p ++ t) ((!t.isEmpty) :: (frame p ++ t)) :=
  concat (chain (dropped _ _) (tested _)) (MatrixCommit.copy_spec _)

def step (next : BitRoutine) :=
  duplicate.seq (rest.tail.seq ((head true body).seq next.tail))

theorem sent {p a b t u : Bits} {next : BitRoutine}
    (h : next.Emits (frame p ++ t) u) :
    (step next).Emits (frame p ++ (frame a ++ (frame b ++ t))) (frame (a ++ (p ++ b)) ++ u) :=
  chain (dup _) (chain (second _ (kept _ _ _ _))
    (chain (first true _ (assemble _ _ _ _)) (second _ h)))

def closed : BitRoutine :=
  ⟨[.pop false 1 2 2, .halt], fun _ => 2, ⟨2,by intro n; simp⟩⟩

theorem close : closed.Emits [] [] := ⟨2, rfl⟩

theorem overflow (b : Bool) (xs : Bits) (f : ℕ) :
    run closed.code (b::xs) f = none := by
  cases f with
  | zero => rfl
  | succ f => cases f <;> cases b <;> rfl

/-- Finite control for the textbook bound on the number of children.
Stop when the batch is empty, even with unused steps. -/
def loop : ℕ → BitRoutine
  | 0 => drop.seq closed
  | i+1 => guard.seq (branch erase (step (loop i)))

theorem empty (p : Bits) (i : ℕ) : (loop i).Emits (frame p ++ []) [] := by
  cases i with
  | zero => exact chain (dropped _ _) close
  | succ i =>
    rw [loop]
    exact chain (checked _ _) (selected _ _ false ⟨1,rfl⟩)

theorem fill (p : Bits) (xs : List Pair) (i : ℕ) (h : xs.length ≤ i) :
    (loop i).Emits (frame p ++ pack xs) (put p xs) := by
  induction xs generalizing i with
  | nil => exact empty p i
  | cons x xs ih =>
    obtain ⟨a,b⟩ := x
    cases i with
    | zero => simp at h
    | succ i =>
      rw [loop,pack,put]
      refine chain (checked _ _) ?_
      have ht : (!(frame a ++ (frame b ++ pack xs)).isEmpty) = true := by
        cases a <;> rfl
      rw [ht]
      exact selected _ _ true (sent (ih i (Nat.le_of_succ_le_succ h)))

end FlatnessBits.PortBatch
