/-
Authors: Ziyu Wang, Zaiwen Wen
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: TropicalFatFish/ReasBook-integer-programming@d380aaa277a7a97379616d8bd2809e751c1052f4:ReasBook/Books/IntegerProgramming_Conforti_2014/README.md (Confirmed formalization attribution).
Attribution scope: project formalization contributors, confirmed by the submitter on 2026-11-04.
-/

/- Released under Apache 2.0 license as described in the file LICENSE. -/
import IntegerProgramming_Conforti_2014.Integer.Chapters.Chap09.section_9_1.ch9_sec9_1_2_RowCarry

/-! Splice a dimension-dependent constant matrix into the output and
replicate a single bound. The variable input is consumed on the two
stacks without passing intermediate strings back to the caller. -/
namespace FlatnessBits.BoxSegments
open Binary ProgramChain

def link (pre p : Program) := pre ++ p.map (shift pre.length)

private theorem continueAt {pre p : Program} {x y a b : Bits} {n t f : ℕ}
    (h : Steps (link pre p) ⟨0, x, [], []⟩ ⟨pre.length, y, [], a.reverse⟩ n)
    (hp : run p y f = some (b, t)) : run (link pre p) x (f + n) = some (a ++ b, t + n) := by
  apply h
  have he := SignBranch.write_prefix a.reverse hp
  rw [List.reverse_reverse, ← relocated pre] at he
  exact he

def literal : Bits → Program → Program
  | [], p => p
  | b :: bs, p => link [.emit b 1] (literal bs p)

theorem literal_run (a : Bits) {p : Program} {x y : Bits} {f t : ℕ}
    (h : run p x f = some (y, t)) :
    run (literal a p) x (f + a.length) = some (a ++ y, t + a.length) := by
  induction a with
  | nil => exact h
  | cons b bs ih =>
    have hs : Steps (link [.emit b 1] (literal bs p)) ⟨0, x, [], []⟩ ⟨1, x, [], [b]⟩ 1 :=
      step (i := .emit b 1) rfl rfl stop
    have he := continueAt (pre := [.emit b 1]) (p := literal bs p) (a := [b]) hs ih
    exact he

def strip : Program :=
  [.pop false 4 4 1, .pop false 4 2 3, .emit false 0, .emit true 0]

private theorem unframe (p : Program) (x y acc : Bits) :
    Steps (link strip p) ⟨0, frame x ++ y, [], acc⟩ ⟨4, y, [], x.reverse ++ acc⟩ (3 * x.length + 1) := by
  induction x generalizing acc with
  | nil => exact step (i := .pop false 4 4 1) rfl rfl stop
  | cons b bs ih =>
    rw [List.reverse_cons, List.append_assoc, List.singleton_append, List.length_cons,
      show 3 * (bs.length + 1) + 1 = 3 * bs.length + 1 + 3 by omega]
    refine step (i := .pop false 4 4 1) rfl rfl ?_
    refine step (i := .pop false 4 2 3) rfl rfl ?_
    cases b
    · exact step (i := .emit false 0) rfl rfl (ih _)
    · exact step (i := .emit true 0) rfl rfl (ih _)

theorem strip_run (a : Bits) {p : Program} {x y : Bits} {f t : ℕ}
    (h : run p x f = some (y, t)) :
    run (link strip p) (frame a ++ x) (f + (3 * a.length + 1)) = some (a ++ y, t + (3 * a.length + 1)) := by
  have hs := unframe p a x []
  rw [List.append_nil] at hs
  exact continueAt hs h

def copier : Program :=
  [.pop false 5 1 2, .emit false 3, .emit true 4, .push true false 0, .push true true 0,
   .pop true 8 6 7, .push false false 5, .push false true 5]

private theorem back (p : Program) (r l a : Bits) :
    Steps (link copier p) ⟨5, l, r, a⟩ ⟨8, r.reverse ++ l, [], a⟩ (2 * r.length + 1) := by
  induction r generalizing l with
  | nil => exact step (i := .pop true 8 6 7) rfl rfl stop
  | cons b bs ih =>
    rw [List.reverse_cons, List.append_assoc, List.singleton_append, List.length_cons,
      show 2 * (bs.length + 1) + 1 = 2 * bs.length + 1 + 2 by omega]
    refine step (i := .pop true 8 6 7) rfl rfl ?_
    cases b
    · exact step (i := .push false false 5) rfl rfl (ih _)
    · exact step (i := .push false true 5) rfl rfl (ih _)

private theorem forward (p : Program) (x a : Bits) :
    Steps (link copier p) ⟨0, x, a, a⟩
      ⟨5, [], x.reverse ++ a, x.reverse ++ a⟩ (3 * x.length + 1) := by
  induction x generalizing a with
  | nil => exact step (i := .pop false 5 1 2) rfl rfl stop
  | cons b bs ih =>
    rw [List.reverse_cons, List.append_assoc, List.singleton_append, List.length_cons,
      show 3 * (bs.length + 1) + 1 = 3 * bs.length + 1 + 3 by omega]
    refine step (i := .pop false 5 1 2) rfl rfl ?_
    cases b
    · exact step (i := .emit false 3) rfl rfl (step (i := .push true false 0) rfl rfl (ih _))
    · exact step (i := .emit true 4) rfl rfl (step (i := .push true true 0) rfl rfl (ih _))

def copies : ℕ → Program
  | 0 => [.halt]
  | k + 1 => link copier (copies k)

theorem copies_run (k : ℕ) (x : Bits) :
    run (copies k) x (1 + k * (5 * x.length + 2)) =
      some ((List.replicate k x).flatten, 1 + k * (5 * x.length + 2)) := by
  induction k with
  | zero => rw [Nat.zero_mul]; rfl
  | succ k ih =>
    have hf := forward (copies k) x []
    have hb := back (copies k) x.reverse [] x.reverse
    rw [List.append_nil] at hf
    rw [List.reverse_reverse, List.append_nil, List.length_reverse] at hb
    rw [List.replicate_succ, List.flatten_cons, Nat.succ_mul,
      show 1 + (k * (5 * x.length + 2) + (5 * x.length + 2)) =
        1 + k * (5 * x.length + 2) + (3 * x.length + 1 + (2 * x.length + 1)) by omega]
    exact continueAt (join hf hb) ih

end FlatnessBits.BoxSegments
