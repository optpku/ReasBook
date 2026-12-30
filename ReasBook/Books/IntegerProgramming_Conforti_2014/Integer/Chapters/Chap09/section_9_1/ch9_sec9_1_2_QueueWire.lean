/-
Authors: Ziyu Wang, Zaiwen Wen
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: TropicalFatFish/ReasBook-integer-programming@d380aaa277a7a97379616d8bd2809e751c1052f4:ReasBook/Books/IntegerProgramming_Conforti_2014/README.md (Confirmed formalization attribution).
Attribution scope: project formalization contributors, confirmed by the submitter on 2026-11-04.
-/

/- Released under Apache 2.0 license as described in the file LICENSE. -/
import IntegerProgramming_Conforti_2014.Integer.Chapters.Chap09.section_9_1.ch9_sec9_1_2_QueueClockInput
import IntegerProgramming_Conforti_2014.Integer.Chapters.Chap09.section_9_1.ch9_sec9_1_2_QueueUnpack

/-! A fixed program handles both terminal and live queue frames.  The clock
is part of the input, never a sequence of instructions compiled per visit. -/
namespace FlatnessBits.QueueWire
open Binary Polynomial ProgramChain QueueClockInput QueueLayout LiftPath

def pre : Program :=
  [.pop false 0 0 1, .pop false 0 2 4, .push false false 3, .push false true 8,
   .emit true 5, .emit true 6, .emit false 7, .halt]

def select (a : BitRoutine) : BitRoutine where
  code := pre ++ a.code.map (shift pre.length)
  fuel := fun l ↦ a.fuel l + 6
  polynomial := by
    obtain ⟨p, h⟩ := a.polynomial
    exact ⟨p + 6, fun i ↦ by simp [h]⟩

theorem terminal (a : BitRoutine) : (select a).Emits (frame [true]) (frame [true]) := by
  exact ⟨6, run_mono (f := 6) rfl (Nat.le_add_left _ _)⟩

theorem active {a : BitRoutine} {x y : Bits}
    (h : a.Emits (true :: false :: x) y) : (select a).Emits (true :: false :: x) y := by
  obtain ⟨t, ht⟩ := h
  have hh : Steps (select a).code ⟨0, true :: false :: x, [], []⟩
      ⟨8, true :: false :: x, [], []⟩ 4 := by
    exact step (i := .pop false 0 0 1) rfl rfl (step (i := .pop false 0 2 4) rfl rfl
      (step (i := .push false false 3) rfl rfl (step (i := .push false true 8) rfl rfl stop)))
  unfold run at ht
  rw [← relocated pre] at ht
  exact ⟨t + 4, run_mono (hh ht) (Nat.add_le_add (le_refl _) (by decide : 4 ≤ 6))⟩

def machine (k w : ℕ) := (header w).seq (select (stage w k))

theorem stop (k : ℕ) (ticks : Bits) :
    (machine k ticks.length).Emits (wire ticks []) (frame [true]) :=
  BitRoutine.chain (a := header ticks.length) ⟨_, QueueClockInput.empty ticks⟩ (terminal _)

theorem system_read {ticks ys : Bits} {d : ℕ} (hd : QueueDebit.debit ticks = some (ys, d))
    (s : SystemReader.Input) (k : ℕ) (hn : s.n ≤ k) (tail : Bits) :
    (machine k ticks.length).Emits (wire ticks (s.encode ++ tail)) (output ys s tail) := by
  have hx : s.encode ++ tail = natural s.m ++ (natural s.n ++ fields s tail) := by
    rw [SystemFrames.encode]
    simp only [fields, SystemFrames.entries, entries, rhs, QueueBlocks.data,
      List.flatMap_append, List.append_assoc]
  have he := stage_emits ys s k hn tail
  rw [(BorrowCost.single hd).1] at he
  rw [hx]
  have hdr := live_header hd s.m (natural s.n ++ fields s tail)
  refine BitRoutine.chain (a := header ticks.length) ⟨_, hdr⟩ ?_
  have he' : (stage ticks.length k).Emits
      (frame (QueueHeader.output ys s.m) ++ (natural s.n ++ fields s tail))
      (output ys s tail) := by
    simpa only [QueuePair.header, List.append_assoc] using he
  exact active he'

theorem record {k : ℕ} {ticks ys : Bits} {d : ℕ} (hd : QueueDebit.debit ticks = some (ys, d))
    (r : Residual k) (tail : Bits) :
    (machine k ticks.length).Emits (wire ticks (ResidualStorage.record r ++ tail))
      (output ys r.s (suffixOf r tail)) := by
  simpa only [ResidualStorage.record, suffixOf, List.append_assoc] using
    system_read hd r.s k r.path.dimension (suffixOf r tail)

/-- Move the two data words into the single input expected by the program.
The first call reverses the clock and the second consumes the two stacks.
Both time components are returned by the respective executions. -/
def prepare (ticks xs : Bits) : Bits × ℕ :=
  let r := RoutineRun.run BitRoutine.reverse ticks ⟨_, BitRoutine.rev ticks⟩
  let z := (execute QueueFields.code (2 * (r.1.length + xs.length) + 3)
    ⟨0, r.1, xs, []⟩).get (by rw [QueueFields.execution]; rfl)
  (z.1, r.2 + z.2)

theorem prepared (ticks xs : Bits) :
    prepare ticks xs = (wire ticks xs, 6 * ticks.length + 2 * xs.length + 6) := by
  have hr : RoutineRun.run BitRoutine.reverse ticks ⟨_, BitRoutine.rev ticks⟩ =
      (ticks.reverse, 4 * ticks.length + 3) :=
    RoutineRun.exact_run _ (FrameReverse.execution ticks)
  simp only [prepare, hr, QueueFields.execution, Option.get_some, wire,
    Prod.mk.injEq]
  rw [List.length_reverse]
  exact ⟨rfl, by omega⟩

def resume (k : ℕ) (ticks xs : Bits) := do
  let a := machine k ticks.length
  let (input, c) := prepare ticks xs
  let (z, t) ← run a.code input (a.fuel input.length)
  let (head, u) ← QueueUnpack.read k ticks z
  return (head, c + (t + u))

def Controls (k w : ℕ) (p : Polynomial ℕ) : Prop :=
  ∀ (ticks : Bits), ticks.length = w → ∀ xs z a u,
    (machine k w).Emits (wire ticks xs) z →
    QueueUnpack.read k ticks z = some (a, u) → u ≤ QueueUnpack.budget.eval z.length →
    ∃ t, resume k ticks xs = some (a, t) ∧ t ≤ p.eval xs.length

theorem uniform (k w : ℕ) : ∃ p, Controls k w p := by
  obtain ⟨p, hp⟩ := (machine k w).polynomial
  refine ⟨(C (6 * w) + 2 * X + 6) + (p + QueueUnpack.budget.comp p).comp (C w + X), ?_⟩
  intro ticks hw xs z a u hm hr hb
  obtain ⟨t, ht, ho, he⟩ := BitRoutine.measured hm
  refine ⟨6 * w + 2 * xs.length + 6 + (t + u), ?_, ?_⟩
  · simp only [resume, prepared, hw, ht, Option.bind_eq_bind, Option.bind_some, hr, Option.pure_def]
  · have hl : w + xs.length = (wire ticks xs).length := by
      rw [wire, List.length_append, List.length_reverse, hw]
    rw [eval_add, eval_add, eval_add, eval_C, eval_mul, eval_ofNat, eval_X, eval_ofNat,
      eval_comp, eval_add (p := C w), eval_C, eval_X, hl, eval_add, eval_comp, hp]
    exact Nat.add_le_add_left (Nat.add_le_add he (hb.trans (evalMono _ (ho.le.trans he)))) _

theorem finish {k w : ℕ} {ticks : Bits} {p : Polynomial ℕ}
    (hp : Controls k w p) (hw : ticks.length = w) :
    ∃ t, resume k ticks [] = some (none, t) ∧ t ≤ p.eval 0 := by
  subst w
  apply hp ticks rfl [] _ _ 5 (stop k ticks) (QueueUnpack.empty k ticks)
  change 5 ≤ QueueUnpack.budget.eval 3
  simp only [QueueUnpack.budget, eval_add, eval_mul, eval_X, eval_ofNat]
  omega

theorem pending {k w : ℕ} {ticks ys : Bits} {d : ℕ} {p : Polynomial ℕ}
    (hp : Controls k w p) (hw : ticks.length = w)
    (hd : QueueDebit.debit ticks = some (ys, d)) (r : Residual k) (tail : Bits) :
    ∃ t, resume k ticks (ResidualStorage.record r ++ tail) = some (some (ys, r, tail), t) ∧
      t ≤ p.eval (ResidualStorage.record r ++ tail).length := by
  subst w
  obtain ⟨u, hu, bu⟩ := QueueUnpack.recover (BorrowCost.single hd).1 r tail
  exact hp ticks rfl _ _ _ _ (record hd r tail) hu bu

end FlatnessBits.QueueWire
