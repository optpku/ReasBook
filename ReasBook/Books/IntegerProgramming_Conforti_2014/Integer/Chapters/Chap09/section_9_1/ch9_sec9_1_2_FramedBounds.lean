/-
Authors: Ziyu Wang, Zaiwen Wen
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: TropicalFatFish/ReasBook-integer-programming@d380aaa277a7a97379616d8bd2809e751c1052f4:ReasBook/Books/IntegerProgramming_Conforti_2014/README.md (Confirmed formalization attribution).
Attribution scope: project formalization contributors, confirmed by the submitter on 2026-11-04.
-/

/- Released under Apache 2.0 license as described in the file LICENSE. -/
import IntegerProgramming_Conforti_2014.Integer.Chapters.Chap09.section_9_1.ch9_sec9_1_2_FramedQueue

/-! Each recursive read sees the full current queue.  After a branch its
entire encoded length is covered by that branch's already executed writer.
The reference time is used only as an upper bound, never as a returned charge. -/
namespace FlatnessBits.FramedBounds
open Polynomial BranchTape LiftPath ResidualStorage QueueLedger FramedQueue
variable {k w : ℕ} {ticks ys : Bits} {rs : Queue k} {r : Residual k} {a : TapeEnd.Answer k}
  {u g d : ℕ} {vs : List Visit} {ls : List Reading} {p : Polynomial ℕ}

open QueueWire (Controls)

theorem single (hp : Controls k w p) (hw : ticks.length = w)
    (hd : QueueDebit.debit ticks = some (ys, d))
    (hg : QueueWire.resume k ticks (encode (r :: rs)) = some (some (ys, r, encode rs), g)) :
    g ≤ p.eval (encode (r :: rs)).length := by
  obtain ⟨v, hv, hb⟩ := QueueWire.pending hp hw hd r (encode rs)
  change QueueWire.resume k ticks (encode (r :: rs)) = _ at hv
  rw [hg] at hv
  exact (Prod.mk.inj (Option.some.inj hv)).2.symm ▸ hb

theorem lengths (h : Trace ticks rs a u vs ls) (hp : Controls k w p)
    (hw : ticks.length = w) :
    ∀ e ∈ ls, e.bits ≤ max (encode rs).length u ∧ e.steps ≤ p.eval e.bits := by
  induction h with
  | empty hg =>
    obtain ⟨t, ht, hb⟩ := QueueWire.finish hp hw
    rw [hg] at ht
    obtain ⟨_, rfl⟩ := Prod.mk.inj (Option.some.inj ht)
    intro e he
    rw [List.mem_singleton.mp he]
    exact ⟨Nat.zero_le _, hb⟩
  | found hd _ hg _ =>
    intro e he
    rw [List.mem_singleton.mp he]
    exact ⟨le_max_left _ _, single hp hw hd hg⟩
  | @step ticks ys r rs ts a d i t g u vs ls hd _ hg _ _ ih =>
    intro e he
    rcases List.mem_cons.mp he with rfl | he
    · exact ⟨le_max_left _ _, single hp hw hd hg⟩
    obtain ⟨hl, hc⟩ := ih ((BorrowCost.single hd).1.trans hw) e he
    have hz := written ts rs
    exact ⟨hl.trans (le_trans (max_le (by omega) (by omega)) (le_max_right _ _)), hc⟩

theorem subtotal (h : Trace ticks rs a u vs ls) (hp : Controls k w p)
    (hw : ticks.length = w) :
    cost vs ls ≤ u + ls.length * p.eval (max (encode rs).length u) := by
  refine Nat.add_le_add (visits h).2 ?_
  have he := lengths h hp hw
  clear h
  induction ls with
  | nil => simp
  | cons e ls ih =>
    obtain ⟨hl, hc⟩ := he e (by simp)
    rw [List.length_cons, Nat.succ_mul, Nat.add_comm (ls.length * _), List.map_cons, List.sum_cons]
    exact Nat.add_le_add (hc.trans (evalMono _ hl)) (ih fun x hx ↦ he x (List.mem_cons_of_mem _ hx))

theorem budget (h : History ticks rs a u vs ys) (hp : Controls k w p)
    (hw : ticks.length = w) :
    ∃ t, process k ticks (encode rs) = some (a, t) ∧
      t ≤ u + (CounterBits.value ticks + 1) * p.eval (max (encode rs).length u) := by
  obtain ⟨ls, hl⟩ := replay h
  refine ⟨_, executed hl, (subtotal hl hp hw).trans (Nat.add_le_add_left
    (Nat.mul_le_mul_right _ ?_) _)⟩
  have hc := (debit h).1
  rw [(visits hl).1]
  split <;> omega

end FlatnessBits.FramedBounds
