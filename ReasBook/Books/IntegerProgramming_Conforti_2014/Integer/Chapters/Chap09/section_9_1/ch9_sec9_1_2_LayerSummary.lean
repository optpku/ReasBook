/-
Authors: Ziyu Wang, Zaiwen Wen
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: TropicalFatFish/ReasBook-integer-programming@d380aaa277a7a97379616d8bd2809e751c1052f4:ReasBook/Books/IntegerProgramming_Conforti_2014/README.md (Confirmed formalization attribution).
Attribution scope: project formalization contributors, confirmed by the submitter on 2026-11-04.
-/

/- Released under Apache 2.0 license as described in the file LICENSE. -/
import IntegerProgramming_Conforti_2014.Integer.Chapters.Chap09.section_9_1.ch9_sec9_1_2_LayerInvoice

/-! Exact queue traversal costs in the current solver. Each successive
part is tied to the particular head, suffix, and emitted children. -/
namespace FlatnessBits.LayerSummary
open LiftPath BranchTape LayerTrail LayerInvoice LayerTrace LayerStartTrace
open ResidualStorage (encode)
variable {k : ℕ}

inductive Recorded : Queue k → List (Entry k) → Queue k → List Parts → Prop
  | done (rs) : Recorded rs [] rs []
  | next {r : Residual k} {rs zs us : Queue k} {xs : List (Entry k)} {ys : Bits}
      {u : ℕ} {p : Parts} {ps : List Parts}
      (hl : live (r :: rs)) (hv : LayerMove.serve r rs hl = some (.inr ys, u))
      (he : ys ++ encode rs = encode zs)
      (hd : Details r rs ys p) (ht : u = p.sum) (later : Recorded zs xs us ps) :
      Recorded (r :: rs) (⟨zs, FrameCursor.cost r, u⟩ :: xs) us (p :: ps)

def total (xs : List (Entry k)) (ps : List Parts) :=
  18 * xs.length + (xs.map Entry.read).sum + 2 * (xs.map Entry.volume).sum +
    2 * (ps.map Parts.input).sum + (ps.map Parts.ellipsoid).sum +
    2 * (ps.map Parts.output).sum + (ps.map Parts.parse).sum +
    (ps.map Parts.project).sum + (ps.map Parts.batch).sum

theorem expanded {rs zs : Queue k} {xs : List (Entry k)} (h : Trail rs xs zs) :
    ∃ ps, Recorded rs xs zs ps ∧ ps.length = xs.length ∧ bill xs = total xs ps := by
  induction h with
  | nil => exact ⟨[], .done _, rfl, rfl⟩
  | cons hl hv he _ ih =>
    obtain ⟨ps, hr, hm, hb⟩ := ih
    obtain ⟨p, hd, ht⟩ := charged _ _ hl hv
    refine ⟨_, .next hl hv he hd ht hr, by simp [hm], ?_⟩
    rw [bill_cons, hb, ht]
    simp only [total, Parts.sum, List.length_cons, List.map_cons, List.sum_cons]
    omega

theorem full {rs : Queue k} {xs : List (Entry k)} {bs : Bits} {v : ℕ}
    (h : After rs xs bs v) :
    (xs = [] ∧ ∃ u, @ReturnControl.seed LayerFeed.driver k rs = some (.inl bs, u) ∧
      v = u + 2 + (2 * bs.length + 3)) ∨
    ∃ zs ps u w, @ReturnControl.seed LayerFeed.driver k rs = some (.inr (encode rs), u) ∧
      Recorded rs xs zs ps ∧ ps.length = xs.length ∧ Stop zs bs w ∧
      v = u + 2 + (total xs ps + w) := by
  cases h with
  | leaf he _ => exact .inl ⟨rfl, _, he, rfl⟩
  | queued he _ hp hf =>
    obtain ⟨ps, hr, hm, hb⟩ := expanded hp
    exact .inr ⟨_, ps, _, _, he, hr, hm, hf, by rw [hb]⟩

end FlatnessBits.LayerSummary
