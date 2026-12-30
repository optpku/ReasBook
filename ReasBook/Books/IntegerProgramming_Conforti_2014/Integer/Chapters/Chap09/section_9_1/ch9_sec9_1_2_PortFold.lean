/-
Authors: Ziyu Wang, Zaiwen Wen
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: TropicalFatFish/ReasBook-integer-programming@d380aaa277a7a97379616d8bd2809e751c1052f4:ReasBook/Books/IntegerProgramming_Conforti_2014/README.md (Confirmed formalization attribution).
Attribution scope: project formalization contributors, confirmed by the submitter on 2026-11-04.
-/

/- Released under Apache 2.0 license as described in the file LICENSE. -/
import IntegerProgramming_Conforti_2014.Integer.Chapters.Chap09.section_9_1.ch9_sec9_1_2_PortLast
import IntegerProgramming_Conforti_2014.Integer.Chapters.Chap09.section_9_1.ch9_sec9_1_2_PortChild

namespace FlatnessBits.PortFold
open BranchTape LiftPath LayerCells LayerEngine LayerGateView LayerSummary LayerInvoice
open LayerTrail LayerFinishLog LayerTrace
open ResidualStorage (encode)
variable {k n : ℕ} {rs zs : Queue k} {bs : Bits} {v : ℕ} {e : Exit k}
variable {xs : List (Entry k)} {ps : List Parts} {p : Polynomial ℕ}

theorem stopCost (hp : ∀ l, p.eval l = (LayerPort.machine k).fuel l)
    (hs : Stop rs bs v) (hl : Last rs bs e)
    (hn : (encode rs).length + e.time bs ≤ n) (f : ℕ)
    (h : Allowed k (true :: pack rs)) :
    ∃ t, loop k (f + 2) (true :: pack rs) h = some (bs, t) ∧ t ≤ PortBound.cap k p n := by
  cases hs with
  | empty => exact ⟨7, exit h exhausted, PortBound.small _ _ _⟩
  | @found r tail out u hq _ =>
    cases hl with
    | hit ha =>
      simp only [Exit.time] at hn
      obtain ⟨⟨y, rfl⟩, t, ht, hu⟩ :=
        PortLast.found (n := n) hp (hq _ List.mem_cons_self) ha (by omega) (by omega)
      rw [enter h (busy (packed r tail)) ht, exit _ (closed y), Option.map_some]
      refine ⟨_, rfl, ?_⟩
      rw [List.length_cons] at hn
      omega

theorem total_cons (a : Entry k) (xs : List (Entry k)) (b : Parts) (ps : List Parts) :
    total (a :: xs) (b :: ps) =
      11 + a.read + 2 * a.volume + b.sum + total xs ps := by
  simp only [total, Parts.sum, List.length_cons, List.map_cons, List.sum_cons]
  omega

theorem fold (hp : ∀ l, p.eval l = (LayerPort.machine k).fuel l)
    (hr : Recorded rs xs zs ps) (hs : Stop zs bs v) (hl : Last zs bs e)
    (hn : (encode rs).length + total xs ps + e.time bs ≤ n)
    (f : ℕ) (hf : xs.length ≤ f) (h : Allowed k (true :: pack rs)) :
    ∃ t, loop k (f + 2) (true :: pack rs) h = some (bs, t) ∧
      t ≤ (xs.length + 1) * PortBound.cap k p n := by
  induction hr generalizing f with
  | done =>
    simpa only [List.length_nil, zero_add, one_mul] using
      stopCost hp hs hl (by omega) f h
  | @next r tail mid last acts ys u b rest liveQ _ he hd _ _ ih =>
    rw [List.length_cons] at hf
    cases f with
    | zero => omega
    | succ f =>
      rw [total_cons] at hn
      simp only [Entry.volume] at hn
      obtain ⟨t, ht, hu⟩ := PortChild.continuing (n := n) hp (liveQ _ List.mem_cons_self)
        hd he (by omega) (by omega) (by omega)
      have hg := busy (packed r tail)
      obtain ⟨w, hw, hw'⟩ := ih hs hl (by omega) f (by omega) (legalNext h hg ht)
      rw [enter h hg ht, hw, Option.map_some]
      refine ⟨_, rfl, ?_⟩
      rw [List.length_cons, Nat.succ_mul]
      omega

end FlatnessBits.PortFold
