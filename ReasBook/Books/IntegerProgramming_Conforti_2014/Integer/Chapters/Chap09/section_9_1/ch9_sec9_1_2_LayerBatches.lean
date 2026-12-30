/-
Authors: Ziyu Wang, Zaiwen Wen
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: TropicalFatFish/ReasBook-integer-programming@d380aaa277a7a97379616d8bd2809e751c1052f4:ReasBook/Books/IntegerProgramming_Conforti_2014/README.md (Confirmed formalization attribution).
Attribution scope: project formalization contributors, confirmed by the submitter on 2026-11-04.
-/

/- Released under Apache 2.0 license as described in the file LICENSE. -/
import IntegerProgramming_Conforti_2014.Integer.Chapters.Chap09.section_9_1.ch9_sec9_1_2_LayerOutgoing

namespace FlatnessBits.LayerBatches
open BranchTape LiftPath LayerOutgoing LayerInvoice LayerTrail LayerSummary
open ResidualStorage (encode)
variable {k : ℕ} {rs zs : Queue k} {xs : List (Entry k)} {ps : List Parts}

theorem single {r : Residual k} {p q : Parts} {a b : Pass}
    (h : Issued r rs p a) (g : Issued r rs q b) : p = q ∧ a = b := by
  obtain ⟨rfl, eq⟩ := LayerDeterminism.unique_parts h.1 g.1
  have he := g.2.1.1.1
  rw [← eq] at he
  have hc := (LayerFuel.unique h.2.1.1.1 he).2
  have hm := h.2.2.symm.trans g.2.2
  simp only [Pass.charge, hc] at hm
  have hw := Nat.add_right_cancel hm
  exact ⟨rfl, by cases a; cases b; congr⟩

/-- Pair each continuing transition with its separate output tape,
before the unvisited suffix is joined to it. -/
inductive Batches : Queue k → List (Entry k) → Queue k → List Parts → List Pass → Prop
  | nil (rs : Queue k) : Batches rs [] rs [] []
  | cons {r : Residual k} {rs zs us : Queue k} {xs : List (Entry k)} {u : ℕ}
      {p : Parts} {ps : List Parts} {a : Pass} {as : List Pass}
      (h : Issued r rs p a) (he : a.tape ++ encode rs = encode zs)
      (later : Batches zs xs us ps as) :
      Batches (r :: rs) (⟨zs, FrameCursor.cost r, u⟩ :: xs) us (p :: ps) (a :: as)

theorem unique {as bs : List Pass} (h : Batches rs xs zs ps as)
    (g : Batches rs xs zs ps bs) : as = bs := by
  induction h generalizing bs with
  | nil => cases g; rfl
  | cons ha _ _ ih =>
    cases g with
    | cons hb _ hg => rw [(single ha hb).2, ih hg]

theorem recover (h : Recorded rs xs zs ps) : ∃! as, Batches rs xs zs ps as := by
  induction h with
  | done => exact ⟨[], .nil _, fun _ h ↦ unique h (.nil _)⟩
  | next _ _ he hd _ _ ih =>
    obtain ⟨as, hg, _⟩ := ih
    obtain ⟨a, rfl, ha⟩ := split_batch hd
    exact ⟨a :: as, .cons ha he hg, fun _ h ↦ unique h (.cons ha he hg)⟩

theorem cost {as : List Pass} (h : Batches rs xs zs ps as) :
    (ps.map Parts.batch).sum = (as.map Pass.write).sum + (as.map Pass.scan).sum + xs.length ∧
    4 * (as.map Pass.volume).sum + 9 * xs.length ≤ (ps.map Parts.batch).sum := by
  induction h with
  | nil => simp
  | @cons r rs zs us xs u p ps a as ha _ _ ih =>
    obtain ⟨_, ⟨⟨_, hl, _⟩, hw, _⟩, hc⟩ := ha
    simp only [List.length_cons, List.map_cons, List.sum_cons, hc, Pass.charge]
    rw [List.length_cons] at hl
    unfold Pass.volume at *
    omega

end FlatnessBits.LayerBatches
