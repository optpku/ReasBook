/-
Authors: Ziyu Wang, Zaiwen Wen
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: TropicalFatFish/ReasBook-integer-programming@d380aaa277a7a97379616d8bd2809e751c1052f4:ReasBook/Books/IntegerProgramming_Conforti_2014/README.md (Confirmed formalization attribution).
Attribution scope: project formalization contributors, confirmed by the submitter on 2026-11-04.
-/

/- Released under Apache 2.0 license as described in the file LICENSE. -/
import IntegerProgramming_Conforti_2014.Integer.Chapters.Chap09.section_9_1.ch9_sec9_1_2_LayerTask

namespace FlatnessBits.LayerRequests
open BranchTape LiftPath LayerCells LayerTask LayerTrail LayerChild
open ResidualStorage (encode)
variable {k : ℕ} {rs zs : Queue k} {bs : Bits} {i : ℕ}
local instance : ReturnControl.Driver := LayerFeed.driver

theorem terminal {v : ℕ} {e : LayerFinishLog.Exit k}
    (hf : LayerTrace.Stop rs bs v) (hl : LayerFinishLog.Last rs bs e) :
    ∃ j ≤ 1, Route rs j bs := by
  cases hf with
  | empty => exact ⟨0, by decide, .empty⟩
  | @found r rs bs u liveQ hv =>
    have hr : MarkerResidual.Active r := liveQ _ List.mem_cons_self
    cases hl with
    | @hit _ _ _ xs ys w p ha =>
      obtain ⟨hx, hw, hh⟩ := ha
      refine ⟨1, le_rfl, ?_⟩
      rcases hh with ⟨z, he, hb, _⟩ | ⟨d, he, vs, i, j, c, _, hj, _, _, _, hc, _⟩
      · subst ys
        rw [hb]
        exact .point hr (.point z ⟨xs,w,hx,hw⟩)
      · subst ys
        exact .leaf hr (.split d vs j ⟨xs,w,hx,hw⟩ hj) hc

theorem continuing {r : Residual k} {ys : Bits} {p : LayerInvoice.Parts}
    (hr : MarkerResidual.Active r) (hd : LayerInvoice.Details r rs ys p)
    (htail : ys ++ encode rs = encode zs) (h : Route zs i bs) :
    Route (r :: rs) (i+1) bs := by
  obtain ⟨d,xs,vs,hx,_,_,hw,_,hj,_,hb⟩ := hd
  obtain ⟨he,_,_⟩ := written r (encode rs) vs
  obtain ⟨eq,c,hc,_⟩ := LayerOutgoing.miss _ _ he hb
  rw [eq, he] at hc htail
  have ez : rows r vs ++ rs = zs := ResidualStorage.injective k (by
    rw [show encode (rows r vs ++ rs) = encode (rows r vs) ++ encode rs by
      simp [ResidualStorage.encode]]
    exact htail)
  subst zs
  exact .more hr (.split d vs p.project ⟨xs,p.ellipsoid,hx,hw⟩ hj) hc h

theorem prefixRoute {xs : List (Entry k)} {ps : List LayerInvoice.Parts}
    (h : LayerSummary.Recorded rs xs zs ps) (endRoute : Route zs i bs) :
    Route rs (xs.length + i) bs := by
  induction h with
  | done => simpa using endRoute
  | next hl _ he hd _ _ ih =>
    rw [List.length_cons, Nat.succ_add]
    exact continuing (hl _ List.mem_cons_self) hd he (ih endRoute)

end FlatnessBits.LayerRequests
