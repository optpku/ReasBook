/-
Authors: Ziyu Wang, Zaiwen Wen
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: TropicalFatFish/ReasBook-integer-programming@d380aaa277a7a97379616d8bd2809e751c1052f4:ReasBook/Books/IntegerProgramming_Conforti_2014/README.md (Confirmed formalization attribution).
Attribution scope: project formalization contributors, confirmed by the submitter on 2026-11-04.
-/

/- Released under Apache 2.0 license as described in the file LICENSE. -/
import IntegerProgramming_Conforti_2014.Integer.Chapters.Chap09.section_9_1.ch9_sec9_1_2_PortBound

namespace FlatnessBits.PortLast
open BranchTape LiftPath LayerCells LayerPort LayerExit LayerFinishLog
open ResidualStorage (encode)
variable {k n : ℕ} {r : Residual k} {rs : Queue k} {bs xs ys : Bits}
local instance : ReturnControl.Driver := LayerFeed.driver

theorem found {p : Polynomial ℕ} (hp : ∀ l, p.eval l = (machine k).fuel l)
    (hr : MarkerResidual.Active r) {w : ℕ} {a : Part k}
    (h : Account r rs bs xs ys w a) (hq : (encode (r :: rs)).length ≤ n)
    (hc : elapsed xs ys w a ≤ n) :
    (∃ y, bs = false :: y) ∧
    ∃ t, visit k (pack (r :: rs)) (legal rs hr) = some (bs, t) ∧
      7 + t + (2 * n + 4) ≤ PortBound.cap k p n := by
  obtain ⟨hx, hw, ha⟩ := h
  have hs := LayerExit.space ha
  unfold elapsed at hc
  rcases ha with ⟨z, rfl, hb, v, _, rfl⟩ | ⟨d, rfl, vs, i, j, c, hi, hj, _, _, _, hscan, rfl⟩
  · rw [hb]
    refine ⟨⟨_, rfl⟩, PortBound.bounded hp hr (PortSource.point hr z.val hx hw)
      (point (r := r) z.val _) hq ?_ ?_⟩
    · have hk := r.path.dimension
      simp only [LayerLiftCode.request, List.length_cons, List.length_append, List.length_replicate]
      simp only [Part.volume] at hs
      omega
    · unfold PortSource.charge
      omega
  · refine ⟨LayerGateView.terminal hscan, PortBound.bounded hp hr
      (PortSource.splitCost hr d.val hx hw hi hj) (leaf _ hscan) hq ?_ ?_⟩
    · have hl := LayerCells.bound (LayerChild.rows r vs)
      simp only [Part.volume] at hs
      rw [List.length_cons]
      omega
    · simp only [Part.time] at hc
      unfold PortSource.charge
      omega

end FlatnessBits.PortLast
