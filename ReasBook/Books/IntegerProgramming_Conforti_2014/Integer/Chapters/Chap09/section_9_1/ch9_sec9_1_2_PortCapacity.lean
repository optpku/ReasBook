/-
Authors: Ziyu Wang, Zaiwen Wen
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: TropicalFatFish/ReasBook-integer-programming@d380aaa277a7a97379616d8bd2809e751c1052f4:ReasBook/Books/IntegerProgramming_Conforti_2014/README.md (Confirmed formalization attribution).
Attribution scope: project formalization contributors, confirmed by the submitter on 2026-11-04.
-/

/- Released under Apache 2.0 license as described in the file LICENSE. -/
import IntegerProgramming_Conforti_2014.Integer.Chapters.Chap09.section_9_1.ch9_sec9_1_2_PortProject
import IntegerProgramming_Conforti_2014.Integer.Chapters.Chap09.section_9_1.ch9_sec9_1_2_LayerAssemble
import IntegerProgramming_Conforti_2014.Integer.Chapters.Chap09.section_9_1.ch9_sec9_1_2_LayerCoverage

namespace FlatnessBits.PortCapacity
open Binary BranchTape LiftPath LayerCells PortProject
open ResidualStorage (record)
variable {k : ℕ}
local instance : ReturnControl.Driver := LayerFeed.driver

theorem mono {i j : ℕ} (h : i ≤ j) : LayerLimit.branches i ≤ LayerLimit.branches j := by
  unfold LayerLimit.branches
  gcongr
  all_goals omega

theorem bounded (r : Residual k) (hr : MarkerResidual.Active r)
    (d : FlatDirectionCertificate (rational_matrix_polyhedron r.s.A r.s.b))
    (vs : Queue r.s.n) (w : ℕ) (he : ReturnControl.expand r.s d.val = some (vs,w)) :
    vs.length ≤ LayerLimit.branches k := by
  obtain ⟨⟨m, _|n, A, b⟩, e, p⟩ := r
  · exact False.elim (Nat.lt_irrefl 0 hr.2)
  obtain ⟨_,h⟩ := LayerSlices.certified n
  obtain ⟨rs,v,hv,_,_,_,hl,hc,_⟩ := h A b hr.1.1 d
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj (he.symm.trans hv))
  exact hl.trans ((List.length_filter_le _ _).trans
    (hc.trans ((LayerLimit.majorant n).trans (mono p.dimension))))

theorem output (r : Residual k) (vs : Queue r.s.n) :
    stitched r.path vs = pack (LayerChild.rows r vs) := by
  rw [arranged, pack, LayerChild.rows, List.flatMap_map]

def children (k : ℕ) := machine k (LayerLimit.branches k)

theorem expanded (r : Residual k) (hr : MarkerResidual.Active r)
    (d : FlatDirectionCertificate (rational_matrix_polyhedron r.s.A r.s.b))
    (vs : Queue r.s.n) (w : ℕ) (he : ReturnControl.expand r.s d.val = some (vs,w))
    {project : BitRoutine} (hp : project.Emits (frame (vector d.val) ++ r.s.encode) (packets vs)) :
    (children k project).Emits (frame (vector d.val) ++ record r) (pack (LayerChild.rows r vs)) := by
  rw [← output]
  exact produced r _ vs (bounded r hr d vs w he) hp

end FlatnessBits.PortCapacity
