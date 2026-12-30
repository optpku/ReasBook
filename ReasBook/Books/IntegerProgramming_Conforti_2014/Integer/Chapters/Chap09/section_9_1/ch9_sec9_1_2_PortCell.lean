/-
Authors: Ziyu Wang, Zaiwen Wen
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: TropicalFatFish/ReasBook-integer-programming@d380aaa277a7a97379616d8bd2809e751c1052f4:ReasBook/Books/IntegerProgramming_Conforti_2014/README.md (Confirmed formalization attribution).
Attribution scope: project formalization contributors, confirmed by the submitter on 2026-11-04.
-/

/- Released under Apache 2.0 license as described in the file LICENSE. -/
import IntegerProgramming_Conforti_2014.Integer.Chapters.Chap09.section_9_1.ch9_sec9_1_2_PortCapacity
import IntegerProgramming_Conforti_2014.Integer.Chapters.Chap09.section_9_1.ch9_sec9_1_2_PortCost

namespace FlatnessBits.PortCell
open Binary BranchTape LiftPath LayerTask LayerCells PortCapacity
open ResidualStorage (record)
variable {k : ℕ} {ell project first : BitRoutine}
local instance : ReturnControl.Driver := LayerFeed.driver

/-- Compilation obligations for the two arithmetic calls on an active record.
The child serializer receives the direction and the system alone. -/
def Ellipsoid (k : ℕ) (ell : BitRoutine) :=
  ∀ (r : Residual k), MarkerResidual.Active r → ∀ xs, r.ellipsoid = some xs →
    ∀ (hx : MarkerHeader.Encoded k xs) ys w,
      HaltEllipsoid.onTape k false xs hx = some (ys,w) → ell.Emits xs ys

def Projection (k : ℕ) (project : BitRoutine) :=
  ∀ (r : Residual k), MarkerResidual.Active r →
    ∀ d : FlatDirectionCertificate (rational_matrix_polyhedron r.s.A r.s.b),
      Answered r (true :: vector d.val) → ∀ vs w, ReturnControl.expand r.s d.val = some (vs,w) →
        project.Emits (frame (vector d.val) ++ r.s.encode) (PortProject.packets vs)

def machine (k : ℕ) (ell project : BitRoutine) :=
  PortPoint.machine k ell (children k project)

theorem routed (r : Residual k) (hr : MarkerResidual.Active r)
    (ha : Ellipsoid k ell) {ys out : Bits} (h : Answered r ys)
    (hs : (PortPoint.select k (children k project)).Emits (frame ys ++ record r) out) :
    (machine k ell project).Emits (record r) out := by
  obtain ⟨xs,w,hx,hn,he⟩ := h
  exact PortPoint.routed hx (ha r hr xs hx hn ys w he) hs

theorem ready (ha : Ellipsoid k ell) (hp : Projection k project) :
    Ready k (machine k ell project) := by
  intro r hr raw h
  cases h with
  | point z hz =>
    apply routed r hr ha hz
    simpa only [PortIndex.header, LayerLiftCode.request, ReplayWords.input,
      List.append_assoc, List.cons_append] using PortPoint.hit r (vector z.val) (children k project)
  | split d vs w hd he =>
    exact routed r hr ha hd
      (PortPoint.split (expanded r hr d vs w he (hp r hr d hd vs w he)) k)

theorem compose (hi : LayerAssemble.Initial k first)
    (ha : Ellipsoid k ell) (hp : Projection k project) : LenstraSearch k :=
  LayerAssemble.compose hi (ready ha hp)

end FlatnessBits.PortCell
