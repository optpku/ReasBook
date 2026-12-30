/-
Authors: Ziyu Wang, Zaiwen Wen
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: TropicalFatFish/ReasBook-integer-programming@d380aaa277a7a97379616d8bd2809e751c1052f4:ReasBook/Books/IntegerProgramming_Conforti_2014/README.md (Confirmed formalization attribution).
Attribution scope: project formalization contributors, confirmed by the submitter on 2026-11-04.
-/

/- Released under Apache 2.0 license as described in the file LICENSE. -/
import IntegerProgramming_Conforti_2014.Integer.Chapters.Chap09.section_9_1.ch9_sec9_1_2_LayerLiftCode

namespace FlatnessBits.LayerTask
open BranchTape LiftPath LayerCells
open ResidualStorage (encode record)
variable {k : ℕ}
local instance : ReturnControl.Driver := LayerFeed.driver

def Answered (r : Residual k) (ys : Bits) :=
  ∃ xs w, r.ellipsoid = some xs ∧
    ∃ hx : MarkerHeader.Encoded k xs, HaltEllipsoid.onTape k false xs hx = some (ys,w)

/-- A head request neither sees the suffix nor searches any of the children.
The point branch supplies a replay input, not the answer in ambient coordinates. -/
inductive Reply (r : Residual k) : Bits → Prop
  | point (z : IntegralPointCertificate (rational_matrix_polyhedron r.s.A r.s.b))
      (ha : Answered r (false :: vector z.val)) :
      Reply r (false :: LayerLiftCode.request r.path z.val)
  | split (d : FlatDirectionCertificate (rational_matrix_polyhedron r.s.A r.s.b))
      (vs : Queue r.s.n) (w : ℕ) (ha : Answered r (true :: vector d.val))
      (he : ReturnControl.expand r.s d.val = some (vs,w)) :
      Reply r (true :: pack (LayerChild.rows r vs))

def Ready (k : ℕ) (cell : BitRoutine) :=
  ∀ (r : Residual k), MarkerResidual.Active r → ∀ raw, Reply r raw → cell.Emits (record r) raw

inductive Route : Queue k → ℕ → Bits → Prop
  | empty : Route [] 0 [true]
  | point {r : Residual k} {rs : Queue k} {z : Fin r.s.n → ℤ}
      (hr : MarkerResidual.Active r)
      (hp : Reply r (false :: LayerLiftCode.request r.path z)) :
      Route (r :: rs) 1 (TapeReplay.encode (some (r.path.apply z)))
  | leaf {r : Residual k} {rs vs : Queue k} {c : ℕ} {bs : Bits}
      (hr : MarkerResidual.Active r) (hp : Reply r (true :: pack vs))
      (hc : LayerReadout.Scan vs bs c) : Route (r :: rs) 1 bs
  | more {r : Residual k} {rs vs : Queue k} {i c : ℕ} {bs : Bits}
      (hr : MarkerResidual.Active r) (hp : Reply r (true :: pack vs))
      (hm : LayerOutgoing.Miss k (encode vs) c) (later : Route (vs ++ rs) i bs) :
      Route (r :: rs) (i+1) bs

def lifted (k : ℕ) (cell : BitRoutine) := cell.seq (LayerLiftCode.liftResult k)

theorem compile {rs : Queue k} {i : ℕ} {bs : Bits} {cell : BitRoutine}
    (h : Route rs i bs) (hc : Ready k cell) (f : ℕ) (hf : i ≤ f) :
    (LayerControl.rounds k (lifted k cell) f).Emits (pack rs) bs := by
  induction h generalizing f with
  | empty => exact LayerControl.empty _ _ _
  | @point r rs z hr hp =>
    cases f with
    | zero => omega
    | succ f =>
      exact LayerControl.advance
        (BitRoutine.chain (hc _ hr _ hp) (LayerLiftCode.point _ z)) (LayerSwitch.point _ _ _ _)
  | @leaf r rs vs c bs hr hp hs =>
    cases f with
    | zero => omega
    | succ f =>
      exact LayerControl.advance (BitRoutine.chain (hc _ hr _ hp) (LayerLiftCode.split k _))
        (LayerSwitch.leaf _ _ (LayerProbe.hit hs))
  | @more r rs vs i c bs hr hp hm _ ih =>
    cases f with
    | zero => omega
    | succ f =>
      have ht := ih f (by omega)
      rw [show pack (vs ++ rs) = pack vs ++ pack rs by simp [pack]] at ht
      exact LayerControl.advance (BitRoutine.chain (hc _ hr _ hp) (LayerLiftCode.split k _))
        (LayerSwitch.next (LayerProbe.miss (rs := vs) hm) ht)

end FlatnessBits.LayerTask
