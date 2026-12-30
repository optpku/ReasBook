/-
Authors: Ziyu Wang, Zaiwen Wen
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: TropicalFatFish/ReasBook-integer-programming@d380aaa277a7a97379616d8bd2809e751c1052f4:ReasBook/Books/IntegerProgramming_Conforti_2014/README.md (Confirmed formalization attribution).
Attribution scope: project formalization contributors, confirmed by the submitter on 2026-11-04.
-/

/- Released under Apache 2.0 license as described in the file LICENSE. -/
import IntegerProgramming_Conforti_2014.Integer.Chapters.Chap09.section_9_1.ch9_sec9_1_2_LayerProgram

namespace FlatnessBits.PortSource
open LiftPath BranchTape LayerCells LayerOperand
open ResidualStorage (record)
variable {k : ℕ} {r : Residual k} {xs ys raw : Bits} {w i u : ℕ}
local instance : ReturnControl.Driver := LayerFeed.driver

def charge (xs ys : Bits) (w : ℕ) := 2 * xs.length + 2 + w + (2 * ys.length + 2)

theorem answer (hr : MarkerResidual.Active r) (hx : r.ellipsoid = some xs)
    (hw : ∃ h : MarkerHeader.Encoded k xs, HaltEllipsoid.onTape k false xs h = some (ys, w)) :
    HaltResidual.answer r hr = some (ys, charge xs ys w) := by
  obtain ⟨h, he⟩ := hw
  rw [HaltResidual.answer_eq, MarkerResidual.emitted r hr hx h,
    ← HaltEllipsoid.onTape_eq, he, Option.map_some]
  rfl

theorem point (hr : MarkerResidual.Active r) (z : Fin r.s.n → ℤ)
    (hx : r.ellipsoid = some xs)
    (hw : ∃ h : MarkerHeader.Encoded k xs,
      HaltEllipsoid.onTape k false xs h = some (false :: vector z, w)) :
    source r hr = some (false :: LayerLiftCode.request r.path z,
      charge xs (false :: vector z) w + 1) := by
  rw [source, answer hr hx hw]
  rfl

theorem splitCost (hr : MarkerResidual.Active r) (d : Fin r.s.n → ℤ)
    (hx : r.ellipsoid = some xs)
    (hw : ∃ h : MarkerHeader.Encoded k xs,
      HaltEllipsoid.onTape k false xs h = some (true :: vector d, w))
    (hi : ReadSystem.many CompactSigned.int r.s.n (vector d) = some (d, [], i))
    {vs : Queue r.s.n} (he : ReturnControl.expand r.s d = some (vs, u)) :
    source r hr = some (true :: pack (LayerChild.rows r vs),
      charge xs (true :: vector d) w + (1 + i + 2 + u)) := by
  simp only [source, answer hr hx hw, Option.bind_eq_bind, Option.bind_some, finish,
    TagReader.tag_cons, hi, TagReader.end_test, ↓reduceIte, he, Option.pure_def]

theorem decoded (hr : MarkerResidual.Active r) (hu : source r hr = some (raw, u)) :
    ∃ t, LayerOperand.read k (record r) (legal hr) = some (raw, t + u) ∧ t ≤ 2 * (record r).length := by
  obtain ⟨t, ht, hb⟩ := ResidualStorage.reads k r []
  rw [List.append_nil] at ht
  refine ⟨t, ?_, hb⟩
  rw [LayerOperand.read]
  split <;> rename_i e <;> rw [ht] at e <;> cases e
  rw [hu]
  rfl

end FlatnessBits.PortSource
