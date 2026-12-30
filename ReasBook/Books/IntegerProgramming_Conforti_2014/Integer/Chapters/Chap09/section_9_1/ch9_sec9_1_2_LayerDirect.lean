/-
Authors: Ziyu Wang, Zaiwen Wen
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: TropicalFatFish/ReasBook-integer-programming@d380aaa277a7a97379616d8bd2809e751c1052f4:ReasBook/Books/IntegerProgramming_Conforti_2014/README.md (Confirmed formalization attribution).
Attribution scope: project formalization contributors, confirmed by the submitter on 2026-11-04.
-/

/- Released under Apache 2.0 license as described in the file LICENSE. -/
import IntegerProgramming_Conforti_2014.Integer.Chapters.Chap09.section_9_1.ch9_sec9_1_2_LayerReadout

namespace FlatnessBits.LayerDirect
open LiftPath BranchTape PathCursor LayerFuel
variable {k : ℕ}
local instance : ReturnControl.Driver := LayerFeed.driver

def Point (r : Residual k) (z : Fin r.s.n → ℤ) (bs : Bits) (u : ℕ) :=
  let input := ReplayWords.input r.path z
  bs = TapeReplay.encode (some (r.path.apply z)) ∧
    ∃ c, Exact (PointReturn.machine r.s.n k).code input bs c ∧
      u = 4 * r.path.size + 2 * input.length + 4 + c

theorem paid (r : Residual k) (tail : Bits) (z : Fin r.s.n → ℤ)
    (h : PathSlice.Valid (view r tail).body.width k (view r tail).raw (vector z)) :
    let w := PointReturn.point k (view r tail) (vector z) h
    Point r z w.1 w.2 := by
  dsimp only [PointReturn.point, Point, TapeReplay.encode]
  obtain ⟨c, hc, hx⟩ := PointReturn.execution r.path (ResidualFrame.pack r.ellipsoid ++ tail) z
  obtain ⟨ha, hb⟩ := hx h
  refine ⟨ha, c, ?_, hb⟩
  have he := LayerFuel.precise hc
  rw [← ha] at he
  exact he

def Verdict (r : Residual k) (tail bs ys : Bits) (u : ℕ) :=
  (∃ z : IntegralPointCertificate (rational_matrix_polyhedron r.s.A r.s.b),
    ys = false :: vector z.val ∧ Point r z.val bs u) ∨
  (∃ d : FlatDirectionCertificate (rational_matrix_polyhedron r.s.A r.s.b),
    ys = true :: vector d.val ∧ ReturnControl.direction k r.s (Retained.left r tail)
      ⟨r.path, ResidualFrame.pack r.ellipsoid ++ tail, rfl⟩ (vector d.val) = some (.inl bs, u))

theorem classify (r : Residual k) (tail : Bits) (hr : MarkerResidual.Active r)
    (h : Active k (view r tail)) {bs : Bits} {t : ℕ}
    (hv : ReturnControl.visit k (view r tail) h = some (.inl bs, t)) :
    ∃ ys a u, answer k (view r tail) h = some (ys, a) ∧
      Verdict r tail bs ys u ∧ t = a + (1 + u) := by
  obtain ⟨_, hp⟩ := MarkerResidual.transport k
  obtain ⟨c, a, ha, hl, _⟩ := hp r hr
  rw [← HaltResidual.answer_eq, ← PathCursor.answer_eq r tail h hr] at ha
  rw [ReturnControl.visit] at hv
  split at hv <;> rename_i e <;> rw [ha] at e <;> cases e
  obtain ⟨⟨b, v⟩, hb, he⟩ := Option.map_eq_some_iff.mp hv
  cases he
  cases c with
  | inl z =>
    change ReturnControl.dispatch _ _ _ (false :: vector z.val) _ = _ at hb
    rw [ReturnControl.dispatch] at hb
    split at hb <;> rename_i e <;>
      rw [show TagReader.tag (false :: vector z.val) = some (false, vector z.val, 1) by rfl] at e <;>
      cases e
    have hp : PathSlice.Valid (view r tail).body.width k (view r tail).raw (vector z.val) :=
      ⟨r.path, ResidualFrame.pack r.ellipsoid ++ tail, z.val, rfl, rfl⟩
    have hz := paid r tail z.val hp
    cases hb
    exact ⟨_, a, _, ha, .inl ⟨z, rfl, hz⟩, rfl⟩
  | inr d =>
    change ReturnControl.dispatch _ _ _ (true :: vector d.val) _ = _ at hb
    rw [ReturnControl.dispatch] at hb
    split at hb <;> rename_i e <;>
      rw [show TagReader.tag (true :: vector d.val) = some (true, vector d.val, 1) by rfl] at e <;>
      cases e
    obtain ⟨⟨y, u⟩, hy, he⟩ := Option.map_eq_some_iff.mp hb
    cases he
    refine ⟨_, a, u, ha, .inr ⟨d, rfl, ?_⟩, rfl⟩
    have aux : ∀ s : SystemReader.Input, s = r.s →
        ∀ hs : PathSlice.Starts s.n k (Retained.left r tail),
        ReturnControl.direction k s (Retained.left r tail) hs (vector d.val) =
          ReturnControl.direction k r.s (Retained.left r tail)
            ⟨r.path, ResidualFrame.pack r.ellipsoid ++ tail, rfl⟩ (vector d.val) := by
      intro s h'; subst s; intro; rfl
    exact (aux _ (FieldSystem.packed r.s _) (prefix_ok h)).symm.trans hy

end FlatnessBits.LayerDirect
