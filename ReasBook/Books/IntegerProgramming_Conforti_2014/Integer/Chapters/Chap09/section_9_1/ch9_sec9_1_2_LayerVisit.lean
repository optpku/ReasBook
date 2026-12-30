/-
Authors: Ziyu Wang, Zaiwen Wen
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: TropicalFatFish/ReasBook-integer-programming@d380aaa277a7a97379616d8bd2809e751c1052f4:ReasBook/Books/IntegerProgramming_Conforti_2014/README.md (Confirmed formalization attribution).
Attribution scope: project formalization contributors, confirmed by the submitter on 2026-11-04.
-/

/- Released under Apache 2.0 license as described in the file LICENSE. -/
import IntegerProgramming_Conforti_2014.Integer.Chapters.Chap09.section_9_1.ch9_sec9_1_2_LayerInitial
import IntegerProgramming_Conforti_2014.Integer.Chapters.Chap09.section_9_1.ch9_sec9_1_2_TransferLoop

namespace FlatnessBits.LayerVisit
open LiftPath BranchTape LayerForest BranchResponse PathCursor
open FrontierFinish (region)
open ResidualStorage (encode)
variable {k : ℕ}
local instance : ReturnControl.Driver := LayerFeed.driver

/-- A continuation necessarily came from a decoded flat direction.
The tag is charged separately from the answer and direction routines. -/
theorem continuing (r : Residual k) (tail : Bits) (hr : MarkerResidual.Active r)
    (h : Active k (view r tail)) {ys : Bits} {t : ℕ}
    (hv : ReturnControl.visit k (view r tail) h = some (.inr ys, t)) :
    ∃ (d : FlatDirectionCertificate (rational_matrix_polyhedron r.s.A r.s.b)), ∃ a u,
      answer k (view r tail) h = some (true :: vector d.val, a) ∧
      (true :: vector d.val).length < a ∧
      ReturnControl.direction k r.s (Retained.left r tail)
        ⟨r.path, ResidualFrame.pack r.ellipsoid ++ tail, rfl⟩ (vector d.val) =
          some (.inr ys, u) ∧ t = a+(1+u) := by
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
    cases hb
  | inr d =>
    change ReturnControl.dispatch _ _ _ (true :: vector d.val) _ = _ at hb
    rw [ReturnControl.dispatch] at hb
    split at hb <;> rename_i e <;>
      rw [show TagReader.tag (true :: vector d.val) = some (true, vector d.val, 1) by rfl] at e <;>
      cases e
    obtain ⟨⟨y, u⟩, hy, he⟩ := Option.map_eq_some_iff.mp hb
    cases he
    refine ⟨d, a, u, ha, hl, ?_, rfl⟩
    have aux : ∀ s : SystemReader.Input, s = r.s →
        ∀ hs : PathSlice.Starts s.n k (Retained.left r tail),
        ReturnControl.direction k s (Retained.left r tail) hs (vector d.val) =
          ReturnControl.direction k r.s (Retained.left r tail)
            ⟨r.path, ResidualFrame.pack r.ellipsoid ++ tail, rfl⟩ (vector d.val) := by
      intro s h'; subst s; intro; rfl
    exact (aux _ (FieldSystem.packed r.s _) (prefix_ok h)).symm.trans hy

theorem preserves (r : Residual k) (rs : Queue k) (hr : MarkerResidual.Active r)
    (h : Active k (view r (encode rs))) {ys : Bits} {t : ℕ}
    (hv : ReturnControl.visit k (view r (encode rs)) h = some (.inr ys, t))
    (hs : Separate (r::rs)) :
    ∃ zs : Queue k, ys ++ encode rs = encode zs ∧
      Separate zs ∧ region zs = region (r::rs) := by
  obtain ⟨⟨m, _|n, A, b⟩, e, p⟩ := r
  · exact False.elim (Nat.lt_irrefl 0 hr.2)
  obtain ⟨d, a, u, _, _, hd, _⟩ := continuing _ _ hr h hv
  obtain ⟨w, hw, _⟩ := CertificateReader.body d.val
  rw [← CompactSigned.int_eq] at hw
  obtain ⟨zs, hz, hs', he⟩ := LayerForest.output A b p e rs hr.1.1 d _ w hw
    (ResidualFrame.pack e ++ encode rs) ys u hd hs
  exact ⟨zs, hz, hs', Set.ext fun z ↦
    (LayerSource.complete zs hs'.1 hs'.2 z).trans (he z).symm⟩

end FlatnessBits.LayerVisit
