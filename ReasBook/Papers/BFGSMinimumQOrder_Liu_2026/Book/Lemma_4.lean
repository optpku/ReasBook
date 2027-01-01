/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yin Liu
-/

import ReasLib.Optimization.BFGS.LevelRates
import ReasLib.Geometry.Euclidean.Plane.Rotation

open Filter Topology
open scoped EuclideanSpace
namespace BFGS

noncomputable def turns : ℕ → Orientation ℝ (EuclideanSpace ℝ (Fin 2)) (Fin 2)
  | 0 => EuclideanPlane.orientation
  | k + 1 => -turns k

theorem lemma4 {a η : ℝ} (ha : 0 < a) (ha' : a < 1 / 2) (he : 0 < η) (he' : η < 1 / 8)
    {ω : ℝ → ℝ} (hw : Tendsto ω (𝓝[>] 0) (𝓝 0)) :
    ∃ g x δ p, g 0 = !₂[a, 0] ∧ Levels turns g x δ p η ω ∧ ‖x 0‖ < 1 ∧ ‖x 0‖ ≤ 2 * a := by
  have hn : ‖(!₂[a, 0] : EuclideanSpace ℝ (Fin 2))‖ = a := by
    simp [EuclideanSpace.norm_eq, Fin.sum_univ_two, Real.sqrt_sq_eq_abs, abs_of_pos ha]
  obtain ⟨g, x, δ, p, hg, h⟩ := construct_levels turns (fun k => turns.eq_2 k)
    !₂[a, 0] (norm_pos_iff.mp (hn.symm ▸ ha)) he hw
  have hu := h.upper he' 0
  rw [hg, hn] at hu
  exact ⟨g, x, δ, p, hg, h, by linarith, hu⟩

#check Levels.cap
#check Levels.gap
#check Levels.flat
#check Levels.rates
end BFGS
