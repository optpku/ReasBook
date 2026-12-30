/-
Authors: Ziyu Wang, Zaiwen Wen
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: TropicalFatFish/ReasBook-integer-programming@d380aaa277a7a97379616d8bd2809e751c1052f4:ReasBook/Books/IntegerProgramming_Conforti_2014/README.md (Confirmed formalization attribution).
Attribution scope: project formalization contributors, confirmed by the submitter on 2026-11-04.
-/

/- Released under Apache 2.0 license as described in the file LICENSE. -/
import IntegerProgramming_Conforti_2014.Integer.Chapters.Chap09.section_9_5.ch9_sec9_5_exercise_9_10_Extrema
import IntegerProgramming_Conforti_2014.Integer.Chapters.Chap09.section_9_5.ch9_sec9_5_exercise_9_10_ProjectionSize
import IntegerProgramming_Conforti_2014.Integer.Chapters.Chap09.section_9_5.ch9_sec9_5_exercise_9_10_EndpointSize

namespace FlatnessBits.Projection
variable {m n : ℕ}
variable (A : Matrix (Fin m) (Fin n) ℚ) (b : Fin m → ℚ) (d : Fin n → ℤ)

def bound := 4 * (4^n * (rational_linear_system_encoding_size A b +
    EncodingSize.integerVector d + 4)) + 1

theorem extrema_size {l u : ℚ} (h : extrema A b d = some (l, u)) :
    max (EncodingSize.rational l) (EncodingSize.rational u) ≤ bound A b d := by
  obtain ⟨ha,hb⟩ := first_fits _ _ (graph_fits A b d)
  obtain ⟨hl,hu⟩ := Endpoints.bounds_size _ _ (fun i ↦ ha i 0) hb h
  unfold bound
  have hx : 0 < 4^n * (rational_linear_system_encoding_size A b + EncodingSize.integerVector d + 4) := by positivity
  rw [Nat.add_assoc _ 3 1, show (3:ℕ) + 1 = 4 from rfl] at hl hu
  omega

theorem extrema_nonempty (hc : IsCompact (rational_matrix_polyhedron A b))
    (hne : (rational_matrix_polyhedron A b).Nonempty) :
    ∃ l u, extrema A b d = some (l, u) := by
  have hs := extrema_spec A b d hc
  cases h : extrema A b d with
  | none =>
    rw [h] at hs
    exact (hne.ne_empty hs).elim
  | some p => exact ⟨p.1,p.2,rfl⟩

theorem extrema_none (hc : IsCompact (rational_matrix_polyhedron A b)) :
    extrema A b d = none ↔ rational_matrix_polyhedron A b = ∅ := by
  have hs := extrema_spec A b d hc
  constructor
  · intro h; rw [h] at hs; exact hs
  intro he
  cases h : extrema A b d with
  | none => rfl
  | some p =>
    rw [h] at hs
    have hm := hs.1.1
    rw [he, Set.image_empty] at hm
    exact hm.elim

def branches := match extrema A b d with
  | none => []
  | some (l,u) => Levels.levels l u

theorem branches_spec (hc : IsCompact (rational_matrix_polyhedron A b))
    (c : FlatDirectionCertificate (rational_matrix_polyhedron A b)) :
    (contains_integral_point (rational_matrix_polyhedron A b) ↔
      ∃ k ∈ branches A b c.val, contains_integral_point
        (rational_matrix_polyhedron A b ∩ integer_hyperplane c.val (k : ℚ))) ∧
    (branches A b c.val).Nodup ∧
    ((branches A b c.val).length : ℝ) ≤ flat_direction_bound n + 1 ∧
    ∀ k ∈ branches A b c.val, EncodingSize.integer k ≤ bound A b c.val := by
  unfold branches
  cases he : extrema A b c.val with
  | none =>
    have h := (extrema_none A b c.val hc).mp he
    have hn : ¬ contains_integral_point (rational_matrix_polyhedron A b) := by
      rw [h,contains_integral_point_iff]
      simp
    have hp : 0 ≤ flat_direction_bound n := by
      unfold flat_direction_bound
      exact mul_nonneg (by positivity) (Real.rpow_nonneg (by norm_num) _)
    simp [hn,show (0 : ℝ) ≤ flat_direction_bound n + 1 by linarith]
  | some p =>
    rcases p with ⟨l,u⟩
    exact ⟨Levels.feasible_iff (encloses A b c.val hc he), Levels.nodup l u,
      branch_count A b hc c he, fun k hk ↦ (Levels.size hk).trans (extrema_size A b c.val he)⟩

end FlatnessBits.Projection
