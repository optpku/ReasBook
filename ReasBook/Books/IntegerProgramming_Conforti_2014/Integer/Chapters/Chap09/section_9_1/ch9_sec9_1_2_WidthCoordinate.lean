/-
Authors: Ziyu Wang, Zaiwen Wen
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: TropicalFatFish/ReasBook-integer-programming@d380aaa277a7a97379616d8bd2809e751c1052f4:ReasBook/Books/IntegerProgramming_Conforti_2014/README.md (Confirmed formalization attribution).
Attribution scope: project formalization contributors, confirmed by the submitter on 2026-11-04.
-/

/- Released under Apache 2.0 license as described in the file LICENSE. -/
import IntegerProgramming_Conforti_2014.Integer.Chapters.Chap09.section_9_1.ch9_sec9_1_2_InitialBalls

/-! A coordinate estimate for every flat direction of a compact
full-dimensional rational polyhedron. The initial ball provides a chord
of known length starting at the center in each coordinate direction. -/
namespace FlatnessBits.WidthCoordinate
open InitialBalls InitialCenter VertexMean VertexTest FlatnessGeometry
variable {m n : ℕ}

theorem difference {K : Set (Fin n → ℝ)} (hc : IsCompact K)
    (d : Fin n → ℤ) {x y : Fin n → ℝ} (hx : x ∈ K) (hy : y ∈ K) :
    |integral_direction_linear_form d x - integral_direction_linear_form d y| ≤
      directional_width K d := by
  have hf : Continuous (integral_direction_linear_form d) := by
    unfold integral_direction_linear_form dotProduct
    exact continuous_finsetSum _ (fun i _ ↦ continuous_const.mul (continuous_apply i))
  have h := hc.image hf
  have step (a b : Fin n → ℝ) (ha : a ∈ K) (hb : b ∈ K) :
      integral_direction_linear_form d a - integral_direction_linear_form d b ≤
        directional_width K d :=
    sub_le_sub (le_csSup h.bddAbove ⟨a, ha, rfl⟩) (csInf_le h.bddBelow ⟨b, hb, rfl⟩)
  rw [abs_sub_le_iff]
  exact ⟨step x y hx hy, step y x hy hx⟩

theorem axis (a : Fin n → ℚ) (q : ℚ) (hq : 0 < q) (i : Fin n) :
    realVec (a + Pi.single i q⁻¹) ∈ E (shape n q) a := by
  rw [← inside_iff, inside, decide_eq_true_eq, point_square]
  simp only [Pi.add_apply, add_sub_cancel_left, Pi.single_apply, ite_pow,
    zero_pow (by decide : (2 : ℕ) ≠ 0), Finset.sum_ite_eq', Finset.mem_univ, if_true]
  rw [← mul_pow, mul_inv_cancel₀ hq.ne', one_pow]

theorem bound (A : Matrix (Fin m) (Fin n) ℚ) (b : Fin m → ℚ)
    (hi : (interior (rational_matrix_polyhedron A b)).Nonempty)
    (hc : IsCompact (rational_matrix_polyhedron A b))
    (d : FlatDirectionCertificate (rational_matrix_polyhedron A b)) (i : Fin n) :
    |(d.1 i : ℝ)| ≤ flat_direction_bound n * 2 ^ (2 * InitialCenter.exponent A b) := by
  let a := center A b
  let q : ℚ := 2 ^ (2 * InitialCenter.exponent A b)
  have hq : 0 < q := by unfold q; positivity
  have hh := inner A b hi hc
  have ha : realVec a ∈ E (small A b) a := by
    rw [← inside_iff]
    simp [inside]
  have h := (difference hc d.1 (hh (axis a q hq i)) (hh ha)).trans d.2.2
  have e : realVec (a + Pi.single i q⁻¹) - realVec a = Pi.single i ((q : ℝ)⁻¹) := by
    ext j
    simp only [realVec, Pi.sub_apply, Pi.add_apply, Pi.single_apply]
    split <;> simp
  have hp : 0 < (q : ℝ) := by exact_mod_cast hq
  rw [integral_direction_linear_form, integral_direction_linear_form, ← dotProduct_sub,
    e, dotProduct_single, Function.comp_apply, ← div_eq_mul_inv, abs_div,
    abs_of_pos hp, div_le_iff₀ hp] at h
  simpa only [q, Rat.cast_pow, Rat.cast_ofNat] using h

end FlatnessBits.WidthCoordinate
