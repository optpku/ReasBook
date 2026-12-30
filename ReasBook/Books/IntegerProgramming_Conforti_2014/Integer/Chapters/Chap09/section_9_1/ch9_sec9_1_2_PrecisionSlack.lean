/-
Authors: Ziyu Wang, Zaiwen Wen
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: TropicalFatFish/ReasBook-integer-programming@d380aaa277a7a97379616d8bd2809e751c1052f4:ReasBook/Books/IntegerProgramming_Conforti_2014/README.md (Confirmed formalization attribution).
Attribution scope: project formalization contributors, confirmed by the submitter on 2026-11-04.
-/

/- Released under Apache 2.0 license as described in the file LICENSE. -/
import IntegerProgramming_Conforti_2014.Integer.Chapters.Chap09.section_9_1.ch9_sec9_1_2_PrecisionInput

namespace FlatnessBits.Precision
open Moment FlatnessSupport
open scoped Matrix
variable {m n : ℕ} {H : ℝ}
variable (A : Matrix (Fin m) (Fin n) ℚ) (b : Fin m → ℚ)

theorem spread (R : Matrix (Fin m) (Fin n) ℝ) (d : Fin m → ℝ)
    (B : Matrix (Fin n) (Fin n) ℝ) (c x : Fin n → ℝ) (w : Fin m → ℝ)
    (hd : IsUnit B.det) (hx : R *ᵥ x ≤ d) (hw : ∀ i, 0 ≤ w i) :
    let s := d - R *ᵥ c
    (∀ i, euclideanNorm ((R * B) i) ≤ s i) →
    mass s w = n → residue (R * B) s w = 0 →
    ∀ i, d i - (R *ᵥ x) i ≤ (n + 2 : ℝ) * s i := by
  intro s hu hm he i
  let y := B⁻¹ *ᵥ (x - c)
  have eq : (R * B) *ᵥ y = R *ᵥ x - R *ᵥ c := by
    unfold y
    rw [Matrix.mulVec_mulVec,Matrix.mul_assoc,Matrix.mul_nonsing_inv B hd,Matrix.mul_one,
      Matrix.mulVec_sub]
  have hy : (R * B) *ᵥ y ≤ s := by rw [eq]; exact sub_le_sub hx le_rfl
  have hr := radius (R * B) s w y hw hu hy (by rw [he]; norm_num) (by rw [hm,he]; linarith)
  have hl : -((R * B) i ⬝ᵥ y) ≤ s i * (n + 1 : ℝ) :=
    (neg_le_abs _).trans ((abs_dotProduct_le_euclideanNorm_mul _ _).trans
      (mul_le_mul (hu i) hr (euclideanNorm_nonneg _) ((euclideanNorm_nonneg _).trans (hu i))))
  change -(((R * B) *ᵥ y) i) ≤ _ at hl
  rw [eq,Pi.sub_apply] at hl
  simp only [s,Pi.sub_apply] at hl ⊢
  linarith only [hl]

theorem slack (hi : (interior (rational_matrix_polyhedron A b)).Nonempty)
    (hc : IsCompact (rational_matrix_polyhedron A b))
    (B : Matrix (Fin n) (Fin n) ℝ) (c : Fin n → ℝ) (w : Fin m → ℝ)
    (hd : IsUnit B.det) (hw : ∀ i, 0 ≤ w i) :
    let R := A.map (Rat.castHom ℝ)
    let d := fun i => (b i : ℝ)
    let s := d - R *ᵥ c
    (∀ i, euclideanNorm ((R * B) i) ≤ s i) →
    mass s w = n → residue (R * B) s w = 0 →
    ∀ i, R i ≠ 0 → 1 ≤ cap A b ^ 2 * s i := by
  intro R d s hu hm he i hz
  let z := VertexMean.center A b
  let x := fun j => (z j : ℝ)
  have ha : A i ≠ 0 := by
    intro e
    apply hz
    ext j
    simp [R,e]
  have eu (l) : (R *ᵥ x) l = ((A *ᵥ z) l : ℝ) := by
    simp [R,x,Matrix.mulVec,dotProduct]
  have hx : R *ᵥ x ≤ d := by
    intro l
    rw [eu]
    exact Rat.cast_le.mpr (VertexMean.feasible A b hi hc l)
  have hq : 1 ≤ (2:ℝ)^InitialCenter.exponent A b * (d i - (R *ᵥ x) i) := by
    rw [eu]
    unfold d z
    exact_mod_cast InitialBalls.quantitative A b hi hc i ha
  have hp : (2:ℝ)^InitialCenter.exponent A b ≤ cap A b :=
    pow_le_pow_right₀ (by norm_num) (Nat.le_add_right _ 2)
  have hs := spread R d B c x w hd hx hw hu hm he i
  have h0 : 0 ≤ s i := (euclideanNorm_nonneg _).trans (hu i)
  rw [sq,mul_assoc]
  exact hq.trans (mul_le_mul hp
    (hs.trans (mul_le_mul_of_nonneg_right (dims A b).2 h0))
    (sub_nonneg.mpr (hx i)) (by unfold cap; positivity))

end FlatnessBits.Precision
