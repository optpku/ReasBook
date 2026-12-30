/-
Authors: Ziyu Wang, Zaiwen Wen
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: TropicalFatFish/ReasBook-integer-programming@d380aaa277a7a97379616d8bd2809e751c1052f4:ReasBook/Books/IntegerProgramming_Conforti_2014/README.md (Confirmed formalization attribution).
Attribution scope: project formalization contributors, confirmed by the submitter on 2026-11-04.
-/

/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
import IntegerProgramming_Conforti_2014.Integer.Chapters.Chap09.section_9_1.ch9_sec9_1_2_theorem_9_10

/-! A finite rational test for a proposed ellipsoid sandwich. The inner check
uses squared row lengths. The outer check uses two nonnegative combinations
of the input rows for each coordinate of C(x−a). These conditions suffice
without any enumeration of real points. No completeness of the test is assumed. -/

open scoped Matrix
open FlatnessGeometry FlatnessSupport

namespace FlatnessBits.Rounding

variable {m n : ℕ}

structure Witness (m n : ℕ) where
  C : Matrix (Fin n) (Fin n) ℚ
  a : Fin n → ℚ
  rightInv : Matrix (Fin n) (Fin n) ℚ
  factor : Matrix (Fin m) (Fin n) ℚ
  pos : Matrix (Fin n) (Fin m) ℚ
  neg : Matrix (Fin n) (Fin m) ℚ
  radius : Fin n → ℚ

/-- All fields, including both matrix identities for the outer check, are
tested by finite exact rational arithmetic. -/
def check (A : Matrix (Fin m) (Fin n) ℚ) (b : Fin m → ℚ) (w : Witness m n) : Bool :=
  let s := b - A *ᵥ w.a
  decide (w.C * w.rightInv = 1 ∧ w.factor * innerMatrix w.C = A ∧
    (∀ i, 0 ≤ s i ∧ w.factor i ⬝ᵥ w.factor i ≤ s i ^ 2) ∧
    w.pos * A = w.C ∧ w.neg * A = -w.C ∧
    (∀ j i, 0 ≤ w.pos j i ∧ 0 ≤ w.neg j i) ∧
    (∀ j, (w.pos *ᵥ s) j ≤ w.radius j ∧ (w.neg *ᵥ s) j ≤ w.radius j) ∧
    w.radius ⬝ᵥ w.radius ≤ 1)

private theorem shift (A : Matrix (Fin m) (Fin n) ℚ) (b : Fin m → ℚ) (a : Fin n → ℚ)
    (x : Fin n → ℝ) :
    x ∈ rational_matrix_polyhedron A b ↔
    A.map (Rat.castHom ℝ) *ᵥ (x - fun j ↦ (a j : ℝ)) ≤
      fun i ↦ ((b - A *ᵥ a) i : ℝ) := by
  rw [mem_rational_matrix_polyhedron, Matrix.mulVec_sub]
  simp only [Pi.le_def, Pi.sub_apply, Rat.cast_sub, Matrix.mulVec, dotProduct, Rat.cast_sum,
    Rat.cast_mul, Matrix.map_apply, (show ∀ r : ℚ, Rat.castHom ℝ r = (r : ℝ) by intro r; rfl), sub_le_sub_iff_right]

private theorem bound_row (u : Fin n → ℚ) (s : ℚ) (hs : 0 ≤ s)
    (hu : u ⬝ᵥ u ≤ s^2) (v : Fin n → ℝ) (hv : euclideanNorm v ≤ 1) :
    (fun j ↦ (u j : ℝ)) ⬝ᵥ v ≤ (s : ℝ) := by
  have h : euclideanNorm (fun j ↦ (u j : ℝ)) ^ 2 ≤ (s : ℝ)^2 := by
    rw [← dotProduct_self_eq_euclideanNorm_sq, dotProduct]
    unfold dotProduct at hu
    exact_mod_cast hu
  have h' := (sq_le_sq₀ (euclideanNorm_nonneg _) (by exact_mod_cast hs : (0:ℝ) ≤ s)).mp h
  exact (le_abs_self _).trans ((abs_dotProduct_le_euclideanNorm_mul _ v).trans
    ((mul_le_mul_of_nonneg_left hv (euclideanNorm_nonneg _)).trans (by simpa using h')))

private theorem upper (A : Matrix (Fin m) (Fin n) ℚ) (s : Fin m → ℚ)
    (d : Fin n → ℝ) (h : A.map (Rat.castHom ℝ) *ᵥ d ≤ fun i ↦ (s i : ℝ))
    (U : Matrix (Fin n) (Fin m) ℚ) (j : Fin n) (hu : ∀ i, 0 ≤ U j i) :
    ((U * A).map (Rat.castHom ℝ) *ᵥ d) j ≤ ((U *ᵥ s) j : ℝ) := by
  rw [Matrix.map_mul, ← Matrix.mulVec_mulVec]
  simp only [Matrix.mulVec, dotProduct, Rat.cast_sum, Rat.cast_mul, Matrix.map_apply,
    (show ∀ r : ℚ, Rat.castHom ℝ r = (r : ℝ) by intro r; rfl)]
  exact Finset.sum_le_sum fun i _ ↦ mul_le_mul_of_nonneg_left (h i) (by exact_mod_cast hu i)

theorem sound (A : Matrix (Fin m) (Fin n) ℚ) (b : Fin m → ℚ) (w : Witness m n)
    (h : check A b w = true) :
    IsUnit w.C.det ∧ E (innerMatrix w.C) w.a ⊆ rational_matrix_polyhedron A b ∧
      rational_matrix_polyhedron A b ⊆ E w.C w.a := by
  unfold check at h
  simp only [decide_eq_true_eq] at h
  obtain ⟨hi, hf, hr, hp, hn, hnon, ht, hb⟩ := h
  refine ⟨isUnit_of_mul_isUnit_left (y := w.rightInv.det) ?_, ?_, ?_⟩
  · rw [← Matrix.det_mul, hi, Matrix.det_one]
    exact isUnit_one
  · intro x hx
    rw [mem_E] at hx
    rw [shift A b w.a]
    intro i
    have H := bound_row (w.factor i) _ (hr i).1 (hr i).2 _ hx
    rw [← show w.factor.map (Rat.castHom ℝ) * (innerMatrix w.C).map (Rat.castHom ℝ) =
        A.map (Rat.castHom ℝ) by rw [← Matrix.map_mul, hf], ← Matrix.mulVec_mulVec]
    exact H
  · intro x hx
    rw [shift A b w.a] at hx
    rw [mem_E]
    let y := w.C.map (Rat.castHom ℝ) *ᵥ (x - fun j ↦ (w.a j : ℝ))
    have hy (j : Fin n) : |y j| ≤ (w.radius j : ℝ) := by
      have hp' := (upper A _ _ hx w.pos j (fun i ↦ (hnon j i).1)).trans
        (by exact_mod_cast (ht j).1 : _ ≤ (w.radius j : ℝ))
      have hn' := (upper A _ _ hx w.neg j (fun i ↦ (hnon j i).2)).trans
        (by exact_mod_cast (ht j).2 : _ ≤ (w.radius j : ℝ))
      rw [hp] at hp'
      rw [hn, show (-w.C).map (Rat.castHom ℝ) = -(w.C.map (Rat.castHom ℝ)) by
        ext; simp, Matrix.neg_mulVec, Pi.neg_apply] at hn'
      exact abs_le.mpr ⟨neg_le.mp hn',hp'⟩
    have H : euclideanNorm y ^ 2 ≤ (1 : ℝ)^2 := by
      rw [← dotProduct_self_eq_euclideanNorm_sq, dotProduct, one_pow]
      refine le_trans (b := ∑ j, (w.radius j : ℝ) * (w.radius j : ℝ)) ?_ ?_
      · apply Finset.sum_le_sum
        intro j _
        rw [← sq, ← sq]
        exact sq_le_sq.mpr ((hy j).trans (le_abs_self _))
      · unfold dotProduct at hb
        exact_mod_cast hb
    exact (sq_le_sq₀ (euclideanNorm_nonneg _) zero_le_one).mp H

end FlatnessBits.Rounding

namespace FlatnessBits.Rounding

variable {m n : ℕ}

/-- A bit program that emits the encoded inner system of a checked witness
meets the original first stage contract. The checker is used at proof time
and never receives credit as the program computing that system. -/
theorem rounding_of_checked {p : Solver}
    (h : ∀ {m : ℕ} (A : Matrix (Fin m) (Fin n) ℚ) (b : Fin m → ℚ),
      (interior (rational_matrix_polyhedron A b)).Nonempty →
      IsCompact (rational_matrix_polyhedron A b) →
      ∃ w : Witness m n, check A b w = true ∧
        p.Produces (system A b) (system (innerMatrix w.C) w.a)) :
    RoundingCorrect p n := by
  intro m A b hi hc
  obtain ⟨w, hw, hp⟩ := h A b hi hc
  obtain ⟨hc, hin, hout⟩ := sound A b w hw
  exact ⟨w.C, w.a, hc, hin, hout, hp⟩

/-- Pointwise certified execution. Only the two actual runs are required,
so specialized programs can also use the constructor. -/
theorem transfer {p q : Solver} (A : Matrix (Fin m) (Fin n) ℚ) (b : Fin m → ℚ)
    (w : Witness m n) (hw : check A b w = true)
    (hp : p.Produces (system A b) (system (innerMatrix w.C) w.a))
    (c : Sum (IntegralPointCertificate (E (innerMatrix w.C) w.a))
      (EllipsoidFlatDirectionCertificate (E (innerMatrix w.C) w.a)))
    (hq : q.Produces (system (innerMatrix w.C) w.a) (encodeSharp c)) :
    ∃ z : Sum (IntegralPointCertificate (rational_matrix_polyhedron A b))
        (FlatDirectionCertificate (rational_matrix_polyhedron A b)),
      encodeCertificate z = encodeSharp c ∧
        (Pipeline.mk p q).Produces (system A b) (encodeCertificate z) := by
  obtain ⟨hc, hin, hout⟩ := sound A b w hw
  refine ⟨liftCertificate hc hin hout c, ?_⟩
  unfold encodeCertificate
  rw [liftCertificate_preserves_data]
  exact ⟨rfl, Pipeline.compose (s := ⟨p,q⟩) hp hq⟩

end FlatnessBits.Rounding
