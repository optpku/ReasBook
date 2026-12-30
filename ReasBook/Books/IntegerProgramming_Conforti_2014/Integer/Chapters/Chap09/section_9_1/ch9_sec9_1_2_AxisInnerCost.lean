/-
Authors: Ziyu Wang, Zaiwen Wen
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: TropicalFatFish/ReasBook-integer-programming@d380aaa277a7a97379616d8bd2809e751c1052f4:ReasBook/Books/IntegerProgramming_Conforti_2014/README.md (Confirmed formalization attribution).
Attribution scope: project formalization contributors, confirmed by the submitter on 2026-11-04.
-/

/- Released under Apache 2.0 license as described in the file LICENSE. -/
import IntegerProgramming_Conforti_2014.Integer.Chapters.Chap09.section_9_1.ch9_sec9_1_2_AxisInner
import IntegerProgramming_Conforti_2014.Integer.Chapters.Chap09.section_9_1.ch9_sec9_1_2_InnerLength

/-! All inputs, including rejected candidates, are charged. For a valid
inverse, its length can also be eliminated from the final bound. -/
namespace FlatnessBits.AxisInner
open Binary Polynomial AxisCost Columns FlatnessGeometry
attribute [local irreducible] routine
variable {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℚ) (b : Fin m → ℚ)
  (M D : Shape n) (a : Fin n → ℚ)

def size := rational_linear_system_encoding_size A b + rational_linear_system_encoding_size M a

theorem input_length : (input A b M D a).length ≤
    25 * size A b M a + 7 * rational_matrix_encoding_size D + 12 := by
  have ha := (size_bounds A b).2
  have hm := shape_length M a
  have hd := shape_length D a
  have hn := vector_size_ge a
  have hs : n.size ≤ n := Nat.size_le.mpr Nat.lt_two_pow_self
  simp only [input,AxisProduct.packet,List.length_append,SystemFrames.frame_length,size,
    rational_linear_system_encoding_size] at *
  omega

theorem measured : ∃ p : Polynomial ℕ, ∀ {r d : ℕ}
    (A : Matrix (Fin r) (Fin d) ℚ) (b : Fin r → ℚ) (M D : Shape d) (a : Fin d → ℚ),
    ∃ t, Trace routine (input A b M D a) [result A b M D a] t ∧
      t ≤ p.eval (size A b M a + rational_matrix_encoding_size D) ∧
      (M * D = 1 → t ≤ p.eval (size A b M a)) := by
  obtain ⟨q,hq⟩ := rational_matrix_inverse_encoding_size_is_polynomially_bounded
  obtain ⟨p,hp⟩ := routine.polynomial
  refine ⟨p.comp (25 * X + 7 * q + 12),?_⟩
  intro r d A b M D a
  obtain ⟨t,ht,hb⟩ := exact_steps (emitted A b M D a)
  rw [← hp] at hb
  have h := input_length A b M D a
  refine ⟨t,ht,hb.trans ?_,fun hi => hb.trans ?_⟩
  · rw [eval_comp]
    apply evalMono
    simp only [eval_add,eval_mul,eval_X,eval_ofNat]
    omega
  · have he := hq d M (unit_of_right M D hi)
    rw [Matrix.inv_eq_right_inv hi] at he
    have hm : rational_matrix_encoding_size M ≤ size A b M a :=
      (Nat.le_add_right _ (EncodingSize.rationalVector a)).trans (Nat.le_add_left _ _)
    have := he.trans (evalMono q hm)
    rw [eval_comp]
    apply evalMono
    simp only [eval_add,eval_mul,eval_X,eval_ofNat]
    omega

theorem bounded_certificate : ∃ p : Polynomial ℕ, ∀ {r d : ℕ}
    (A : Matrix (Fin r) (Fin d) ℚ) (b : Fin r → ℚ) (M : Shape d) (a : Fin d → ℚ),
    (IsUnit M.det ∧ E M a ⊆ rational_matrix_polyhedron A b) ↔
      ∃ (D : Shape d) (t : ℕ), Trace routine (input A b M D a) [true] t ∧
        (input A b M D a).length + t ≤ p.eval (size A b M a) := by
  obtain ⟨q,hq⟩ := rational_matrix_inverse_encoding_size_is_polynomially_bounded
  obtain ⟨p,hp⟩ := measured
  refine ⟨25 * X + 7 * q + 12 + p,?_⟩
  intro r d A b M a
  rw [← complete A b M a]
  constructor
  · rintro ⟨D,hD⟩
    have hi := ((correct A b M D a).mp hD).1
    obtain ⟨t,ht,_,hb⟩ := hp A b M D a
    rw [hD] at ht
    refine ⟨D,t,ht,?_⟩
    rw [eval_add]
    refine Nat.add_le_add ((input_length A b M D a).trans ?_) (hb hi)
    have he := hq d M (unit_of_right M D hi)
    rw [Matrix.inv_eq_right_inv hi] at he
    have hm : rational_matrix_encoding_size M ≤ size A b M a :=
      (Nat.le_add_right _ (EncodingSize.rationalVector a)).trans (Nat.le_add_left _ _)
    have := he.trans (evalMono q hm)
    simp only [eval_add,eval_mul,eval_X,eval_ofNat]
    omega
  · rintro ⟨D,t,ht,_⟩
    obtain ⟨_,hu,_⟩ := hp A b M D a
    have e := Option.some.inj (hu.1.symm.trans ht.1)
    exact ⟨D,(List.cons.inj (Prod.mk.inj e).1).1⟩

end FlatnessBits.AxisInner
