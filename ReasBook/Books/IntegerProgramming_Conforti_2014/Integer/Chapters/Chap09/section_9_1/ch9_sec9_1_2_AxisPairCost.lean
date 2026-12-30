/-
Authors: Ziyu Wang, Zaiwen Wen
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: TropicalFatFish/ReasBook-integer-programming@d380aaa277a7a97379616d8bd2809e751c1052f4:ReasBook/Books/IntegerProgramming_Conforti_2014/README.md (Confirmed formalization attribution).
Attribution scope: project formalization contributors, confirmed by the submitter on 2026-11-04.
-/

/- Released under Apache 2.0 license as described in the file LICENSE. -/
import IntegerProgramming_Conforti_2014.Integer.Chapters.Chap09.section_9_1.ch9_sec9_1_2_AxisAnswer
import IntegerProgramming_Conforti_2014.Integer.Chapters.Chap09.section_9_1.ch9_sec9_1_2_WordUnimodularInverse

/-! Bound both integer tables at the terminal step of the printed
procedure. This is a storage bound and does not charge for inversion. -/
namespace FlatnessBits.AxisPairCost
open Columns Polynomial EncodingSize Conforti96 PrintedTermination
open RestoreSize (matrixSize)
open WordUnimodularInverse (cast)
variable {n : ℕ}

theorem cast_lower (U : ZMatrix n) :
    matrixSize U ≤ rational_matrix_encoding_size (cast U) := by
  unfold matrixSize rational_matrix_encoding_size
  apply Finset.sum_le_sum
  intro i _
  unfold integerVector rationalVector
  apply Finset.sum_le_sum
  intro j _
  simp only [WordUnimodularInverse.cast,Matrix.map_apply,Int.coe_castRingHom,integer_eq,
    rational_eq,Rat.num_intCast,Rat.den_intCast,Nat.size_one]
  omega

theorem inverse : ∃ p : Polynomial ℕ, ∀ {d : ℕ} (V : ZMatrix d),
    IsUnit V.det → matrixSize V⁻¹ ≤ p.eval (matrixSize V) := by
  obtain ⟨p,hp⟩ := rational_matrix_inverse_encoding_size_is_polynomially_bounded
  refine ⟨p.comp (2 * X),?_⟩
  intro d V hv
  have he : (cast V)⁻¹ = cast (V⁻¹) := by
    apply Matrix.inv_eq_right_inv
    let f : ZMatrix d →+* Shape d := (Int.castRingHom ℚ).mapMatrix
    change f V * f (V⁻¹) = 1
    rw [← map_mul,Matrix.mul_nonsing_inv V hv,map_one]
  rw [eval_comp,eval_mul,eval_ofNat,eval_X]
  apply (cast_lower _).trans
  rw [← he]
  exact (hp d _ (WordUnimodularInverse.regular V hv)).trans
    (evalMono _ (WordUnimodularInverse.size V))

theorem terminal : ∃ p : Polynomial ℕ, ∀ {d : ℕ} (B : RationalBasis d) (a : Fin d → ℚ)
    (V : ZMatrix d) (s : ℕ), PrintedRun.run B = some (V,s) →
    (AxisPair.input V⁻¹ V B.basisMatrix a).length ≤
      p.eval (rational_linear_system_encoding_size B.basisMatrix a) := by
  obtain ⟨p,hp⟩ := PrintedBasisSize.matrices
  obtain ⟨q,hq⟩ := inverse
  refine ⟨16 * (q.comp p + p) + 8 * (X * X) + 4 * X + 2 + (7 * X + 2),?_⟩
  intro d B a V s he
  let l := rational_linear_system_encoding_size B.basisMatrix a
  have hb : B.encodingSize ≤ l := Nat.le_add_right _ (rationalVector a)
  have hd : d ≤ l := (vector_size_ge a).trans (Nat.le_add_left _ _)
  have hm := (hp B (index B)).trans (evalMono _ hb)
  have hv := PrintedHistory.valid B (index B)
  rw [PrintedTermination.output B he le_rfl] at hm hv
  have hu := (hq V hv).trans (evalMono _ hm)
  have hl := AxisCost.shape_length B.basisMatrix a
  have hh := Nat.mul_le_mul hd hd
  rw [AxisPair.length]
  simp only [eval_add,eval_mul,eval_ofNat,eval_X,eval_comp]
  unfold l at *
  omega

end FlatnessBits.AxisPairCost
