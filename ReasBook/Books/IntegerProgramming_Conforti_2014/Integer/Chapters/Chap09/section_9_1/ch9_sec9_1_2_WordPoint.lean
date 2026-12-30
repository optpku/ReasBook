/-
Authors: Ziyu Wang, Zaiwen Wen
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: TropicalFatFish/ReasBook-integer-programming@d380aaa277a7a97379616d8bd2809e751c1052f4:ReasBook/Books/IntegerProgramming_Conforti_2014/README.md (Confirmed formalization attribution).
Attribution scope: project formalization contributors, confirmed by the submitter on 2026-11-04.
-/

/- Released under Apache 2.0 license as described in the file LICENSE. -/
import IntegerProgramming_Conforti_2014.Integer.Chapters.Chap09.section_9_1.ch9_sec9_1_2_WordMembership
import IntegerProgramming_Conforti_2014.Integer.Chapters.Chap09.section_9_1.ch9_sec9_1_2_remark_9_9.PointTest

/-! Validate a supplied integer point in either representation. Charge
the word arithmetic using the original integer-vector encoding length. -/
namespace FlatnessBits.WordPoint
open WordMembership

variable {m n : ℕ}
def input (z : Fin n → ℤ) : Fin n → ℚ := fun i ↦ z i

theorem cast_size (z : Fin n → ℤ) :
    EncodingSize.rationalVector (input z) ≤ 2 * EncodingSize.integerVector z := by
  rw [EncodingSize.rationalVector_eq_sum, EncodingSize.integerVector_eq_sum,Finset.mul_sum]
  apply Finset.sum_le_sum
  intro i _
  simp only [input,EncodingSize.rational_eq,EncodingSize.integer_eq,Rat.num_intCast,
    Rat.den_intCast,show Nat.size 1 = 1 by decide]
  omega

theorem cast_real (z : Fin n → ℤ) : VertexTest.realVec (input z) = Int.cast ∘ z := by
  funext i
  simp [VertexTest.realVec,input]

theorem ellipsoid_receipt (C : Matrix (Fin n) (Fin n) ℚ) (a : Fin n → ℚ) (z : Fin n → ℤ) :
    ∃ t, ellipsoid (input z) C a = some (PointTest.check C a z, t) ∧
      t ≤ ballLimit (2 * PointTest.inputSize C a z) := by
  have he : VertexTest.inside C a (input z) = PointTest.check C a z := by
    apply Bool.eq_iff_iff.mpr
    rw [VertexTest.inside_iff,PointTest.check_iff,cast_real]
  rw [ellipsoid_spec,he]
  refine ⟨_,rfl,(ellipsoid_bound _ _ _).trans ?_⟩
  have hs : size C a (input z) ≤ 2 * PointTest.inputSize C a z := by
    have := cast_size z
    unfold size PointTest.inputSize
    omega
  apply FractionCost.mono
  gcongr

theorem poly_receipt (A : Matrix (Fin m) (Fin n) ℚ) (b : Fin m → ℚ) (z : Fin n → ℤ) :
    let s := 2 * (rational_linear_system_encoding_size A b + EncodingSize.integerVector z)
    (∃ t, poly A b (input z) = some (true, t) ∧ t ≤ s * FractionCost.limit (9*s+8)) ↔
      Int.cast ∘ z ∈ rational_matrix_polyhedron A b := by
  dsimp only
  rw [poly_spec, ← cast_real, ← VertexTest.feasible_iff]
  have hs : size A b (input z) ≤
      2 * (rational_linear_system_encoding_size A b + EncodingSize.integerVector z) := by
    have := cast_size z
    unfold size
    omega
  have ht := (poly_bound A b (input z)).trans (Nat.mul_le_mul hs
    (FractionCost.mono (Nat.add_le_add_right (Nat.mul_le_mul_left 9 hs) 8)))
  constructor
  · rintro ⟨t,he,_⟩
    exact (Prod.mk.inj (Option.some.inj he)).1
  · intro he
    rw [he]
    exact ⟨_,rfl,ht⟩

end FlatnessBits.WordPoint
