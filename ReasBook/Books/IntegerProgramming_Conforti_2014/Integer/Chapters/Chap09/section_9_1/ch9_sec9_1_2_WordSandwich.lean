/-
Authors: Ziyu Wang, Zaiwen Wen
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: TropicalFatFish/ReasBook-integer-programming@d380aaa277a7a97379616d8bd2809e751c1052f4:ReasBook/Books/IntegerProgramming_Conforti_2014/README.md (Confirmed formalization attribution).
Attribution scope: project formalization contributors, confirmed by the submitter on 2026-11-04.
-/

/- Released under Apache 2.0 license as described in the file LICENSE. -/
import IntegerProgramming_Conforti_2014.Integer.Chapters.Chap09.section_9_1.ch9_sec9_1_2_WordInner
import IntegerProgramming_Conforti_2014.Integer.Chapters.Chap09.section_9_1.ch9_sec9_1_2_WordOuter
import IntegerProgramming_Conforti_2014.Integer.Chapters.Chap09.section_9_1.ch9_sec9_1_2_ExactRounding

/-! Both inclusions, now evaluating the linear, quadratic and feasibility
expressions using counted binary arithmetic instead of just comparing the
final scalars. The determinant, inverse and projection are host computations. -/
namespace FlatnessBits.WordSandwich
open FlatnessGeometry
open Columns (Shape)
variable {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℚ) (b : Fin m → ℚ)
    (C : Shape n) (a : Fin n → ℚ)

def test : Option (Bool × ℕ) :=
  if C.det ≠ 0 ∧ BoundedTest.check A b = true then do
    let (inner,t) ← WordInner.test A b a C
    if !inner then return (false,t)
    let (outer,u) ← WordOuter.test A b C a
    return (outer,t+u)
  else some (false, 0)

def subtotal : ℕ :=
  if C.det ≠ 0 ∧ BoundedTest.check A b = true then
    WordInner.subtotal A b (Checked.shapeInverse (innerMatrix C)) a +
      if InnerTest.check A b (innerMatrix C) a then WordOuter.subtotal A b C a else 0
  else 0

theorem execution : test A b C a = some (ExactRounding.check A b C a, subtotal A b C a) := by
  by_cases hc : C.det ≠ 0
  · have hi := WordInner.test_spec A b a C (isUnit_iff_ne_zero.mpr hc)
    cases hb : BoundedTest.check A b <;> cases he : InnerTest.check A b (innerMatrix C) a <;>
      simp [test,subtotal,hc,ExactRounding.check,hb,hi,he,WordOuter.test_spec]
  · simp [test,subtotal,hc,ExactRounding.check]

theorem correct : (∃ t, test A b C a = some (true, t)) ↔
    IsUnit C.det ∧ E (innerMatrix C) a ⊆ rational_matrix_polyhedron A b ∧
    rational_matrix_polyhedron A b ⊆ E C a := by
  rw [execution, ← ExactRounding.check_iff]
  simp

def size := n + rational_linear_system_encoding_size A b + rational_linear_system_encoding_size C a

theorem size_rows : m ≤ size A b C a := by
  have := vector_size_ge b
  unfold size rational_linear_system_encoding_size
  omega

theorem size_dim : n ≤ size A b C a := by
  unfold size
  omega

theorem bound (s : ℕ)
    (hi : IsUnit C.det → WordInner.size A b (Checked.shapeInverse (innerMatrix C)) a ≤ s)
    (ho : ∀ r, IsUnit (A.submatrix r id).det →
      WordMembership.size A b (VertexTest.candidate A b r) ≤ s ∧
      WordMembership.size C a (VertexTest.candidate A b r) ≤ s) :
    subtotal A b C a ≤ m * 2 * FractionCost.limit (WordInner.width s) +
      m^n * WordOuter.rowLimit s := by
  rw [subtotal]
  split
  · rename_i h
    have hs := hi (isUnit_iff_ne_zero.mpr h.1)
    apply Nat.add_le_add
    · apply (WordInner.subtotal_bound _ _ _ _).trans
      apply Nat.mul_le_mul_left
      apply FractionCost.mono
      unfold WordInner.width
      gcongr
    · split
      · exact WordOuter.subtotal_bound A b C a s ho
      · exact Nat.zero_le _
  · exact Nat.zero_le _

end FlatnessBits.WordSandwich
