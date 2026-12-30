/-
Authors: Ziyu Wang, Zaiwen Wen
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: TropicalFatFish/ReasBook-integer-programming@d380aaa277a7a97379616d8bd2809e751c1052f4:ReasBook/Books/IntegerProgramming_Conforti_2014/README.md (Confirmed formalization attribution).
Attribution scope: project formalization contributors, confirmed by the submitter on 2026-11-04.
-/

/- Released under Apache 2.0 license as described in the file LICENSE. -/
import IntegerProgramming_Conforti_2014.Integer.Chapters.Chap09.section_9_1.ch9_sec9_1_2_AxisInverse
import IntegerProgramming_Conforti_2014.Integer.Chapters.Chap09.section_9_1.ch9_sec9_1_2_TrialInner

/-! The inner inclusion of 9.7(2) with a checked inverse. The affine
matrix, its proposed inverse and the center are all data on the tape. -/
namespace FlatnessBits.AxisInner
open Binary BitRoutine AxisProduct AxisFold FieldOps FlatnessGeometry
open RowBounded (both and_bits)
open TrialBits (sqr squared)
open VertexQuotient (literal constantQ)
open scoped Matrix
attribute [local irreducible] AxisProduct.entry AxisProduct.slack AxisFold.dot AxisFold.every
  AxisInverse.routine TrialBits.le TrialBits.sqr
variable {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℚ) (b : Fin m → ℚ)
  (M D : Matrix (Fin n) (Fin n) ℚ) (a : Fin n → ℚ)

def safe (i : Fin m) :=
  let u := (A * D) i
  let r := (b - A *ᵥ a) i
  0 ≤ r ∧ u ⬝ᵥ u ≤ r ^ 2

instance (i : Fin m) : Decidable (safe A b D a i) := by unfold safe; infer_instance

def testRow := both (TrialBits.le (literal 0) slack)
  (TrialBits.le (dot rowDim entry entry) (sqr slack))

theorem tested (i : Fin m) :
    testRow.Emits (natural i.val ++ packet A b D a) [decide (safe A b D a i)] := by
  have h := margin A b D a i
  have g := product A b D a i
  have r := evaluated (columns A b D a i) ((A * D) i) ((A * D) i) g g
  have hx := and_bits (TrialBits.compare (constantQ 0 _) h) (TrialBits.compare r (squared h))
  have eq (P Q : Prop) [Decidable P] [Decidable Q] :
      (decide P && decide Q) = decide (P ∧ Q) := by
    apply Bool.eq_iff_iff.mpr
    simp
  rw [eq] at hx
  exact hx

def testRows := every rowCount testRow

theorem tested_all :
    testRows.Emits (packet A b D a) [decide (∀ i, safe A b D a i)] :=
  verified (rows A b D a) _ (tested A b D a)

def input := frame (system A b) ++ packet M a D a
def routine := both (drop.seq AxisInverse.routine) (drop.tail.seq testRows)

def result := decide (M * D = 1) && decide (∀ i, safe A b D a i)

theorem emitted : routine.Emits (input A b M D a) [result A b M D a] :=
  and_bits (chain (dropped _ _) (AxisInverse.emitted M D a a))
    (chain (second _ (dropped _ _)) (tested_all A b D a))

theorem unit_of_right (h : M * D = 1) : IsUnit M.det := by
  have e := congrArg Matrix.det h
  rw [Matrix.det_mul,Matrix.det_one] at e
  rw [isUnit_iff_ne_zero]
  intro h0
  simp [h0] at e

theorem agrees :
    result A b M D a = (decide (M * D = 1) && InnerTest.check A b M a) := by
  by_cases h : M * D = 1
  · have hd := unit_of_right M D h
    have hi : M⁻¹ = D := Matrix.inv_eq_right_inv h
    apply Bool.eq_iff_iff.mpr
    simp only [result,Bool.and_eq_true,decide_eq_true_eq,InnerTest.check,Checked.inverse_q M hd,
      hi,hd.ne_zero,ne_eq,not_false_eq_true,true_and,safe]
  · simp [result,h]

theorem correct : result A b M D a = true ↔
    M * D = 1 ∧ E M a ⊆ rational_matrix_polyhedron A b := by
  rw [agrees,Bool.and_eq_true,decide_eq_true_eq]
  exact and_congr_right fun h => InnerTest.check_iff A b M a (unit_of_right M D h)

theorem complete : (∃ D, result A b M D a = true) ↔
    IsUnit M.det ∧ E M a ⊆ rational_matrix_polyhedron A b := by
  constructor
  · rintro ⟨D,h⟩
    obtain ⟨hi,hc⟩ := (correct A b M D a).mp h
    exact ⟨unit_of_right M D hi,hc⟩
  · rintro ⟨hu,hc⟩
    exact ⟨M⁻¹,(correct A b M _ a).mpr ⟨Matrix.mul_nonsing_inv M hu,hc⟩⟩

end FlatnessBits.AxisInner
