/-
Authors: Ziyu Wang, Zaiwen Wen
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: TropicalFatFish/ReasBook-integer-programming@d380aaa277a7a97379616d8bd2809e751c1052f4:ReasBook/Books/IntegerProgramming_Conforti_2014/README.md (Confirmed formalization attribution).
Attribution scope: project formalization contributors, confirmed by the submitter on 2026-11-04.
-/

/- Released under Apache 2.0 license as described in the file LICENSE. -/
import IntegerProgramming_Conforti_2014.Integer.Chapters.Chap09.section_9_1.ch9_sec9_1_2_ClosestInteger
import IntegerProgramming_Conforti_2014.Integer.Chapters.Chap09.section_9_1.ch9_sec9_1_2_WordPoint
import IntegerProgramming_Conforti_2014.Integer.Chapters.Chap09.section_9_1.ch9_sec9_1_2_remark_9_9.AnswerSize

/-! Arithmetic instructions for the rounded coordinates of a rational center. -/
open scoped Matrix
namespace FlatnessBits.WordCoordinates
open Columns EncodingSize RestoreSize FractionExpr Polynomial
variable {n : ℕ}

def entry (a : Fin n → ℚ) (U : ZMatrix n) (i : Fin n) :=
  FractionRows.dot (WordPoint.input (U i)) a

theorem correct (a : Fin n → ℚ) (U : ZMatrix n) (i : Fin n) :
    val (entry a U i) = (U.map (Int.castRingHom ℚ) *ᵥ a) i := by
  rw [entry, FractionRows.dot_val]
  rfl

def size (a : Fin n → ℚ) (U : ZMatrix n) := rationalVector a + matrixSize U

theorem bound (a : Fin n → ℚ) (U : ZMatrix n) (i : Fin n) :
    weight (entry a U i) ≤ 4 + 9 * size a U := by
  rw [entry, FractionRows.dot_weight, size]
  have := vector_size_ge a
  have := WordPoint.cast_size (U i)
  have := row_size U i
  omega

def coord (a : Fin n → ℚ) (U : ZMatrix n) (i : Fin n) : Option (ℤ × ℕ) := do
  let (x,t) ← FractionValue.eval (entry a U i)
  let (z,u) ← ClosestInteger.run x
  return (z,t+u)

def run (a : Fin n → ℚ) (U : ZMatrix n) := FractionValue.tabulate n (coord a U)

theorem certified : ∃ p : Polynomial ℕ, ∀ {k : ℕ} (a : Fin k → ℚ) (U : ZMatrix k),
    ∃ t, run a U = some (AnswerSize.coordinates a U,t) ∧ t ≤ p.eval (size a U) := by
  obtain ⟨q,hq⟩ := ClosestInteger.certified
  let w : Polynomial ℕ := 4 + 9*X
  let r := WordPolynomial.limit w + q.comp (2*w)
  refine ⟨X*r, ?_⟩
  intro k a U
  have one (i : Fin k) : ∃ t, coord a U i = some (AnswerSize.coordinates a U i,t) ∧
      t ≤ r.eval (size a U) := by
    obtain ⟨u,hu,hb⟩ := hq (val (entry a U i))
    refine ⟨FractionEval.charge (weight (entry a U i)) (entry a U i) + u, ?_, ?_⟩
    · rw [correct] at hu
      simp only [coord, FractionValue.execution, Option.bind_eq_bind, Option.bind_some, hu,
        Option.pure_def, correct, AnswerSize.coordinates]
    · have hw : weight (entry a U i) ≤ w.eval (size a U) := by
        simpa only [w,eval_add,eval_mul,eval_ofNat,eval_X] using bound a U i
      unfold r
      rw [eval_add, WordPolynomial.limit_eval, eval_comp, eval_mul, eval_ofNat]
      exact Nat.add_le_add ((FractionValue.bound _).trans (FractionCost.mono hw))
        (hb.trans (evalMono q ((VertexLength.reduced_size _).trans (Nat.mul_le_mul_left 2 hw))))
  choose t ht hb using one
  refine ⟨_, FractionValue.tabulate_spec k _ _ t ht, ?_⟩
  rw [eval_mul, eval_X]
  apply (Finset.sum_le_sum (s := Finset.univ) fun i _ ↦ hb i).trans
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]
  exact Nat.mul_le_mul_right _ ((vector_size_ge a).trans (Nat.le_add_right _ _))

end FlatnessBits.WordCoordinates
