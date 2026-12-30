/-
Authors: Ziyu Wang, Zaiwen Wen
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: TropicalFatFish/ReasBook-integer-programming@d380aaa277a7a97379616d8bd2809e751c1052f4:ReasBook/Books/IntegerProgramming_Conforti_2014/README.md (Confirmed formalization attribution).
Attribution scope: project formalization contributors, confirmed by the submitter on 2026-11-04.
-/

/- Released under Apache 2.0 license as described in the file LICENSE. -/
import IntegerProgramming_Conforti_2014.Integer.Chapters.Chap09.section_9_1.ch9_sec9_1_2_WidthEnergy
import IntegerProgramming_Conforti_2014.Integer.Chapters.Chap09.section_9_5.ch9_sec9_5_exercise_9_10_RestoreSize

/-! Select the earliest longest column. Each comparison evaluates the
difference of two squared norms with signed words. The subtotal covers
those word operations, excluding list traversal and expression assembly. -/
namespace FlatnessBits.WordLongest
open FractionExpr Polynomial
variable {α : Type} {n : ℕ}

/-- Scan from right to left, so a zero difference selects the earlier index. -/
def scan (e : α → Expr) : List α → Option (Option α × ℕ)
  | [] => some (none, 0)
  | i :: xs => do
    let (best, t) ← scan e xs
    match best with
    | none => return (some i, t)
    | some j =>
      let (b, u) ← FractionEval.test (.sub (e i) (e j))
      return (some (if b then i else j), t + u)

theorem scan_spec (e : α → Expr) (w : ℕ) (hw : ∀ i, weight (e i) ≤ w) (xs : List α) :
    ∃ t, scan e xs = some (xs.argmax (fun i ↦ val (e i)), t) ∧
      t ≤ (xs.length - 1) * FractionCost.limit (w + w + 2) := by
  induction xs with
  | nil => exact ⟨0, rfl, by simp⟩
  | cons i xs ih =>
    obtain ⟨t, ht, hb⟩ := ih
    rw [List.argmax_cons]
    cases hj : xs.argmax (fun k ↦ val (e k)) with
    | none =>
      rw [hj] at ht
      refine ⟨t, by simp [scan, ht], hb.trans ?_⟩
      exact Nat.mul_le_mul_right _ (by simp)
    | some j =>
      rw [hj] at ht
      let d := Expr.sub (e i) (e j)
      refine ⟨t + FractionEval.steps d, ?_, ?_⟩
      · by_cases h : val (e i) < val (e j)
        · simp [scan, ht, FractionEval.test_spec, val, sub_nonneg, h, not_le.mpr h, d]
        · simp [scan, ht, FractionEval.test_spec, val, sub_nonneg, h, le_of_not_gt h, d]
      · have hu := (FractionCost.bound d).trans (FractionCost.mono
          (show weight d ≤ w + w + 2 from Nat.add_le_add_right
            (Nat.add_le_add (hw i) (hw j)) 2))
        have hx : 0 < xs.length := by
          cases xs with
          | nil => simp at hj
          | cons => simp
        refine (Nat.add_le_add hb hu).trans ?_
        rw [← Nat.succ_mul, List.length_cons]
        exact Nat.mul_le_mul_right _ (by omega)

def energy (C : Columns.Shape n) (V : Columns.ZMatrix n) (i : Fin n) :=
  WidthEnergy.normSq C.transpose (V.col i)

theorem energy_value (C : Columns.Shape n) (V : Columns.ZMatrix n) (i : Fin n) :
    val (energy C V i) = Columns.square (Columns.change C V) i := by
  simp only [energy, WidthEnergy.evaluates, Matrix.transpose_transpose, pow_two,
    Columns.square, Columns.change, dotProduct, Matrix.col_apply, Matrix.mul_apply,
    Matrix.map_apply, Matrix.mulVec, Int.coe_castRingHom]

theorem column_size (V : Columns.ZMatrix n) (i : Fin n) :
    EncodingSize.integerVector (V.col i) ≤ RestoreSize.matrixSize V := by
  rw [EncodingSize.integerVector_eq_sum, RestoreSize.matrixSize]
  exact Finset.sum_le_sum fun j _ ↦ RestoreSize.entry_size (V j) i

def run (C : Columns.Shape n) (V : Columns.ZMatrix n) : Option (Option (Fin n) × ℕ) :=
  scan (energy C V) (List.finRange n)

theorem certified : ∃ p : Polynomial ℕ, ∀ {n : ℕ} (C : Columns.Shape n) (V : Columns.ZMatrix n),
    ∃ t, run C V = some (Columns.longest (Columns.change C V), t) ∧
      t ≤ p.eval (rational_matrix_encoding_size C + RestoreSize.matrixSize V) := by
  refine ⟨X * WordPolynomial.limit (WidthEnergy.envelope + WidthEnergy.envelope + 2), ?_⟩
  intro n C V
  let s := rational_matrix_encoding_size C + RestoreSize.matrixSize V
  have hw (i : Fin n) : weight (energy C V i) ≤ WidthEnergy.envelope.eval s := by
    refine (WidthEnergy.bound C.transpose (V.col i)).trans (evalMono _ ?_)
    rw [WidthEnergy.size, WidthEnergy.transpose_size]
    exact Nat.add_le_add (le_refl _) (column_size V i)
  obtain ⟨t, ht, hb⟩ := scan_spec (energy C V) _ hw (List.finRange n)
  refine ⟨t, ?_, ?_⟩
  · simpa only [run, Columns.longest, energy_value] using ht
  · have hn : n ≤ s := by
      by_cases h : n = 0
      · exact h ▸ Nat.zero_le _
      · let i : Fin n := ⟨0, Nat.pos_of_ne_zero h⟩
        exact (WidthEnergy.arity (V.col i)).trans ((column_size V i).trans (Nat.le_add_left _ _))
    simp only [List.length_finRange] at hb
    rw [eval_mul, eval_X, WordPolynomial.limit_eval, eval_add, eval_add, eval_ofNat]
    exact hb.trans (Nat.mul_le_mul_right _ ((Nat.sub_le n 1).trans hn))

end FlatnessBits.WordLongest
