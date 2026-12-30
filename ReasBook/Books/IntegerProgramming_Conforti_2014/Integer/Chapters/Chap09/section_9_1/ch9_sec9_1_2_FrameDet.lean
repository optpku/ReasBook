/-
Authors: Ziyu Wang, Zaiwen Wen
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: TropicalFatFish/ReasBook-integer-programming@d380aaa277a7a97379616d8bd2809e751c1052f4:ReasBook/Books/IntegerProgramming_Conforti_2014/README.md (Confirmed formalization attribution).
Attribution scope: project formalization contributors, confirmed by the submitter on 2026-11-04.
-/

/- Released under Apache 2.0 license as described in the file LICENSE. -/
import IntegerProgramming_Conforti_2014.Integer.Chapters.Chap09.section_9_1.ch9_sec9_1_2_PeakSize
import IntegerProgramming_Conforti_2014.Integer.Chapters.Chap09.section_9_1.ch9_sec9_1_2_WordVertices
import IntegerProgramming_Conforti_2014.Integer.Chapters.Chap09.section_9_1.ch9_sec9_1_2_CramerIdentity

/-! Determinants with expression entries, including the coordinate subtractions.
The bound is polynomial in the entry lengths for each fixed dimension. -/

namespace FlatnessBits.FrameDet
open FractionExpr FractionRows Polynomial

def expr : {n : ℕ} → Matrix (Fin n) (Fin n) Expr → Expr
  | 0, _ => .lit 1
  | n + 1, C => total (fun j : Fin (n + 1) ↦
      .mul (.mul (.lit ((-1 : ℚ) ^ j.val)) (C 0 j))
        (expr (C.submatrix Fin.succ j.succAbove)))

theorem expr_val {n : ℕ} (C : Matrix (Fin n) (Fin n) Expr) : val (expr C) = (C.map val).det := by
  induction n with
  | zero => simp [expr, val]
  | succ n ih =>
    rw [expr, total_val, Matrix.det_succ_row_zero]
    exact Finset.sum_congr rfl fun j _ ↦ by simp only [val, ih]; rfl

private theorem sign_size (j : ℕ) : EncodingSize.rational ((-1 : ℚ) ^ j) = 3 := by
  rcases neg_one_pow_eq_or ℚ j with h | h <;> rw [h] <;> decide

/-- The same upper bound on individual entries is inherited by each minor. -/
theorem entry_bound (n : ℕ) :
    ∃ p : Polynomial ℕ, ∀ (A : Matrix (Fin n) (Fin n) Expr) (s : ℕ),
      (∀ i j, weight (A i j) ≤ s) → weight (expr A) ≤ p.eval s := by
  induction n with
  | zero =>
    refine ⟨C 5, fun A s _ ↦ ?_⟩
    rw [expr, eval_C]
    decide
  | succ n ih =>
    obtain ⟨p, hp⟩ := ih
    refine ⟨C 4 + C (n+1) * (X + p + C 11), fun A s hs ↦ ?_⟩
    rw [expr, total_weight]
    simp only [eval_add, eval_C, eval_mul, eval_X]
    apply Nat.add_le_add_left
    rw [show (n+1) * (s + p.eval s + 11) = ∑ _ : Fin (n+1), (s + p.eval s + 11) by simp]
    apply Finset.sum_le_sum
    intro j _
    have h := hp (A.submatrix Fin.succ j.succAbove) s fun i k ↦ hs i.succ (j.succAbove k)
    have := hs 0 j
    simp only [weight, sign_size]
    omega

variable {n : ℕ}
abbrev Point (d : ℕ) := Fin d → ℚ
abbrev Frame (d : ℕ) := Fin d → Point d

def matrix (u : Point n) (v : Frame n) := Matrix.of fun i j ↦ v j i - u i

def tree (u : Point n) (v : Frame n) :=
  expr (Matrix.of fun i j ↦ .sub (.lit (v j i)) (.lit (u i)))

theorem tree_val (u : Point n) (v : Frame n) :
    val (tree u v) = (matrix u v).det := by
  rw [tree, expr_val]
  rfl

def compareVol (u : Point n) (v w : Frame n) : Expr :=
  .sub (.mul (tree u v) (tree u v)) (.mul (tree u w) (tree u w))

theorem compare_spec (u : Point n) (v w : Frame n) :
    FractionEval.test (compareVol u v w) =
      some (decide (|(matrix u w).det| ≤ |(matrix u v).det|),
        FractionEval.steps (compareVol u v w)) := by
  rw [FractionEval.test_spec]
  have he : 0 ≤ val (compareVol u v w) ↔ |(matrix u w).det| ≤ |(matrix u v).det| := by
    rw [compareVol, val, val, val, tree_val, tree_val, sub_nonneg, ← sq, ← sq, sq_le_sq]
  simp only [he]

def From (xs : List (Point n)) (v : Frame n) : Prop := ∀ j, v j ∈ xs

theorem bound (d : ℕ) :
    ∃ p : Polynomial ℕ, ∀ (xs : List (Point d)) (u : Point d) (v w : Frame d),
      u ∈ xs → From xs v → From xs w →
        FractionEval.steps (compareVol u v w) ≤ p.eval (PeakSize.peak xs) := by
  obtain ⟨p,hp⟩ := entry_bound d
  let q := p.comp (2*X + 6)
  refine ⟨WordPolynomial.limit (4*q+6), ?_⟩
  intro xs u v w hu hv hw
  have he (y : Point d) (hy : y ∈ xs) (i : Fin d) :
      EncodingSize.rational (y i) ≤ PeakSize.peak xs :=
    (Finset.single_le_sum (f := fun j ↦ EncodingSize.rational (y j))
      (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ i)).trans (PeakSize.mem xs y hy)
  have ht (z : Frame d) (hz : From xs z) : weight (tree u z) ≤ q.eval (PeakSize.peak xs) := by
    simp only [q, eval_comp, eval_add, eval_mul, eval_X, eval_ofNat]
    apply hp
    intro i j
    have h₁ := he u hu i
    have h₂ := he _ (hz j) i
    simp only [Matrix.of_apply, weight]
    omega
  rw [WordPolynomial.limit_eval, eval_add, eval_mul, eval_ofNat, eval_ofNat]
  apply (FractionCost.bound _).trans
  apply FractionCost.mono
  have h₁ := ht v hv
  have h₂ := ht w hw
  simp only [compareVol, weight]
  omega

end FlatnessBits.FrameDet
