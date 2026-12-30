/-
Authors: Ziyu Wang, Zaiwen Wen
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: TropicalFatFish/ReasBook-integer-programming@d380aaa277a7a97379616d8bd2809e751c1052f4:ReasBook/Books/IntegerProgramming_Conforti_2014/README.md (Confirmed formalization attribution).
Attribution scope: project formalization contributors, confirmed by the submitter on 2026-11-04.
-/

/- Released under Apache 2.0 license as described in the file LICENSE. -/
import IntegerProgramming_Conforti_2014.Integer.Chapters.Chap09.section_9_1.ch9_sec9_1_2_FrameDet

/-! Form the matrix of differences using metered word subtraction. -/
namespace FlatnessBits.WordFrameMatrix
open FrameDet FractionExpr Polynomial
variable {n : ℕ} (u : Point n) (z : Frame n)

def entry (i j : Fin n) : Expr := .sub (.lit (z j i)) (.lit (u i))

def run : Option (Columns.Shape n × ℕ) := do
  let (a,t) ← FractionValue.tabulate n fun i ↦
    FractionValue.tabulate n fun j ↦ FractionValue.eval (entry u z i j)
  return (Matrix.of a,t)

def cost := ∑ i, ∑ j, FractionEval.charge (weight (entry u z i j)) (entry u z i j)

theorem execution : run u z = some (matrix u z, cost u z) := by
  have h := FractionValue.tabulate_spec n
    (fun i ↦ FractionValue.tabulate n fun j ↦ FractionValue.eval (entry u z i j))
    (fun i j ↦ z j i - u i)
    (fun i ↦ ∑ j, FractionEval.charge (weight (entry u z i j)) (entry u z i j))
    (fun i ↦ FractionValue.tabulate_spec n _ _ _ (fun j ↦ FractionValue.execution (entry u z i j)))
  rw [run,h]
  rfl

theorem polynomial (d : ℕ) :
    ∃ p : Polynomial ℕ, ∀ (xs : List (Point d)) (u : Point d) (z : Frame d),
      u ∈ xs → From xs z →
      cost u z + rational_matrix_encoding_size (matrix u z) ≤ p.eval (PeakSize.peak xs) := by
  let w : Polynomial ℕ := 2 * X + 6
  refine ⟨C d * (C d * (WordPolynomial.limit w + 2 * w)), ?_⟩
  intro xs u z hu hz
  let s := PeakSize.peak xs
  have he (y : Point d) (hy : y ∈ xs) (i : Fin d) :
      EncodingSize.rational (y i) ≤ s :=
    (Finset.single_le_sum (f := fun j ↦ EncodingSize.rational (y j))
      (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ i)).trans (PeakSize.mem xs y hy)
  have hw (i j : Fin d) : weight (entry u z i j) ≤ w.eval s := by
    have h1 := he u hu i
    have h2 := he _ (hz j) i
    simp only [entry, weight, w, eval_add, eval_mul, eval_ofNat, eval_X]
    omega
  simp only [eval_mul, eval_add, eval_C, eval_ofNat, WordPolynomial.limit_eval]
  unfold cost rational_matrix_encoding_size EncodingSize.rationalVector
  rw [← Finset.sum_add_distrib]
  have hc (r : ℕ) : d * r = ∑ _ : Fin d, r := by simp
  rw [hc]
  refine Finset.sum_le_sum fun i _ ↦ ?_
  rw [← Finset.sum_add_distrib,hc]
  refine Finset.sum_le_sum fun j _ ↦ Nat.add_le_add ?_ ?_
  · exact (FractionValue.bound _).trans (FractionCost.mono (hw i j))
  · exact (VertexLength.reduced_size (entry u z i j)).trans (Nat.mul_le_mul_left _ (hw i j))

end FlatnessBits.WordFrameMatrix
