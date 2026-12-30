/-
Authors: Ziyu Wang, Zaiwen Wen
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: TropicalFatFish/ReasBook-integer-programming@d380aaa277a7a97379616d8bd2809e751c1052f4:ReasBook/Books/IntegerProgramming_Conforti_2014/README.md (Confirmed formalization attribution).
Attribution scope: project formalization contributors, confirmed by the submitter on 2026-11-04.
-/

/- Released under Apache 2.0 license as described in the file LICENSE. -/
import IntegerProgramming_Conforti_2014.Integer.Chapters.Chap09.section_9_1.ch9_sec9_1_2_CentralAdvance

namespace FlatnessBits.Central
open scoped Matrix
variable {ι : Type} [Fintype ι]

def Box (S : State ι) (w : ι → ℝ) (ρ : ℝ) :=
  ∀ x, (∀ i, |x i - w i| ≤ ρ) → covers S x

theorem coordinate (v : ι → ℝ) (i : ι) : |v i| ≤ rad v := by
  apply le_of_sq_le_sq _ (nn _)
  rw [sq_abs,square,sq]
  exact Finset.single_le_sum (f := fun j => v j * v j)
    (fun j _ => mul_self_nonneg _) (Finset.mem_univ i)

theorem dot_bound (v x : ι → ℝ) (r : ℝ) (h : ∀ i, |x i| ≤ r) :
    v ⬝ᵥ x ≤ (Fintype.card ι : ℝ) * r * rad v := by
  calc
    _ ≤ ∑ _ : ι, r * rad v := by
      apply Finset.sum_le_sum
      intro i _
      apply (le_abs_self _).trans
      rw [abs_mul,mul_comm]
      exact mul_le_mul (h i) (coordinate _ _) (abs_nonneg _) ((abs_nonneg _).trans (h i))
    _ = _ := by simp [mul_assoc]

variable [DecidableEq ι]
def initial (ι : Type) [Fintype ι] [DecidableEq ι] (q : ℕ) : State ι :=
  ((2 ^ q : ℚ) • (1 : Sq ι),0)

theorem start (q : ℕ) :
    volume (initial ι q) = ((2 : ℝ) ^ q) ^ Fintype.card ι ∧
    realMat (initial ι q).1 = ((2 : ℝ) ^ q) • (1 : Matrix ι ι ℝ) := by
  have h : realMat (initial ι q).1 = ((2 : ℝ) ^ q) • (1 : Matrix ι ι ℝ) := by
    ext i j
    by_cases hij : i = j <;> simp [realMat,initial,hij]
  refine ⟨?_,h⟩
  rw [volume,h,Matrix.det_smul,Matrix.det_one,mul_one,abs_of_pos (by positivity)]

theorem initial_box (q : ℕ) (w : ι → ℝ) (ρ r : ℝ) (hw : ∀ i, |w i| + ρ ≤ r)
    (hq : (Fintype.card ι : ℝ) * r ≤ 2 ^ q) :
    Box (initial ι q) w ρ := by
  intro x hx v
  have hc : col (initial ι q).2 = 0 := by ext; simp [col,initial]
  rw [hc,sub_zero,(start (ι := ι) q).2,Matrix.vecMul_smul,Matrix.vecMul_one,scale _ (by positivity)]
  apply le_trans _ (mul_le_mul_of_nonneg_right hq (nn v))
  apply dot_bound
  intro i
  have ha := abs_add_le (w i) (x i - w i)
  rw [add_sub_cancel] at ha
  exact ha.trans ((add_le_add le_rfl (hx i)).trans (hw i))

end FlatnessBits.Central
