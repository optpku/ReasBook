/-
Authors: Ziyu Wang, Zaiwen Wen
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: TropicalFatFish/ReasBook-integer-programming@d380aaa277a7a97379616d8bd2809e751c1052f4:ReasBook/Books/IntegerProgramming_Conforti_2014/README.md (Confirmed formalization attribution).
Attribution scope: project formalization contributors, confirmed by the submitter on 2026-11-04.
-/

/- Released under Apache 2.0 license as described in the file LICENSE. -/
import IntegerProgramming_Conforti_2014.Integer.Chapters.Chap09.section_9_1.ch9_sec9_1_2_CentralTotal

namespace FlatnessBits.Rounded
open scoped Matrix
open Central
variable {ι : Type}

/-- Absolute determinant error near the identity, including dimension zero. -/
theorem products {e : ℝ} (he : 0 ≤ e) (f g : ι → ℝ)
    (hf : ∀ i, |f i| ≤ 2) (hg : ∀ i, |g i| ≤ 1) (hd : ∀ i, |f i - g i| ≤ e)
    (s : Finset ι) :
    |∏ i ∈ s, f i - ∏ i ∈ s, g i| ≤ s.card * 2 ^ s.card * e := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s h ih =>
    have hx : |∏ i ∈ s, f i| ≤ 2 ^ s.card := by
      rw [Finset.abs_prod]
      simpa using Finset.prod_le_prod (s := s) (fun i _ => abs_nonneg (f i)) (fun i _ => hf i)
    rw [Finset.prod_insert h,Finset.prod_insert h,Finset.card_insert_of_notMem h]
    let x := ∏ i ∈ s, f i
    let y := ∏ i ∈ s, g i
    rw [show f a * x - g a * y = (f a - g a) * x + g a * (x - y) by ring]
    apply (abs_add_le _ _).trans
    rw [abs_mul,abs_mul]
    apply (add_le_add (mul_le_mul (hd a) hx (abs_nonneg _) he)
      (mul_le_mul (hg a) ih (abs_nonneg _) zero_le_one)).trans
    rw [Nat.cast_add,Nat.cast_one,pow_succ]
    nlinarith [show 0 ≤ ((s.card : ℝ) + 1) * 2 ^ s.card * e by positivity]

variable [Fintype ι] [DecidableEq ι]

theorem det_gap (E : Matrix ι ι ℝ) {e : ℝ} (he : 0 ≤ e) (hu : e ≤ 1)
    (h : ∀ i j, |E i j| ≤ e) :
    |(1 + E).det - 1| ≤ (Fintype.card ι).factorial *
      ((Fintype.card ι : ℝ) * 2 ^ Fintype.card ι * e) := by
  have ho (i j : ι) : |(1 : Matrix ι ι ℝ) i j| ≤ 1 := by
    by_cases hij : i = j <;> simp [Matrix.one_apply,hij]
  have ha (i j : ι) : |(1 + E) i j| ≤ 2 := by
    rw [Matrix.add_apply]
    exact (abs_add_le _ _).trans (by linarith [h i j,ho i j])
  have hd (i j : ι) : |(1 + E) i j - (1 : Matrix ι ι ℝ) i j| ≤ e := by
    rw [Matrix.add_apply,add_sub_cancel_left]
    exact h i j
  conv_lhs => rhs; rw [← Matrix.det_one (R := ℝ) (n := ι)]
  rw [Matrix.det_apply,Matrix.det_apply,← Finset.sum_sub_distrib]
  apply (Finset.abs_sum_le_sum_abs _ _).trans
  have hv (σ : Equiv.Perm ι) := products he (fun i => (1 + E) (σ i) i)
    (fun i => (1 : Matrix ι ι ℝ) (σ i) i) (fun i => ha _ _) (fun i => ho _ _)
    (fun i => hd _ _) Finset.univ
  rw [← Fintype.card_perm (α := ι),← Finset.card_univ,← nsmul_eq_mul,← Finset.sum_const]
  apply Finset.sum_le_sum
  intro σ _
  rw [← smul_sub]
  rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with hs|hs
  · simpa [hs] using hv σ
  · simpa [hs,abs_sub_comm] using hv σ

end FlatnessBits.Rounded
