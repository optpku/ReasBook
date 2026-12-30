/-
Authors: Ziyu Wang, Zaiwen Wen
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: TropicalFatFish/ReasBook-integer-programming@d380aaa277a7a97379616d8bd2809e751c1052f4:ReasBook/Books/IntegerProgramming_Conforti_2014/README.md (Confirmed formalization attribution).
Attribution scope: project formalization contributors, confirmed by the submitter on 2026-11-04.
-/

/- Released under Apache 2.0 license as described in the file LICENSE. -/
import IntegerProgramming_Conforti_2014.Integer.Chapters.Chap09.section_9_1.ch9_sec9_1_2_RoundedSmall

namespace FlatnessBits.Rounded
open scoped Matrix
open Central
variable {ι : Type} [Fintype ι]

def bounded (S : State ι) (M : ℝ) :=
  (∀ i j, |realMat S.1 i j| ≤ M) ∧ (∀ i, |col S.2 i| ≤ M)

theorem rescale (k q : ℕ) :
    (4 * k + 1 : ℝ) * 2 ^ q + 1 ≤ (2 : ℝ) ^ (q + (k + 4)) := by
  have hk : (k : ℝ) ≤ 2 ^ k := by exact_mod_cast (show k ≤ 2 ^ k from Nat.lt_two_pow_self.le)
  have hq : (1 : ℝ) ≤ 2 ^ q := one_le_pow₀ (by norm_num)
  have ho : (1 : ℝ) ≤ 2 ^ k := one_le_pow₀ (by norm_num)
  rw [pow_add,pow_add]
  nlinarith only [mul_le_mul_of_nonneg_right hk (by positivity : (0:ℝ) ≤ 2 ^ q),
    mul_le_mul_of_nonneg_right ho (by positivity : (0:ℝ) ≤ 2 ^ q),hq]

variable [DecidableEq ι]

theorem advance_bound (S : State ι) (d : ι → ℚ) {q : ℕ} (h : bounded S (2 ^ q)) :
    bounded (Central.advance S d) ((4 * Fintype.card ι + 1 : ℝ) * 2 ^ q) := by
  let u := d ᵥ* S.1
  constructor
  · intro i j
    simp only [Central.advance,prod]
    have ht := sum_small (realMat S.1 i) (fun t => realMat (update u) t j)
      (h.1 i) (fun t => cut_small u t j)
    exact ht.trans (by linarith [show (0:ℝ) < 2 ^ q by positivity])
  · intro i
    change |col (move S.1 S.2 u) i| ≤ _
    rw [center_all,Pi.sub_apply,Pi.smul_apply,smul_eq_mul]
    apply (abs_sub _ _).trans
    rw [abs_mul]
    have ht := sum_small (realMat S.1 i) (unit u) (h.1 i) (unit_small u)
    apply (add_le_add (h.2 i) ((mul_le_of_le_one_left (abs_nonneg _) (offset_small u)).trans ht)).trans
    nlinarith [show (0:ℝ) ≤ Fintype.card ι * 2 ^ q by positivity]

theorem step_bound (b : ℕ) (S : State ι) (d : ι → ℚ) {q : ℕ} (h : bounded S (2 ^ q)) :
    bounded (step b S d) (2 ^ (q + (Fintype.card ι + 4))) := by
  let k := Fintype.card ι
  have ha := advance_bound S d h
  have hg : grid (places k b) ≤ 1 := inv_le_one_of_one_le₀ (one_le_pow₀ (by norm_num))
  have aux (x : ℚ) (hx : |(x : ℝ)| ≤ (4 * k + 1 : ℝ) * 2 ^ q) :
      |(down (places k b) x : ℝ)| ≤ 2 ^ (q + (k + 4)) := by
    have he := (err (places k b) x).trans hg
    apply le_trans _ (rescale k q)
    linarith [abs_sub_abs_le_abs_sub (down (places k b) x : ℝ) (x : ℝ)]
  exact ⟨fun i j => aux _ (ha.1 i j),fun i => aux _ (ha.2 i)⟩

end FlatnessBits.Rounded
