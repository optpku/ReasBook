/-
Authors: Ziyu Wang, Zaiwen Wen
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: TropicalFatFish/ReasBook-integer-programming@d380aaa277a7a97379616d8bd2809e751c1052f4:ReasBook/Books/IntegerProgramming_Conforti_2014/README.md (Confirmed formalization attribution).
Attribution scope: project formalization contributors, confirmed by the submitter on 2026-11-04.
-/

import IntegerProgramming_Conforti_2014.Integer.Chapters.Chap04.section_4_8_2.ch4_sec4_8_2_theorem_4_36.Short

/-! Bound the actual scans and rational operations also on rejected and
arbitrarily long candidates. No coefficient or dimension bound is an input. -/
namespace MILP436
open ChapterOneCheck EncodingSize Polynomial

lemma append_length {n p : ℕ} (u : Fin n → ℚ) (v : Fin p → ℚ) :
    rationalVector (Fin.append u v) = rationalVector u + rationalVector v := by
  simp [rationalVector,Fin.sum_univ_add]

lemma discrete_cost (q : ℚ) : (discrete q).2 = rational q + 2 := by
  simp only [discrete,sign,LP.IntegerSystem.whole,rational]
  omega

lemma sign_cost (q : ℚ) : (sign q).2 ≤ rational q := by
  simp only [sign,rational]; omega

lemma line_cost (s : Input) (w : Table s) (i : Fin s.m) {t : ℕ}
    (h : bits s + length w ≤ t) :
    (line s w i).2 ≤ 2*QueryBits.bound (5*t+3)+1 := by
  apply leRow_cost
  · rw [append_length]
    have ha := row s.A i
    have hg := row s.G i
    unfold bits at h; omega
  · rw [append_length]
    unfold length at h; omega
  · exact ((coeff s).2.2 i).trans (by omega)

def block (t : ℕ) := t*(t+2+t+2)+1
def rows (t : ℕ) := t*(2*QueryBits.bound (5*t+3)+1+t+2)+1
def work (t : ℕ) := block t + block t + rows t + (t+2)*transfer t + 2

lemma scan_cost {n t c : ℕ} (f : Fin n → Test) (hn : n ≤ t) (hf : ∀ i, (f i).2 ≤ c) :
    (every f).2 ≤ t*(c+t+2)+1 := by
  have := (ChapterOneCheck.size_le n).trans hn
  apply (every_cost hf).trans
  gcongr

theorem check_cost (s : Input) (w : Table s) {t : ℕ} (h : bits s + length w ≤ t) :
    (check s w).2 ≤ work t := by
  have hm : s.m ≤ t := (dimension s.b).trans (by unfold bits at h; omega)
  have hx : rationalVector w.x ≤ t := by unfold length at h; omega
  have hy : rationalVector w.y ≤ t := by unfold length at h; omega
  have a : (every fun j => discrete (w.x j)).2 ≤ block t := by
    apply scan_cost _ ((dimension _).trans hx)
    intro j; rw [discrete_cost]; exact Nat.add_le_add ((entry _ _).trans hx) le_rfl
  have b : (every fun j => sign (w.y j)).2 ≤ block t := by
    apply scan_cost _ ((dimension _).trans hy)
    intro j; exact (sign_cost _).trans (((entry _ _).trans hy).trans (Nat.le_add_right _ _))
  have c : (every (line s w)).2 ≤ rows t :=
    scan_cost _ hm (fun i => line_cost s w i h)
  have d : (s.m+2)*transfer (bits s + length w) ≤ (t+2)*transfer t := by
    unfold transfer; gcongr
  exact Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add a b) c) d) le_rfl

noncomputable def timePoly : Polynomial ℕ :=
  let a := X*(X+2+X+2)+1
  let c := X*(2*(100*(5*X+3+3)^4)+1+X+2)+1
  a + a + c + (X+2)*((X+1)*(4*X+6)) + 2 + X + 1

theorem verify_cost (s : Input) (w : Table (compact s)) :
    (verify s w).2 ≤ timePoly.eval (bits s + length w) := by
  have h := check_cost _ w (Nat.add_le_add (compact_bits s) (le_refl (length w)))
  have e := Nat.add_le_add (Nat.add_le_add h (Nat.le_add_right (bits s) (length w))) (le_refl 1)
  simpa only [verify,timePoly,eval_add,eval_mul,eval_pow,eval_X,eval_one,eval_ofNat,
    work,block,rows,transfer,QueryBits.bound] using e

end MILP436
