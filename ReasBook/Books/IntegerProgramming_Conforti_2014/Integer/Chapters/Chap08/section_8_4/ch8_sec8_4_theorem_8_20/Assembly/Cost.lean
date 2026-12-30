/-
Authors: Ziyu Wang, Zaiwen Wen
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: TropicalFatFish/ReasBook-integer-programming@d380aaa277a7a97379616d8bd2809e751c1052f4:ReasBook/Books/IntegerProgramming_Conforti_2014/README.md (Confirmed formalization attribution).
Attribution scope: project formalization contributors, confirmed by the submitter on 2026-11-04.
-/

import IntegerProgramming_Conforti_2014.Integer.Chapters.Chap08.section_8_4.ch8_sec8_4_theorem_8_20.Assembly.Power

namespace CuttingStockProblem.Cells820.Assembly
variable {m : ℕ} (p : CuttingStockProblem m)

lemma basic_count (m L : ℕ) :
    (Windows.limit m L+1)^((m+2)*2^m) ≤ countBound m L := by
  refine le_trans (Nat.le_mul_of_pos_right _ (Nat.succ_pos (2^m))) ?_
  exact Nat.le_mul_of_pos_left _ (Nat.succ_pos (m+L+2))

lemma label_count (m L : ℕ) : Windows.limit m L + 1 ≤ countBound m L :=
  (Nat.le_self_pow (by positivity) _).trans (basic_count m L)

theorem build_bound (r : p.Plan) (hr : r.length ≤ Windows.limit m p.fieldBits) :
    (build (List.ofFn p.demand) r).steps ≤ 64*((m+2)*2^m) * countBound m p.fieldBits := by
  have h := build_steps (List.ofFn p.demand) r
  rw [List.length_ofFn] at h
  exact h.trans (Nat.mul_le_mul_left _ ((Nat.pow_le_pow_left (Nat.succ_le_succ hr) _).trans
    (basic_count m p.fieldBits)))

def factor (m L : ℕ) := (L+1)^(22+7*m)

lemma overhead_factor (m L : ℕ) (hl : 1 ≤ L) :
    64*((m+2)*2^m) ≤ factor m L := by
  have h : m+2 ≤ 2^(m+1) := Nat.lt_two_pow_self
  calc
    _ ≤ 2^6 * (2^(m+1)*2^m) := Nat.mul_le_mul_left 64 (Nat.mul_le_mul_right _ h)
    _ = 2^(6+(m+1+m)) := by rw [pow_add _ 6,pow_add _ (m+1)]
    _ ≤ 2^(22+7*m) := Nat.pow_le_pow_right (by decide) (by omega)
    _ ≤ _ := Nat.pow_le_pow_left (Nat.succ_le_succ hl) _

lemma limit_factor {a c : ℕ} (ha : a ≤ 2^21) (hc : c ≤ 7) :
    Fast820.limit p a c ≤ factor m p.fieldBits := by
  have hb : 2 ≤ p.fieldBits+1 := Nat.succ_le_succ (Nat.succ_pos _)
  have hu : cutting_stock_log_factor p.largestEntry ≤ p.fieldBits+1 :=
    Nat.succ_le_succ (log_le p.field_fits)
  have hv : c*m ≤ 7*m := Nat.mul_le_mul_right _ hc
  calc
    _ ≤ (p.fieldBits+1) * (2^21 * 2^(7*m)) :=
      Nat.mul_le_mul hu (Nat.mul_le_mul ha (Nat.pow_le_pow_right (by decide) hv))
    _ ≤ (p.fieldBits+1) * ((p.fieldBits+1)^21 * (p.fieldBits+1)^(7*m)) :=
      Nat.mul_le_mul_left _ (Nat.mul_le_mul (Nat.pow_le_pow_left hb _) (Nat.pow_le_pow_left hb _))
    _ = _ := by rw [factor,← pow_add,← pow_succ',show 21+7*m+1 = 22+7*m by omega]

/-- This accounts for construction of all ordered jobs, actual search
packets, final output and the number of ILP calls. An instruction count
inside the solvers is not included in this uniform bound. -/
def volume (g k w i j : ℕ) := g+k+w+i+j

theorem volume_bound {g k w i j : ℕ}
    (hg : g ≤ 64*((m+2)*2^m)*countBound m p.fieldBits)
    (hk : k ≤ j * Fast820.limit p 2048000 7)
    (hw : w ≤ Fast820.limit p 19 3)
    (hi : i ≤ Windows.limit m p.fieldBits) (hj : j ≤ countBound m p.fieldBits) :
    volume g k w i j ≤ (p.fieldBits+1)^(2^(4*m+6)) := by
  let N := countBound m p.fieldBits
  let A := factor m p.fieldBits
  have hl : 1 ≤ p.fieldBits := Nat.succ_pos _
  have hb := Nat.succ_le_succ hl
  have hn : 1 ≤ N := Nat.le_trans (Nat.succ_pos _) (label_count m p.fieldBits)
  have ha : 1 ≤ A := Nat.one_le_pow _ _ (by omega)
  have h₁ : g ≤ N*A := hg.trans ((Nat.mul_le_mul_right N (overhead_factor m _ hl)).trans_eq
    (Nat.mul_comm A N))
  have h₂ : k ≤ N*A := hk.trans (Nat.mul_le_mul hj (limit_factor p (by decide) le_rfl))
  have h₃ : w ≤ N*A :=
    (hw.trans (limit_factor p (by decide) (by decide))).trans (Nat.le_mul_of_pos_left _ hn)
  have h₄ : i ≤ N*A :=
    (hi.trans ((Nat.le_succ _).trans (label_count m _))).trans (Nat.le_mul_of_pos_right _ ha)
  have h₅ : j ≤ N*A := hj.trans (Nat.le_mul_of_pos_right _ ha)
  have hh : 5 ≤ (p.fieldBits+1)^3 :=
    (show 5 ≤ 2^3 by decide).trans (Nat.pow_le_pow_left hb _)
  calc
    _ ≤ N*A*5 := by unfold volume; omega
    _ ≤ ((p.fieldBits+1)^degree m * A) * (p.fieldBits+1)^3 :=
      Nat.mul_le_mul (Nat.mul_le_mul_right _ (count_power m _ hl)) hh
    _ = (p.fieldBits+1)^(degree m+(22+7*m)+3) := by rw [pow_add _ (_+_) 3,pow_add _ (degree m)]; rfl
    _ ≤ _ := Nat.pow_le_pow_right (by omega) (degree_bound m)

end CuttingStockProblem.Cells820.Assembly
