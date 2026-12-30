/-
Authors: Ziyu Wang, Zaiwen Wen
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: TropicalFatFish/ReasBook-integer-programming@d380aaa277a7a97379616d8bd2809e751c1052f4:ReasBook/Books/IntegerProgramming_Conforti_2014/README.md (Confirmed formalization attribution).
Attribution scope: project formalization contributors, confirmed by the submitter on 2026-11-04.
-/

import IntegerProgramming_Conforti_2014.Integer.Chapters.Chap03.section_3_5_2.ch3_sec3_5_2_theorem_3_13
import IntegerProgramming_Conforti_2014.Integer.Chapters.Chap03.section_3_8.ch3_sec3_8_definition_3_8_extra_1
import IntegerProgramming_Conforti_2014.Integer.Chapters.Chap03.section_3_8.ch3_sec3_8_definition_3_8_extra_2

/- Fourier–Motzkin elimination for the nonnegative feasibility LP in Proposition 7.21.
Keep the coefficient data and back substitution rational, and prove correctness
against the real feasible set. -/
namespace LocalLP721

structure Row (n : ℕ) where
  a : Fin n → ℚ
  b : ℚ

variable {n : ℕ}

def Row.eval (r : Row n) (x : Fin n → ℚ) : ℚ := r.b - ∑ j, r.a j * x j
noncomputable def Row.slack (r : Row n) (x : Fin n → ℝ) : ℝ :=
  r.b - ∑ j, (r.a j : ℝ) * x j

def cast (x : Fin n → ℚ) : Fin n → ℝ := fun j => x j

theorem cast_eval (r : Row n) (x : Fin n → ℚ) :
    (r.eval x : ℝ) = r.slack (cast x) := by simp [Row.eval,Row.slack,cast]

def Row.tail (r : Row (n+1)) : Row n := ⟨fun j => r.a j.succ,r.b⟩

def Row.pair (l u : Row (n+1)) : Row n :=
  ⟨fun j => u.a j.succ / u.a 0 - l.a j.succ / l.a 0, u.b / u.a 0 - l.b / l.a 0⟩

theorem pair_slack (l u : Row (n+1)) (x : Fin n → ℝ) :
    (l.pair u).slack x = u.tail.slack x / (u.a 0 : ℝ) - l.tail.slack x / (l.a 0 : ℝ) := by
  simp only [Row.pair,Row.tail,Row.slack,Rat.cast_sub,Rat.cast_div,sub_mul,
    Finset.sum_sub_distrib,sub_div,Finset.sum_div,div_mul_eq_mul_div]
  ring

def lowers (rs : List (Row (n+1))) := rs.filter fun r => decide (r.a 0 < 0)
def uppers (rs : List (Row (n+1))) := rs.filter fun r => decide (0 < r.a 0)

def project (rs : List (Row (n+1))) : List (Row n) :=
  ((rs.filter fun r => decide (0 ≤ r.a 0)).map Row.tail) ++
    (lowers rs).flatMap fun l => (uppers rs).map l.pair

def feasible (rs : List (Row n)) (x : Fin n → ℝ) :=
  (∀ j, 0 ≤ x j) ∧ ∀ r ∈ rs, 0 ≤ r.slack x

theorem bound (r : Row (n+1)) (x : Fin (n+1) → ℝ) :
    0 ≤ r.slack x ↔ (r.a 0 : ℝ) * x 0 ≤ r.tail.slack (fun j => x j.succ) := by
  simp only [Row.slack,Row.tail,Fin.sum_univ_succ]
  constructor <;> intro <;> linarith

theorem forward (rs : List (Row (n+1))) (x : Fin (n+1) → ℝ) (h : feasible rs x) :
    feasible (project rs) (fun j => x j.succ) := by
  refine ⟨fun j => h.1 _,?_⟩
  intro r hr
  rcases List.mem_append.mp hr with ha|ha
  · obtain ⟨u,hu,rfl⟩ := List.mem_map.mp ha
    simp only [List.mem_filter,decide_eq_true_eq] at hu
    exact (mul_nonneg (Rat.cast_nonneg.mpr hu.2) (h.1 0)).trans ((bound u x).mp (h.2 _ hu.1))
  · obtain ⟨l,hl,hm⟩ := List.mem_flatMap.mp ha
    obtain ⟨u,hu,rfl⟩ := List.mem_map.mp hm
    simp only [lowers,uppers,List.mem_filter,decide_eq_true_eq] at hl hu
    rw [pair_slack,sub_nonneg]
    apply le_trans (b := x 0)
    · rw [div_le_iff_of_neg (Rat.cast_lt_zero.mpr hl.2),mul_comm]
      exact (bound l x).mp (h.2 _ hl.1)
    · rw [le_div_iff₀ (Rat.cast_pos.mpr hu.2),mul_comm]
      exact (bound u x).mp (h.2 _ hu.1)

def peak : List ℚ → ℚ
  | [] => 0
  | q::qs => max q (peak qs)

theorem peak_le (qs : List ℚ) (z : ℝ) :
    (peak qs : ℝ) ≤ z ↔ 0 ≤ z ∧ ∀ q ∈ qs, (q : ℝ) ≤ z := by
  induction qs with
  | nil => simp [peak]
  | cons q qs ih =>
    simp only [peak,Rat.cast_max,max_le_iff,ih,List.forall_mem_cons]
    tauto

def back (rs : List (Row (n+1))) (y : Fin n → ℚ) : ℚ :=
  peak ((lowers rs).map fun l => l.tail.eval y / l.a 0)

theorem reverse (rs : List (Row (n+1))) (y : Fin n → ℚ) (h : feasible (project rs) (cast y)) :
    feasible rs (cast (Fin.cons (back rs y) y)) := by
  have hp := (peak_le _ (back rs y)).mp (show (back rs y : ℝ) ≤ _ from le_rfl)
  have hc : cast (Fin.cons (back rs y) y) = (Fin.cons (back rs y : ℝ) (cast y) : Fin (n+1) → ℝ) := by
    ext i
    refine Fin.cases ?_ (fun j => ?_) i <;> simp [cast]
  rw [hc]
  refine ⟨fun i => Fin.cases (by simpa using hp.1) (fun j => by simpa using h.1 j) i,?_⟩
  intro u hu
  rw [bound]
  simp only [Fin.cons_zero,Fin.cons_succ]
  by_cases hneg : u.a 0 < 0
  · rw [mul_comm,← div_le_iff_of_neg (Rat.cast_lt_zero.mpr hneg)]
    have hu' : u ∈ lowers rs := by simp [lowers,hu,hneg]
    simpa only [Rat.cast_div,cast_eval] using
      hp.2 _ (List.mem_map.mpr ⟨u,hu',rfl⟩)
  have hz : 0 ≤ u.tail.slack (cast y) := h.2 _ (List.mem_append_left _
    (List.mem_map.mpr ⟨u,by simp [hu,le_of_not_gt hneg],rfl⟩))
  rcases (le_of_not_gt hneg).eq_or_lt with he|he
  · simpa [← he] using hz
  rw [mul_comm,← le_div_iff₀ (Rat.cast_pos.mpr he),back,peak_le]
  refine ⟨div_nonneg hz (Rat.cast_pos.mpr he).le,?_⟩
  intro q hq
  obtain ⟨l,hl,rfl⟩ := List.mem_map.mp hq
  have hu' : u ∈ uppers rs := by simp [uppers,hu,he]
  have H : 0 ≤ (l.pair u).slack (cast y) := h.2 _ (List.mem_append_right _
    (List.mem_flatMap.mpr ⟨l,hl,List.mem_map.mpr ⟨u,hu',rfl⟩⟩))
  rw [pair_slack,sub_nonneg] at H
  simpa only [Rat.cast_div,cast_eval] using H

def solve : (n : ℕ) → List (Row n) → Fin n → ℚ
  | 0, _ => Fin.elim0
  | n+1, rs =>
    let y := solve n (project rs)
    Fin.cons (back rs y) y

theorem correct (rs : List (Row n)) (h : ∃ x, feasible rs x) :
    feasible rs (cast (solve n rs)) := by
  induction n with
  | zero =>
    obtain ⟨x,hx⟩ := h
    rw [Subsingleton.elim (cast _) x]
    exact hx
  | succ n ih =>
    obtain ⟨x,hx⟩ := h
    exact reverse rs _ (ih _ ⟨_,forward rs x hx⟩)

end LocalLP721
