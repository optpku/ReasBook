/-
Authors: Ziyu Wang, Zaiwen Wen
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: TropicalFatFish/ReasBook-integer-programming@d380aaa277a7a97379616d8bd2809e751c1052f4:ReasBook/Books/IntegerProgramming_Conforti_2014/README.md (Confirmed formalization attribution).
Attribution scope: project formalization contributors, confirmed by the submitter on 2026-11-04.
-/

/- Released under Apache 2.0 license as described in the file LICENSE. -/
import IntegerProgramming_Conforti_2014.Integer.Chapters.Chap09.section_9_1.ch9_sec9_1_2_LayerImages

/-! A decreasing natural measure for the list of pending systems in
Exercise 9.10. It bounds the number of expansions for fixed dimension. -/
namespace FlatnessBits.FrontierWeight
open LiftPath

noncomputable def weight : ℕ → ℕ
  | 0 => 1
  | n + 1 => (ProjectedLayers.cap n + 1) * weight n

noncomputable def total {k : ℕ} (rs : List (Residual k)) :=
  (rs.map (fun r ↦ weight r.s.n)).sum

theorem positive (n : ℕ) : 0 < weight n := by
  induction n with
  | zero => exact Nat.zero_lt_one
  | succ n ih => rw [weight]; exact Nat.mul_pos (Nat.succ_pos _) ih

theorem mono : Monotone weight := by
  apply monotone_nat_of_le_succ
  intro i
  rw [weight.eq_2 i, Nat.succ_mul]
  exact Nat.le_add_left _ _

theorem bound {k n : ℕ} (ts : List (Residual k)) (h : ∀ v ∈ ts, v.s.n ≤ n) :
    total ts ≤ ts.length * weight n := by
  induction ts with
  | nil => simp [total]
  | cons v vs ih =>
    rw [List.length_cons, Nat.succ_mul, Nat.add_comm]
    change weight v.s.n + total vs ≤ _
    exact Nat.add_le_add (mono (h v List.mem_cons_self))
      (ih fun w hw ↦ h w (List.mem_cons_of_mem v hw))

theorem drop {k : ℕ} (r : Residual k) (rs ts : List (Residual k))
    (hn : 0 < r.s.n) (h : ∀ v ∈ ts, v.s.n < r.s.n)
    (hc : ts.length ≤ ProjectedLayers.cap (r.s.n - 1)) :
    total (ts ++ rs) < total (r :: rs) := by
  rw [total, List.map_append, List.sum_append]
  change total ts + total rs < weight r.s.n + total rs
  apply Nat.add_lt_add_right
  have hb := bound (n := r.s.n - 1) ts (fun v hv ↦ by have := h v hv; omega)
  refine lt_of_le_of_lt (hb.trans (Nat.mul_le_mul_right _ hc)) ?_
  have he : weight r.s.n = (ProjectedLayers.cap (r.s.n - 1) + 1) * weight (r.s.n - 1) := by
    exact (congrArg weight (Nat.sub_add_cancel hn).symm).trans (weight.eq_2 _)
  rw [he, Nat.succ_mul]
  exact Nat.lt_add_of_pos_right (positive _)

theorem initial {k : ℕ} (r : Residual k) : total [r] ≤ weight k := by
  simpa [total] using mono r.path.dimension

end FlatnessBits.FrontierWeight
