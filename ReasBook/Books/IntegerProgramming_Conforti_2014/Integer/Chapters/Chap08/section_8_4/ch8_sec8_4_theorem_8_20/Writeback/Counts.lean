/-
Authors: Ziyu Wang, Zaiwen Wen
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: TropicalFatFish/ReasBook-integer-programming@d380aaa277a7a97379616d8bd2809e751c1052f4:ReasBook/Books/IntegerProgramming_Conforti_2014/README.md (Confirmed formalization attribution).
Attribution scope: project formalization contributors, confirmed by the submitter on 2026-11-04.
-/

import IntegerProgramming_Conforti_2014.Integer.Chapters.Chap08.section_8_4.ch8_sec8_4_theorem_8_20.Charges
import IntegerProgramming_Conforti_2014.Integer.Chapters.Chap08.section_8_4.ch8_sec8_4_theorem_8_20.Target

namespace CuttingStockProblem.Cells820.Writeback
variable {m : ℕ} (p : CuttingStockProblem m)

lemma supply (s : p.Roll) (k : ℕ) (z : cutting_stock_usage p.width p.stockWidth) :
    cutting_stock_usage.Feasible p.demand (Finsupp.single s k + z) ↔
      ∀ i, p.demand i ≤ s.val i * k + z.sum (fun r b => r.val i * b) := by
  rw [cutting_stock_usage.feasible_iff]
  apply forall_congr'
  intro i
  rw [← supportWeightedSum_eq_patternsWeightedSum]
  change (p.demand i ≤ (Finsupp.single s k + z).sum (fun r b => r.val i * b)) ↔ _
  rw [Finsupp.sum_add_index' (by simp) (by intros; simp [Nat.mul_add]),
    Finsupp.sum_single_index (by simp)]

lemma cost_single (s : p.Roll) (k : ℕ) (z : cutting_stock_usage p.width p.stockWidth) :
    cutting_stock_usage.objective (Finsupp.single s k + z) = k + z.objective := by
  rw [objective_eq_supportSum,objective_eq_supportSum,Finsupp.sum_add_index' (by simp)
    (by simp),Finsupp.sum_single_index (by simp)]

/-- Removing one copy from a positive multiplicity must leave some
coordinate short. This argument allows excess production. -/
theorem essential {x : cutting_stock_usage p.width p.stockWidth}
    (ho : x.IsOptimal p.demand) (s : p.Roll) (h : 0 < x s) :
    ∃ i, 0 < s.val i ∧ x s ≤ p.demand i := by
  let z := x.erase s
  have hx : Finsupp.single s (x s) + z = x := Finsupp.single_add_erase s x
  have hf := (supply p s (x s) z).mp (hx.symm ▸ ho.1)
  by_contra! bad
  have fy : cutting_stock_usage.Feasible p.demand (Finsupp.single s (x s - 1) + z) := by
    rw [supply]
    intro i
    by_cases e : s.val i = 0
    · simpa only [e,zero_mul] using hf i
    have pos := Nat.pos_of_ne_zero e
    exact (Nat.le_pred_of_lt (bad i pos)).trans
      ((Nat.le_mul_of_pos_left _ pos).trans (Nat.le_add_right _ _))
  have lb := ho.2 _ fy
  have eq := cost_single p s (x s) z
  rw [hx] at eq
  rw [eq,cost_single] at lb
  omega

theorem zero_pattern {x : cutting_stock_usage p.width p.stockWidth}
    (ho : x.IsOptimal p.demand) (s : p.Roll) (hz : ∀ i, s.val i = 0) : x s = 0 := by
  by_contra e
  obtain ⟨i,hi,_⟩ := essential p ho s (Nat.pos_of_ne_zero e)
  exact hi.ne' (hz i)

theorem usage_bound {x : cutting_stock_usage p.width p.stockWidth}
    (ho : x.IsOptimal p.demand) (s : p.Roll) : x s ≤ p.largestEntry := by
  by_cases e : x s = 0
  · simp [e]
  obtain ⟨i,_,hi⟩ := essential p ho s (Nat.pos_of_ne_zero e)
  exact hi.trans (p.demand_le i)

/-- The usage vector adds all rows with the same pattern. -/
theorem entry_le {t : p.Table} {e : p.Roll × ℕ} (he : e ∈ t) :
    e.2 ≤ p.tableUsage t e.1 := by
  induction t with
  | nil => simp at he
  | cons a t ih =>
    have eq : p.tableUsage (a :: t) = Finsupp.single a.1 a.2 + p.tableUsage t :=
      by simp [tableUsage]
    rw [eq,Finsupp.add_apply]
    rcases List.mem_cons.mp he with rfl|h
    · simp
    exact (ih h).trans (Nat.le_add_left _ _)

theorem counts {t : p.Table} (ho : (p.tableUsage t).IsOptimal p.demand) :
    ∀ e ∈ t, e.2 ≤ p.largestEntry :=
  fun e he => (entry_le p he).trans (usage_bound p ho e.1)

theorem empty_dimension (p : CuttingStockProblem 0) {t : p.Table}
    (ho : (p.tableUsage t).IsOptimal p.demand) :
    ∀ e ∈ t, e.2 = 0 := fun e h => Nat.eq_zero_of_le_zero
      ((entry_le p h).trans (zero_pattern p ho e.1 (fun i => Fin.elim0 i)).le)

end CuttingStockProblem.Cells820.Writeback
