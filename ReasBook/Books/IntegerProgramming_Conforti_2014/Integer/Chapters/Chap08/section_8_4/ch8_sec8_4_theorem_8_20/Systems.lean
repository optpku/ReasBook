/-
Authors: Ziyu Wang, Zaiwen Wen
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: TropicalFatFish/ReasBook-integer-programming@d380aaa277a7a97379616d8bd2809e751c1052f4:ReasBook/Books/IntegerProgramming_Conforti_2014/README.md (Confirmed formalization attribution).
Attribution scope: project formalization contributors, confirmed by the submitter on 2026-11-04.
-/

import IntegerProgramming_Conforti_2014.Integer.Chapters.Chap08.section_8_4.ch8_sec8_4_theorem_8_20.Dense

namespace CuttingStockProblem.Cells820
open Dense
variable {m : ℕ} (p : CuttingStockProblem m) (q : Job p)

abbrev Col := Fin q.1.length ⊕ (Fin q.2 × Fin m)
abbrev dim := q.1.length + q.2*m
def number : Col p q ≃ Fin (dim p q) :=
  (Equiv.sumCongr (Equiv.refl _) finProdFinEquiv).trans finSumFinEquiv

def widthRow (j : Fin q.2) : Col p q → ℤ
  | .inl _ => 0
  | .inr (r,i) => if r = j then p.width i else 0

def production (i : Fin m) : Col p q → ℤ
  | .inl j => (q.1.get j).val i
  | .inr (_,k) => if k = i then 1 else 0

def cost : Col p q → ℤ
  | .inl _ => 1
  | .inr _ => 0

def systemRows (B : ℕ) : List (Row (Col p q)) :=
  (List.finRange q.2).flatMap (fun j => [(widthRow p q j, (p.stockWidth : ℤ))]) ++
  (List.finRange m).flatMap (fun i => both (production p q i) (p.demand i)) ++
  [(cost p q, (B : ℤ) - q.2)]

theorem system_length (B : ℕ) :
    (systemRows p q B).length = q.2+2*m+1 := by
  simp [systemRows,both,List.length_flatMap,List.map_const',List.sum_replicate,Nat.mul_comm,Nat.add_assoc]

def left (x : Col p q → ℕ) : Counts p q := fun j => x (.inl j)
def right (x : Col p q → ℕ) : Extras p q := fun j i => x (.inr (j,i))

theorem width_total (x : Col p q → ℕ) (j : Fin q.2) :
    total (widthRow p q j) x = ((∑ i, p.width i * right p q x j i : ℕ) : ℤ) := by
  simp [total,Fintype.sum_sum_type,Fintype.sum_prod_type,widthRow,ite_mul,right]

theorem supply_total (x : Col p q → ℕ) (i : Fin m) :
    total (production p q i) x =
      (((∑ j, (q.1.get j).val i * left p q x j) +
        ∑ j, right p q x j i : ℕ) : ℤ) := by
  simp [total,Fintype.sum_sum_type,Fintype.sum_prod_type,production,ite_mul,left,right]

theorem cost_total (x : Col p q → ℕ) :
    total (cost p q) x = ((∑ j, left p q x j : ℕ) : ℤ) := by
  simp [total,Fintype.sum_sum_type,cost,left]

theorem system_spec (B : ℕ) (x : Col p q → ℕ) :
    holds (systemRows p q B) x ↔ Rows p q B (left p q x) (right p q x) := by
  have single (r : Row (Col p q)) : holds [r] x ↔ total r.1 x ≤ r.2 := by simp [holds]
  simp only [systemRows,holds_append,holds_many,holds_both,single,width_total,
    supply_total,cost_total,Int.ofNat_le, Int.ofNat_inj,Rows,and_assoc]
  have hc : ((∑ j, left p q x j : ℕ) : ℤ) ≤ (B : ℤ) - q.2 ↔
      (∑ j, left p q x j) + q.2 ≤ B := by omega
  rw [hc]

theorem system_iff (B : ℕ) :
    contains_integral_point (K (number p q) (systemRows p q B)) ↔
      ∃ b z, Rows p q B b z := by
  rw [feasible]
  constructor
  · rintro ⟨x,hx⟩
    exact ⟨_,_,(system_spec p q B x).mp hx⟩
  · rintro ⟨b,z,h⟩
    exact ⟨Sum.elim b (fun ji => z ji.1 ji.2), (system_spec p q B _).mpr h⟩

theorem reduction (B : ℕ) :
    (∃ y : cutting_stock_usage p.width p.stockWidth, y.Feasible p.demand ∧ y.objective ≤ B) ↔
      ∃ j ∈ jobs p, contains_integral_point (K (number p j) (systemRows p j B)) := by
  simp only [budget_iff,system_iff]

/-- An actual integer point gives the table even in a lower dimensional
system. No strict feasibility or nonempty demand assumption is used. -/
theorem read_solution (B : ℕ) (v : Fin (dim p q) → ℤ)
    (hv : Int.cast ∘ v ∈ K (number p q) (systemRows p q B)) :
    Rows p q B (left p q (fun i => (v (number p q i)).toNat))
      (right p q (fun i => (v (number p q i)).toNat)) := by
  obtain ⟨hn,hh⟩ := (member (number p q) _ v).mp hv
  apply (system_spec p q B _).mp
  intro r hr
  simpa only [total, Int.toNat_of_nonneg (hn _)] using hh r hr

end CuttingStockProblem.Cells820
