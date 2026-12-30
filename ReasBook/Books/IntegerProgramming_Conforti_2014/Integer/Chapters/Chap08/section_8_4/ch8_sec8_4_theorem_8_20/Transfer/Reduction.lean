/-
Authors: Ziyu Wang, Zaiwen Wen
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: TropicalFatFish/ReasBook-integer-programming@d380aaa277a7a97379616d8bd2809e751c1052f4:ReasBook/Books/IntegerProgramming_Conforti_2014/README.md (Confirmed formalization attribution).
Attribution scope: project formalization contributors, confirmed by the submitter on 2026-11-04.
-/

import IntegerProgramming_Conforti_2014.Integer.Chapters.Chap08.section_8_4.ch8_sec8_4_theorem_8_20.Transfer.Form

namespace CuttingStockProblem.Cells820.Transfer
open Dense
variable {m : ℕ} (p : CuttingStockProblem m) (L : p.Plan)

/-- The supplied list is the only source of fixed columns. Repetitions
affect the number of jobs, but do not change feasibility. -/
def jobs : List (Job p) :=
  (plans L ((m+2)*2^m)).flatMap fun a =>
    (List.range (2^m+1)).map (fun h => (a,h))

lemma plans_iff {α : Type} (l t : List α) (k : ℕ) :
    t ∈ plans l k ↔ t.length ≤ k ∧ ∀ e ∈ t, e ∈ l := by
  induction k generalizing t with
  | zero => cases t <;> simp [plans]
  | succ k ih =>
    cases t with
    | nil => simp [plans]
    | cons x t => simp [plans,ih]; tauto

theorem mem_jobs (a : p.Plan) (h : ℕ) :
    (a,h) ∈ jobs p L ↔
      a.length ≤ (m+2)*2^m ∧ (∀ s ∈ a, s ∈ L) ∧ h ≤ 2^m := by
  simp [jobs,plans_iff,and_assoc]

theorem job_size (q : Job p) (hq : q ∈ jobs p L) :
    q.1.length + q.2*m ≤ (2*m+2)*2^m ∧ q.2+m+1 ≤ 2^m+m+1 := by
  obtain ⟨hl,_,hh⟩ := (mem_jobs p L _ _).mp hq
  refine ⟨(Nat.add_le_add hl (Nat.mul_le_mul_right _ hh)).trans_eq ?_,by omega⟩
  ring

theorem jobs_length :
    (jobs p L).length = testCount L.length ((m+2)*2^m) * (2^m+1) := by
  simp [jobs,List.length_flatMap,List.map_const',List.sum_replicate,plans_length]

theorem job_count :
    (jobs p L).length ≤ (L.length + 1)^((m+2)*2^m) * (2^m+1) := by
  have h (r k : ℕ) : testCount r k ≤ (r+1)^k := by
    induction k with
    | zero => simp [testCount]
    | succ k ih =>
      rw [testCount,pow_succ,Nat.mul_succ]
      exact Nat.add_le_add (Nat.mul_le_mul_right _ ih) (Nat.one_le_pow _ _ (by omega))
  rw [jobs_length]
  exact Nat.mul_le_mul_right _ (h _ _)

/-- Feasibility of the original rows always suffices, even without coverage. -/
theorem sound {B : ℕ} {q : Job p} (h : ∃ b z, Rows p q B b z) : Possible p B := by
  obtain ⟨b,z,hbz⟩ := h
  obtain ⟨he,hb⟩ := recover_spec p q B b z hbz
  exact ⟨_,he.feasible,hb⟩

theorem budget_iff (cover : Covers p L) (B : ℕ) :
    Possible p B ↔ ∃ q ∈ jobs p L, ∃ b z, Rows p q B b z := by
  constructor
  · rintro ⟨y,hy,hb⟩
    obtain ⟨t,u,ht,hu,ha,he,ho⟩ := optimal_form p L cover
    refine ⟨(t.map Prod.fst,u.length),(mem_jobs p L _ _).mpr
      ⟨by simpa using ht,?_,hu⟩,compile_table p t u B he ((ho.2 y hy).trans hb)⟩
    intro s hs
    obtain ⟨e,hem,rfl⟩ := List.mem_map.mp hs
    exact ha e hem
  · rintro ⟨q,_,h⟩
    exact sound p h

theorem reduction (cover : Covers p L) (B : ℕ) :
    Possible p B ↔ ∃ j ∈ jobs p L,
      contains_integral_point (K (number p j) (systemRows p j B)) := by
  simp only [budget_iff p L cover,system_iff]

/-- Changing the order, multiplicities, or non-singleton representatives
in a covering list cannot change the answer for any budget. -/
theorem invariant {M : p.Plan} (hl : Covers p L) (hm : Covers p M) (B : ℕ) :
    (∃ j ∈ jobs p L, contains_integral_point (K (number p j) (systemRows p j B))) ↔
    (∃ j ∈ jobs p M, contains_integral_point (K (number p j) (systemRows p j B))) :=
  (reduction p L hl B).symm.trans (reduction p M hm B)

end CuttingStockProblem.Cells820.Transfer
