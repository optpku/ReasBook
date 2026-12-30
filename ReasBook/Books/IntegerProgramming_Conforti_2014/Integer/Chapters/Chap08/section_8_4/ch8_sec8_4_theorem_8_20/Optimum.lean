/-
Authors: Ziyu Wang, Zaiwen Wen
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: TropicalFatFish/ReasBook-integer-programming@d380aaa277a7a97379616d8bd2809e751c1052f4:ReasBook/Books/IntegerProgramming_Conforti_2014/README.md (Confirmed formalization attribution).
Attribution scope: project formalization contributors, confirmed by the submitter on 2026-11-04.
-/

import IntegerProgramming_Conforti_2014.Integer.Chapters.Chap08.section_8_4.ch8_sec8_4_theorem_8_20.Search

namespace CuttingStockProblem.Cells820
variable {m : ℕ} (p : CuttingStockProblem m) (bank : Bank m)

def bisect : ℕ → ℕ → ℕ → Option (p.Table × Stats)
  | 0, _, hi => do
    let (some t,s) ← tryJobs p bank hi (jobs p) | none
    return (t,s)
  | n+1, lo, hi => do
    let mid := (lo+hi)/2
    let (a,s) ← tryJobs p bank mid (jobs p)
    let (u,r) ← match a with
      | some _ => bisect n lo mid
      | none => bisect n (mid+1) hi
    return (u,s.plus r)

def Lower (lo : ℕ) :=
  ∀ y : cutting_stock_usage p.width p.stockWidth, y.Feasible p.demand → lo ≤ y.objective

theorem bisect_spec (ok : Certified bank) (n lo hi : ℕ) (hl : Lower p lo)
    (hh : Possible p hi) (hu : hi ≤ goal p) (hd : hi < lo + 2^n) :
    ∃ t s, bisect p bank n lo hi = some (t,s) ∧
      Within p bank s ((n+1)*(jobs p).length) ∧
      ExactDemand p.demand (p.tableUsage t) ∧ (p.tableUsage t).IsOptimal p.demand := by
  have hle : lo ≤ hi := by
    obtain ⟨y,hy,hb⟩ := hh
    exact (hl y hy).trans hb
  induction n generalizing lo hi with
  | zero =>
    obtain ⟨a,s,hs,hw,he⟩ := decision p bank ok hu
    cases a with
    | none => exact (he hh).elim
    | some t =>
      change Good p hi t at he
      rw [pow_zero] at hd
      exact ⟨t,s,by simp [bisect,hs],by simpa using hw,he.1,he.1.feasible,
        fun y hy => he.2.trans ((show hi ≤ lo by omega).trans (hl y hy))⟩
  | succ n ih =>
    let mid := (lo+hi)/2
    have hm : lo ≤ mid ∧ mid ≤ hi := by unfold mid; omega
    rw [pow_succ] at hd
    obtain ⟨a,s,hs,hw,he⟩ := decision p bank ok (hm.2.trans hu)
    cases a with
    | none =>
      change ¬ Possible p mid at he
      have hlo : Lower p (mid+1) := by
        intro y hy
        exact Nat.lt_of_not_ge (fun h => he ⟨y,hy,h⟩)
      have hmid : mid + 1 ≤ hi := by
        obtain ⟨y,hy,hb⟩ := hh
        exact (hlo y hy).trans hb
      obtain ⟨t,r,hr,hc,ht⟩ := ih (mid+1) hi hlo hh hu (by unfold mid; omega) hmid
      refine ⟨t,s.plus r,?_,?_,ht⟩
      · unfold mid at hs hr
        simp [bisect,hs,hr]
      · rw [Nat.succ_mul, Nat.add_comm]
        exact within_add p bank hw hc
    | some a =>
      change Good p mid a at he
      have hmid : Possible p mid := ⟨_,he.1.feasible,he.2⟩
      obtain ⟨t,r,hr,hc,ht⟩ := ih lo mid hl hmid (hm.2.trans hu) (by unfold mid; omega) hm.1
      refine ⟨t,s.plus r,?_,?_,ht⟩
      · unfold mid at hs hr
        simp [bisect,hs,hr]
      · rw [Nat.succ_mul, Nat.add_comm]
        exact within_add p bank hw hc

def solve := bisect p bank ((goal p).log2+1) 0 (goal p)

theorem solve_spec (ok : Certified bank) :
    ∃ t s, solve p bank = some (t,s) ∧
      Within p bank s (((goal p).log2+2)*(jobs p).length) ∧
      ExactDemand p.demand (p.tableUsage t) ∧ (p.tableUsage t).IsOptimal p.demand :=
  bisect_spec p bank ok _ _ _ (fun _ _ => Nat.zero_le _) (possible_goal p) le_rfl
    (by rw [Nat.zero_add]; exact Nat.lt_log2_self)

/-- One finite collection of feasibility programs for each item dimension.
The counters account for those calls only, excluding preprocessing,
scheduling, parsing and output. -/
theorem fixed_family (m : ℕ) :
    ∃ engines : Bank m, Certified engines ∧ ∀ q : CuttingStockProblem m,
    ∃ t s, solve q engines = some (t,s) ∧
      Within q engines s (((goal q).log2+2)*(jobs q).length) ∧
      ExactDemand q.demand (q.tableUsage t) ∧ (q.tableUsage t).IsOptimal q.demand := by
  obtain ⟨e,he⟩ := bank_exists m
  exact ⟨e,he,fun q => solve_spec q e he⟩

end CuttingStockProblem.Cells820
