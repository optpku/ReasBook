/-
Authors: Ziyu Wang, Zaiwen Wen
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: TropicalFatFish/ReasBook-integer-programming@d380aaa277a7a97379616d8bd2809e751c1052f4:ReasBook/Books/IntegerProgramming_Conforti_2014/README.md (Confirmed formalization attribution).
Attribution scope: project formalization contributors, confirmed by the submitter on 2026-11-04.
-/

import IntegerProgramming_Conforti_2014.Integer.Chapters.Chap08.section_8_4.ch8_sec8_4_theorem_8_20.Review.JobsBound

/-! Calls of the existing Cells820 solver, including its early return.
In particular, a lower bound on the number of generated jobs alone
would not justify the instruction lower bound below. -/
namespace CuttingStockProblem.Cells820.Review

variable {m : ℕ} (p : CuttingStockProblem m) (bank : Bank m)

open FlatnessBits Dense in
private theorem reject (ok : Certified bank) (B : ℕ) (q : Job p) (hq : q ∈ jobs p)
    (hn : ¬ ∃ b z, Rows p q B b z) :
    ∃ k, call p q B (selectKernel p bank q) = some (none,k) := by
  obtain ⟨s,hc,he,hf⟩ := for_job p bank ok hq
  rcases hc (mat (number p q) (systemRows p q B)) (rhs (dim p q) (systemRows p q B)) with
    ⟨z,_⟩|⟨_,fail⟩
  · exact (hn ⟨_,_,read_solution p q B z.val z.property⟩).elim
  obtain ⟨k,hk,_⟩ := Solver.measured fail
  exact ⟨k,by simp [call,payload,he,hf,hk,parse]⟩

/-- The early return is unreachable at an infeasible budget. -/
theorem all_calls (ok : Certified bank) (B : ℕ) (hn : ¬ Possible p B) :
    ∃ s, tryJobs p bank B (jobs p) = some (none,s) ∧ s.calls = (jobs p).length := by
  have aux (l : List (Job p)) (hl : l ⊆ jobs p) :
      ∃ s, tryJobs p bank B l = some (none,s) ∧ s.calls = l.length := by
    induction l with
    | nil => exact ⟨⟨0,0⟩,rfl,rfl⟩
    | cons q qs ih =>
      have hq := hl (List.mem_cons_self (a:=q) (l:=qs))
      obtain ⟨k,hk⟩ := reject p bank ok B q hq fun hr => hn
        ((budget_iff p B).mpr ⟨q,hq,hr⟩)
      obtain ⟨s,hs,eq⟩ := ih (fun _ h => hl (List.mem_cons_of_mem _ h))
      exact ⟨Stats.plus ⟨1,k⟩ s,by simp [tryJobs,hk,hs],by simp [Stats.plus,eq,Nat.add_comm]⟩
  exact aux _ (by simp)

/-- One positive demand rules out the zero budget even for jobs containing
arbitrarily many zero patterns. -/
theorem no_zero (i : Fin m) (pos : 0 < p.demand i) : ¬ Possible p 0 := by
  intro h
  obtain ⟨⟨a,k⟩,_,b,z,_,supply,cost⟩ := (budget_iff p 0).mp h
  change (∑ j, b j) + k ≤ 0 at cost
  have hk : k = 0 := by omega
  subst k
  have hb : ∀ j, b j = 0 := by
    intro j
    have := Finset.single_le_sum (f:=b) (fun t _ => Nat.zero_le _) (Finset.mem_univ j)
    omega
  have eq := supply i
  simp [hb] at eq
  omega

private theorem at_one (n : ℕ) (e : Bank 1) (ok : Certified e) :
    ∃ t s, tryJobs (wide n) e 1 (jobs (wide n)) = some (some t,s) ∧ s.calls = 2 := by
  have front : ∃ l, jobs (wide n) = ([],0) :: ([],1) :: l := by
    unfold jobs
    rw [show (1+2)*2^1 = 5+1 by decide,plans,List.flatMap_cons]
    exact ⟨_,rfl⟩
  obtain ⟨l,eq⟩ := front
  have h0 : ([],0) ∈ jobs (wide n) := by rw [eq]; simp
  have h1 : ([],1) ∈ jobs (wide n) := by rw [eq]; simp
  obtain ⟨k,hk⟩ := reject (wide n) e ok 1 _ h0 (by simp [Rows,wide])
  obtain ⟨a,r,hr,_,_,ans⟩ := call_spec (wide n) ([],1) 1 _ (for_job (wide n) e ok h1)
  cases a with
  | none =>
    apply False.elim
    apply ans
    apply (system_iff _ _ _).mpr
    refine ⟨fun _ => 0,fun _ _ => 1,?_⟩
    have : 1 ≤ 3 * 2^n := Nat.succ_le_of_lt (by positivity)
    simp [Rows,wide,this]
  | some t =>
    refine ⟨t,Stats.plus ⟨1,k⟩ ⟨1,r⟩,?_,rfl⟩
    rw [eq]
    simp [tryJobs,hk,hr]

/-- With unit demand, the actual two probes are 0 and 1. The first
exhausts all jobs. The second rejects the empty plan and accepts one roll. -/
theorem exact_run (n : ℕ) (e : Bank 1) (ok : Certified e) :
    ∃ t s, solve (wide n) e = some (t,s) ∧
      s.calls = (jobs (wide n)).length + 2 ∧ s.calls ≤ s.instructions ∧
      ((wide n).tableUsage t).IsOptimal (wide n).demand := by
  obtain ⟨s,hs,ns⟩ := all_calls (wide n) e ok 0 (no_zero _ 0 Nat.one_pos)
  obtain ⟨u,r,hr,nr⟩ := at_one n e ok
  have run : solve (wide n) e = some (u,s.plus r) := by
    change bisect (wide n) e 1 0 1 = _
    simp only [bisect,show (0+1)/2 = 0 by decide,hs,hr]
    rfl
  obtain ⟨t,v,hv,w,_,opt⟩ := solve_spec (wide n) e ok
  rw [run] at hv
  obtain ⟨rfl,rfl⟩ := Prod.mk.inj (Option.some.inj hv)
  exact ⟨_,_,run,by simp [Stats.plus,ns,nr],w.2.1,opt⟩

/-- Even the instructions inside the ILP kernels exceed the product deadline.
The same width works for every certified bank, regardless of its programs. -/
theorem exceeds (C c n : ℕ) (hn : C * 2^c ≤ n) (e : Bank 1) (ok : Certified e) :
    ∃ t s, solve (wide n) e = some (t,s) ∧
      Fast820.limit (wide n) C c < s.calls ∧ s.calls ≤ s.instructions ∧
      ((wide n).tableUsage t).IsOptimal (wide n).demand := by
  obtain ⟨t,s,h,eq,le,ho⟩ := exact_run n e ok
  exact ⟨t,s,h,(beyond C c n hn).trans_le (by rw [eq]; omega),le,ho⟩

/-- This is strictly about the implementation in Optimum.lean. The restriction
to dimension one suffices even if bank selection depends on the instance. -/
theorem instructions_not_product :
    ¬ ∃ C c : ℕ, ∀ q : CuttingStockProblem 1, ∃ e : Bank 1, ∃ t s,
      Certified e ∧ solve q e = some (t,s) ∧ s.instructions ≤ Fast820.limit q C c := by
  rintro ⟨C,c,h⟩
  obtain ⟨e,t,s,ok,hs,bound⟩ := h (wide (C * 2^c))
  obtain ⟨u,v,hv,lt,le,_⟩ := exceeds C c _ le_rfl e ok
  rw [hs] at hv
  obtain ⟨rfl,rfl⟩ := Prod.mk.inj (Option.some.inj hv)
  exact lt.not_ge (le.trans bound)

end CuttingStockProblem.Cells820.Review
