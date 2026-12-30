/-
Authors: Ziyu Wang, Zaiwen Wen
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: TropicalFatFish/ReasBook-integer-programming@d380aaa277a7a97379616d8bd2809e751c1052f4:ReasBook/Books/IntegerProgramming_Conforti_2014/README.md (Confirmed formalization attribution).
Attribution scope: project formalization contributors, confirmed by the submitter on 2026-11-04.
-/

import IntegerProgramming_Conforti_2014.Integer.Chapters.Chap08.section_8_4.ch8_sec8_4_theorem_8_20.Calls

/-! Binary search over roll budgets. Counters refer solely to the calls
to the integer feasibility programs, excluding all surrounding work. -/
namespace CuttingStockProblem.Cells820

def maxDim (m : ℕ) := (2*m+2)*2^m
abbrev Bank (m : ℕ) := Fin (maxDim m + 1) → Kernel
variable {m : ℕ} (p : CuttingStockProblem m) (bank : Bank m)

def selectKernel (q : Job p) :=
  bank ⟨min (dim p q) (maxDim m),Nat.lt_succ_of_le (min_le_right _ _)⟩

def Certified : Prop := ∀ i, (bank i).certified i.val

theorem bank_exists (m : ℕ) : ∃ bank : Bank m, Certified bank := by
  choose e he using fun i : Fin (maxDim m + 1) => kernel_exists i.val
  exact ⟨e,he⟩

theorem for_job (ok : Certified bank) {q : Job p} (hq : q ∈ jobs p) :
    (selectKernel p bank q).certified (dim p q) := by
  have h := ok ⟨min (dim p q) (maxDim m),Nat.lt_succ_of_le (min_le_right _ _)⟩
  change (selectKernel p bank q).certified (min (dim p q) (maxDim m)) at h
  rwa [min_eq_left (show dim p q ≤ maxDim m from (job_size p q hq).1)] at h

def goal := (List.ofFn p.demand).sum
def Possible (B : ℕ) : Prop :=
  ∃ y : cutting_stock_usage p.width p.stockWidth, y.Feasible p.demand ∧ y.objective ≤ B

lemma possible_goal : Possible p (goal p) := by
  exact ⟨p.usage p.seed,(p.covers_iff _).mp p.seed_covers,by
    simp [usage_objective,seed_length,goal,List.sum_ofFn]⟩

/-- Upper bound for proving the estimate. Never computed by the search. -/
noncomputable def cap :=
  ((jobs p).toFinset.sup fun q => (Finset.range (goal p+1)).sup fun B =>
    (selectKernel p bank q).fuel (payload p q B).length)

lemma cap_lead {q : Job p} (hq : q ∈ jobs p) {B : ℕ} (hb : B ≤ goal p) :
    (selectKernel p bank q).fuel (payload p q B).length ≤ cap p bank := by
  unfold cap
  exact (Finset.le_sup (f := fun r => (selectKernel p bank q).fuel (payload p q r).length)
    (Finset.mem_range.mpr (Nat.lt_succ_of_le hb))).trans
      (Finset.le_sup (f := fun z => (Finset.range (goal p+1)).sup fun r =>
        (selectKernel p bank z).fuel (payload p z r).length) (List.mem_toFinset.mpr hq))

structure Stats where
  calls : ℕ
  instructions : ℕ
  deriving Repr

def Stats.plus (a b : Stats) : Stats :=
  ⟨a.calls+b.calls,a.instructions+b.instructions⟩

def Within (s : Stats) (N : ℕ) := s.calls ≤ N ∧
  s.calls ≤ s.instructions ∧ s.instructions ≤ s.calls * cap p bank

lemma within_add {a b : Stats} {N M : ℕ} (ha : Within p bank a N) (hb : Within p bank b M) :
    Within p bank (a.plus b) (N+M) := by
  refine ⟨Nat.add_le_add ha.1 hb.1,Nat.add_le_add ha.2.1 hb.2.1,?_⟩
  simp only [Stats.plus,Nat.add_mul]
  exact Nat.add_le_add ha.2.2 hb.2.2

def tryJobs (B : ℕ) : List (Job p) → Option (Option p.Table × Stats)
  | [] => some (none,⟨0,0⟩)
  | q::qs => do
    let (ans,k) ← call p q B (selectKernel p bank q)
    match ans with
    | some t => return (some t,⟨1,k⟩)
    | none =>
      let (v,s) ← tryJobs B qs
      return (v,Stats.plus ⟨1,k⟩ s)

def outcome (B : ℕ) (l : List (Job p)) : Option p.Table → Prop
  | none => ∀ j ∈ l, ¬ contains_integral_point (Dense.K (number p j) (systemRows p j B))
  | some t => Good p B t

theorem try_spec (ok : Certified bank) {B : ℕ} (hb : B ≤ goal p)
    (l : List (Job p)) (hl : l ⊆ jobs p) :
    ∃ a s, tryJobs p bank B l = some (a,s) ∧ Within p bank s l.length ∧ outcome p B l a := by
  induction l with
  | nil => exact ⟨none,⟨0,0⟩,rfl,by simp [Within],by simp [outcome]⟩
  | cons q qs ih =>
    have hq : q ∈ jobs p := hl (List.mem_cons_self ..)
    obtain ⟨a,k,hk,hpos,hcost,ha⟩ := call_spec p q B _ (for_job p bank ok hq)
    have hw : Within p bank ⟨1,k⟩ 1 :=
      ⟨le_rfl,hpos,by simpa using hcost.trans (cap_lead p bank hq hb)⟩
    cases a with
    | some t => exact ⟨some t,⟨1,k⟩,by simp [tryJobs,hk],
        ⟨by simp,hw.2⟩,ha⟩
    | none =>
      obtain ⟨a,s,hs,hc,he⟩ := ih (fun _ h => hl (List.mem_cons_of_mem _ h))
      refine ⟨a,Stats.plus ⟨1,k⟩ s,by simp [tryJobs,hk,hs],?_,?_⟩
      · simpa [Nat.add_comm] using within_add p bank hw hc
      · cases a with
        | some _ => exact he
        | none =>
          intro j hj
          rcases List.mem_cons.mp hj with rfl|h
          · exact ha
          · exact he j h

theorem decision (ok : Certified bank) {B : ℕ} (hb : B ≤ goal p) :
    ∃ a s, tryJobs p bank B (jobs p) = some (a,s) ∧ Within p bank s (jobs p).length ∧
      match a with
      | none => ¬ Possible p B
      | some t => Good p B t := by
  obtain ⟨a,s,hs,hc,he⟩ := try_spec p bank ok hb (jobs p) (by simp)
  refine ⟨a,s,hs,hc,?_⟩
  cases a with
  | some t => exact he
  | none =>
    intro h
    obtain ⟨j,hj,hf⟩ := (reduction p B).mp h
    exact he j hj hf

end CuttingStockProblem.Cells820
