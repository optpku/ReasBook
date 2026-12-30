/-
Authors: Ziyu Wang, Zaiwen Wen
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: TropicalFatFish/ReasBook-integer-programming@d380aaa277a7a97379616d8bd2809e751c1052f4:ReasBook/Books/IntegerProgramming_Conforti_2014/README.md (Confirmed formalization attribution).
Attribution scope: project formalization contributors, confirmed by the submitter on 2026-11-04.
-/

import IntegerProgramming_Conforti_2014.Integer.Chapters.Chap08.section_8_4.ch8_sec8_4_theorem_8_20.Transfer.Payload

namespace CuttingStockProblem.Cells820.Transfer
variable {m : ℕ} (p : CuttingStockProblem m) (bank : Bank m)

/-- Requirements for the scan and bisection: all kernels fit and every
feasible budget is detected. Soundness comes from the unchanged decoder. -/
def Sufficient (l : List (Job p)) : Prop :=
  (∀ q ∈ l, Fits p q) ∧ ∀ B, Possible p B →
    ∃ q ∈ l, contains_integral_point (Dense.K (number p q) (systemRows p q B))

theorem sufficient (L : p.Plan) (cover : Covers p L) : Sufficient p (jobs p L) :=
  ⟨fun _ h => fits p L h, fun B => (reduction p L cover B).mp⟩

/-- Only the recorded integer feasibility calls and their instructions
are counted. This does not measure scheduling or the external encoding. -/
def Within (s : Stats) (N : ℕ) := s.calls ≤ N ∧
  s.calls ≤ s.instructions ∧ s.instructions ≤ s.calls * (capPoly bank).eval p.fieldBits

lemma within_add {a b : Stats} {N M : ℕ} (ha : Within p bank a N) (hb : Within p bank b M) :
    Within p bank (a.plus b) (N+M) := by
  refine ⟨Nat.add_le_add ha.1 hb.1,Nat.add_le_add ha.2.1 hb.2.1,?_⟩
  simp only [Stats.plus,Nat.add_mul]
  exact Nat.add_le_add ha.2.2 hb.2.2

theorem try_spec (ok : Certified bank) {B : ℕ} (hb : B ≤ goal p)
    (l : List (Job p)) (hl : ∀ q ∈ l, Fits p q) :
    ∃ a s, tryJobs p bank B l = some (a,s) ∧ Within p bank s l.length ∧ outcome p B l a := by
  induction l with
  | nil => exact ⟨none,⟨0,0⟩,rfl,by simp [Within],by simp [outcome]⟩
  | cons q qs ih =>
    have hq : Fits p q := hl q (List.mem_cons_self ..)
    obtain ⟨a,k,hk,hpos,hcost,ha⟩ := call_spec p q B _ (for_job p bank ok hq)
    have hw : Within p bank ⟨1,k⟩ 1 :=
      ⟨le_rfl,hpos,by simpa using hcost.trans (deadline p bank hq hb)⟩
    cases a with
    | some t => exact ⟨some t,⟨1,k⟩,by simp [tryJobs,hk],
        ⟨by simp,hw.2⟩,ha⟩
    | none =>
      obtain ⟨a,s,hs,hc,he⟩ := ih (fun j h => hl j (List.mem_cons_of_mem _ h))
      refine ⟨a,Stats.plus ⟨1,k⟩ s,by simp [tryJobs,hk,hs],?_,?_⟩
      · simpa [Nat.add_comm] using within_add p bank hw hc
      · cases a with
        | some _ => exact he
        | none =>
          intro j hj
          rcases List.mem_cons.mp hj with rfl|h
          · exact ha
          · exact he j h

variable (l : List (Job p))

theorem decision_on (ok : Certified bank) (hl : Sufficient p l) {B : ℕ} (hb : B ≤ goal p) :
    ∃ a s, tryJobs p bank B l = some (a,s) ∧ Within p bank s l.length ∧
      match a with
      | none => ¬ Possible p B
      | some t => Good p B t := by
  obtain ⟨a,s,hs,hc,he⟩ := try_spec p bank ok hb l hl.1
  refine ⟨a,s,hs,hc,?_⟩
  cases a with
  | some t => exact he
  | none =>
    intro h
    obtain ⟨q,hq,hf⟩ := hl.2 B h
    exact he q hq hf

/-- Same scan as Cells820.tryJobs, now executed on the supplied columns. -/
theorem decision (L : p.Plan) (cover : Covers p L) (ok : Certified bank)
    {B : ℕ} (hb : B ≤ goal p) :
    ∃ a s, tryJobs p bank B (jobs p L) = some (a,s) ∧ Within p bank s (jobs p L).length ∧
      match a with
      | none => ¬ Possible p B
      | some t => Good p B t :=
  decision_on p bank _ ok (sufficient p L cover) hb

def bisect : ℕ → ℕ → ℕ → Option (p.Table × Stats)
  | 0, _, hi => do
    let (some t,s) ← tryJobs p bank hi l | none
    return (t,s)
  | n+1, lo, hi => do
    let mid := (lo+hi)/2
    let (a,s) ← tryJobs p bank mid l
    let (u,r) ← match a with
      | some _ => bisect n lo mid
      | none => bisect n (mid+1) hi
    return (u,s.plus r)

theorem bisect_spec (ok : Certified bank) (hsuff : Sufficient p l) (n lo hi : ℕ) (hl : Lower p lo)
    (hh : Possible p hi) (hu : hi ≤ goal p) (hd : hi < lo + 2^n) :
    ∃ t s, bisect p bank l n lo hi = some (t,s) ∧
      Within p bank s ((n+1)*l.length) ∧
      ExactDemand p.demand (p.tableUsage t) ∧ (p.tableUsage t).IsOptimal p.demand := by
  have hle : lo ≤ hi := by
    obtain ⟨y,hy,hb⟩ := hh
    exact (hl y hy).trans hb
  induction n generalizing lo hi with
  | zero =>
    obtain ⟨a,s,hs,hw,he⟩ := decision_on p bank l ok hsuff hu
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
    obtain ⟨a,s,hs,hw,he⟩ := decision_on p bank l ok hsuff (hm.2.trans hu)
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

def solveOn := bisect p bank l ((goal p).log2+1) 0 (goal p)

theorem solve_on_spec (ok : Certified bank) (hl : Sufficient p l) :
    ∃ t s, solveOn p bank l = some (t,s) ∧
      Within p bank s (((goal p).log2+2)*l.length) ∧
      ExactDemand p.demand (p.tableUsage t) ∧ (p.tableUsage t).IsOptimal p.demand :=
  bisect_spec p bank l ok hl _ _ _ (fun _ _ => Nat.zero_le _) (possible_goal p) le_rfl
    (by rw [Nat.zero_add]; exact Nat.lt_log2_self)

/-- The executable takes only a bank and the supplied plan, not a coverage proof. -/
def solve (L : p.Plan) := solveOn p bank (jobs p L)

theorem solve_spec (L : p.Plan) (cover : Covers p L) (ok : Certified bank) :
    ∃ t s, solve p bank L = some (t,s) ∧
      Within p bank s (((goal p).log2+2)*(jobs p L).length) ∧
      ExactDemand p.demand (p.tableUsage t) ∧ (p.tableUsage t).IsOptimal p.demand :=
  solve_on_spec p bank _ ok (sufficient p L cover)

end CuttingStockProblem.Cells820.Transfer
