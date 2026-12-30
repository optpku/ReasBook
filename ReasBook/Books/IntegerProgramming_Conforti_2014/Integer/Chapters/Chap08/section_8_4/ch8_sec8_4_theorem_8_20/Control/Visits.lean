/-
Authors: Ziyu Wang, Zaiwen Wen
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: TropicalFatFish/ReasBook-integer-programming@d380aaa277a7a97379616d8bd2809e751c1052f4:ReasBook/Books/IntegerProgramming_Conforti_2014/README.md (Confirmed formalization attribution).
Attribution scope: project formalization contributors, confirmed by the submitter on 2026-11-04.
-/

import IntegerProgramming_Conforti_2014.Integer.Chapters.Chap08.section_8_4.ch8_sec8_4_theorem_8_20.Control.Digits

/-! Proof-side receipts for composing other stages. No log is allocated
by the controller. Every receipt identifies the actual job, budget, answer,
solver instruction count and launch cost. -/
namespace CuttingStockProblem.Cells820.Control
open Polynomial
variable {m : ℕ} (p : CuttingStockProblem m) (bank : Bank m)

structure Visit where
  job : Job p
  bound : ℕ
  answer : Option p.Table
  instructions : ℕ
  work : ℕ

def Valid (l : List (Job p)) (v : Visit p) :=
  v.job ∈ l ∧ v.bound ≤ goal p ∧
  launch p (deck bank) v.bound v.job = some (v.answer,v.instructions,v.work) ∧
  call p v.job v.bound (selectKernel p bank v.job) = some (v.answer,v.instructions) ∧
  0 < v.instructions ∧ Answer p v.job v.bound v.answer

def CoversBill (l : List (Job p)) (s : Bill) :=
  ∃ vs : List (Visit p), (∀ v ∈ vs, Valid p bank l v) ∧
    vs.length = s.solver.calls ∧ (vs.map Visit.instructions).sum = s.solver.instructions ∧
    (vs.map Visit.work).sum + 2*vs.length ≤ s.localSteps

lemma combine {l : List (Job p)} {s t : Bill} (hs : CoversBill p bank l s)
    (ht : CoversBill p bank l t) : CoversBill p bank l (s.plus t) := by
  obtain ⟨u,hu,ha,hb,hc⟩ := hs
  obtain ⟨v,hv,hd,he,hf⟩ := ht
  refine ⟨u++v,fun r h => (List.mem_append.mp h).elim (hu r) (hv r),?_⟩
  simp only [Bill.plus,Stats.plus,List.length_append,List.map_append,List.sum_append]
  omega

lemma adjust {l : List (Job p)} {s : Bill} (hs : CoversBill p bank l s) (n : ℕ) :
    CoversBill p bank l (s.tick n) := by
  obtain ⟨u,hu,ha,hb,hc⟩ := hs
  exact ⟨u,hu,ha,hb,hc.trans (Nat.le_add_right _ _)⟩

theorem scan_visits (ok : Certified bank) (l : List (Job p)) (hd : Sized p l)
    (B : ℕ) (hb : B ≤ goal p) (qs : List (Job p)) (hsub : qs ⊆ l)
    {a : Option p.Table} {s : Bill} (hs : scan p (deck bank) B qs = some (a,s)) :
    CoversBill p bank l s := by
  induction qs generalizing a s with
  | nil =>
    simp [scan] at hs
    obtain ⟨rfl,rfl⟩ := hs
    exact ⟨[],by simp⟩
  | cons q qs ih =>
    have hq := hsub (List.mem_cons_self ..)
    obtain ⟨z,k,w,hj,hc,hk,_,hz⟩ := launch_spec p bank ok X (peak p l) B q (hd q hq)
      (by rw [eval_X]; exact peak_spec p l q hq B hb)
    have ho : CoversBill p bank l ⟨⟨1,k⟩,w+2⟩ := by
      let v : Visit p := ⟨q,B,z,k,w⟩
      have hv : Valid p bank l v := ⟨hq,hb,hj,hc,hk,hz⟩
      refine ⟨[v],?_,?_⟩
      · simpa using hv
      · simp [v]
    cases z with
    | some t =>
      simp [scan,hj] at hs
      obtain ⟨rfl,rfl⟩ := hs
      exact ho
    | none =>
      cases ht : scan p (deck bank) B qs with
      | none => simp [scan,hj,ht] at hs
      | some r =>
        obtain ⟨u,t⟩ := r
        simp [scan,hj,ht] at hs
        obtain ⟨rfl,rfl⟩ := hs
        exact combine p bank ho (ih (fun _ h => hsub (List.mem_cons_of_mem _ h)) ht)

theorem loop_visits (ok : Certified bank) (l : List (Job p)) (hd : Sized p l)
    (n lo hi : ℕ) (hr : lo ≤ hi+1) (hu : hi ≤ goal p) (hg : hi < lo+2^n)
    {a : Option p.Table} {s : Bill} (hs : loop p (deck bank) l n lo hi = some (a,s)) :
    CoversBill p bank l s := by
  induction n generalizing lo hi a s with
  | zero =>
    cases ht : scan p (deck bank) hi l with
    | none => simp [loop,ht] at hs
    | some r =>
      obtain ⟨z,t⟩ := r
      simp [loop,ht] at hs
      obtain ⟨rfl,rfl⟩ := hs
      exact adjust p bank (scan_visits p bank ok l hd hi hu l (by simp) ht) _
  | succ n ih =>
    let b := (lo+hi)/2
    obtain ⟨hb,hbh,hg₁,hg₂⟩ := children n lo hi hr hg
    have hu' : b ≤ goal p := hbh.trans hu
    have hw := (power p).2.2
    have ht₂ : goal p+1 < 2^(digits p+1) := by rw [pow_succ]; have := small_one p; omega
    have hv : (half lo hi).1 = b := (half_spec lo hi (digits p+1) (by omega) (by omega)).1
    cases ht : scan p (deck bank) b l with
    | none => simp [loop,hv,ht] at hs
    | some r =>
      obtain ⟨z,t⟩ := r
      have hc := scan_visits p bank ok l hd b hu' l (by simp) ht
      cases z with
      | some _ =>
        cases he : loop p (deck bank) l n lo b with
        | none => simp [loop,hv,ht,he] at hs
        | some u =>
          obtain ⟨v,r⟩ := u
          simp [loop,hv,ht,he] at hs
          obtain ⟨rfl,rfl⟩ := hs
          exact adjust p bank (combine p bank hc (ih lo b hb hu' hg₁ he)) _
      | none =>
        have hj := (advance_spec b (digits p) (by omega)).1
        cases he : loop p (deck bank) l n (b+1) hi with
        | none => simp [loop,hv,ht,hj,he] at hs
        | some u =>
          obtain ⟨v,r⟩ := u
          simp [loop,hv,ht,hj,he] at hs
          obtain ⟨rfl,rfl⟩ := hs
          exact adjust p bank (combine p bank hc (ih (b+1) hi (by omega) hu hg₂ he)) _

theorem execute_visits (ok : Certified bank) (l : List (Job p)) (hd : Sized p l)
    {a : Option p.Table} {s : Bill}
    (hs : execute p (deck bank) (List.ofFn p.demand) l = some (a,s)) :
    CoversBill p bank l s := by
  have ht : (total (List.ofFn p.demand)).1 = goal p :=
    (total_spec (List.ofFn p.demand) (digits p) (power p).2.2).1
  cases he : loop p (deck bank) l ((goal p).log2+1) 0 (goal p) with
  | none => simp [execute,ht,depth_spec,he] at hs
  | some u =>
    obtain ⟨v,r⟩ := u
    simp [execute,ht,depth_spec,he] at hs
    obtain ⟨rfl,rfl⟩ := hs
    exact adjust p bank (loop_visits p bank ok l hd _ _ _ (Nat.zero_le _) le_rfl
      (by rw [Nat.zero_add]; exact Nat.lt_log2_self) he) _

/-- Composition rule only. The additional fee is separate from the
certified controller bill. Its bound must be proved by the other stage. -/
theorem extra_per_visit (l : List (Job p)) (s : Bill) (hs : CoversBill p bank l s) :
    ∃ vs : List (Visit p), (∀ v ∈ vs, Valid p bank l v) ∧
      vs.length = s.solver.calls ∧ (vs.map Visit.instructions).sum = s.solver.instructions ∧
      ∀ (fee : Visit p → ℕ) (K : ℕ), (∀ v, Valid p bank l v → fee v ≤ K) →
        (vs.map fee).sum ≤ s.solver.calls*K := by
  obtain ⟨u,hv,hn,hk,hw⟩ := hs
  refine ⟨u,hv,hn,hk,fun fee K h => ?_⟩
  rw [← hn]
  clear hn hk hw
  induction u with
  | nil => simp
  | cons v u ih =>
    rw [List.map_cons,List.sum_cons,List.length_cons,Nat.succ_mul,Nat.add_comm _ K]
    exact Nat.add_le_add (h v (hv _ List.mem_cons_self))
      (ih (fun _ hu => hv _ (List.mem_cons_of_mem _ hu)))

end CuttingStockProblem.Cells820.Control
