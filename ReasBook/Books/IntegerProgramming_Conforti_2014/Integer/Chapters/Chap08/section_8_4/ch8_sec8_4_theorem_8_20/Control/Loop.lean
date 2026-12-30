/-
Authors: Ziyu Wang, Zaiwen Wen
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: TropicalFatFish/ReasBook-integer-programming@d380aaa277a7a97379616d8bd2809e751c1052f4:ReasBook/Books/IntegerProgramming_Conforti_2014/README.md (Confirmed formalization attribution).
Attribution scope: project formalization contributors, confirmed by the submitter on 2026-11-04.
-/

import IntegerProgramming_Conforti_2014.Integer.Chapters.Chap08.section_8_4.ch8_sec8_4_theorem_8_20.Control.Scan

namespace CuttingStockProblem.Cells820.Control
open Polynomial
variable {m : ℕ} (p : CuttingStockProblem m) (bank : Bank m)

/-- Extensional interface, with the job list made explicit. -/
def path (l : List (Job p)) : ℕ → ℕ → ℕ → Option (p.Table × Stats)
  | 0, _, hi => do
    let (some t,s) ← tryJobs p bank hi l | none
    return (t,s)
  | n+1,lo,hi => do
    let mid := (lo+hi)/2
    let (a,s) ← tryJobs p bank mid l
    let (u,r) ← match a with
      | some _ => path l n lo mid
      | none => path l n (mid+1) hi
    return (u,s.plus r)

theorem path_jobs (n lo hi : ℕ) :
    path p bank (jobs p) n lo hi = bisect p bank n lo hi := by
  induction n generalizing lo hi with
  | zero => rfl
  | succ n ih =>
    simp only [path,bisect,ih]
    rcases tryJobs p bank ((lo+hi)/2) (jobs p) with _|⟨(_|_),_⟩ <;> rfl

/-- Test the remaining depth, transfer to scan and branch on its tag.
The terminal scan keeps its bill even if there is no answer. Only the
negative branch computes a successor. The next scan reuses the head. -/
def loop (d : Deck) (l : List (Job p)) : ℕ → ℕ → ℕ → Option (Option p.Table × Bill)
  | 0,_,hi => do
    let (a,s) ← scan p d hi l
    return (a,s.tick 3)
  | n+1,lo,hi => do
    let h := half lo hi
    let (a,s) ← scan p d h.1 l
    match a with
    | some _ =>
      let (u,r) ← loop d l n lo h.1
      return (u,(s.plus r).tick (h.2+3))
    | none =>
      let j := advance h.1
      let (u,r) ← loop d l n j.1 hi
      return (u,(s.plus r).tick (h.2+j.2+3))

/-- Allow lo = hi+1, which occurs when even the last budget fails.
Both children stay in range; the width halves even in this case. -/
theorem children (n lo hi : ℕ) (hr : lo ≤ hi+1) (hg : hi < lo + 2^(n+1)) :
    let b := (lo+hi)/2
    lo ≤ b+1 ∧ b ≤ hi ∧ b < lo + 2^n ∧ hi < b+1 + 2^n := by
  rw [pow_succ] at hg
  dsimp
  omega

def roundsCost (w : ℕ) := 2*w+9

theorem loop_spec (ok : Certified bank) (S : Polynomial ℕ) (L : ℕ) (l : List (Job p))
    (hd : Sized p l) (he : Encoded p l (S.eval L)) (n lo hi : ℕ)
    (hr : lo ≤ hi+1) (hu : hi ≤ goal p) (hg : hi < lo + 2^n) :
    ∃ a s, loop p (deck bank) l n lo hi = some (a,s) ∧
      path p bank l n lo hi = a.map (fun t => (t,s.solver)) ∧
      s.fits ((n+1)*l.length) ((rate bank S).eval L) ((n+1)*roundsCost (digits p)) := by
  induction n generalizing lo hi with
  | zero =>
    obtain ⟨a,s,hs,ht,hf,_⟩ := scan_spec p bank ok S L hi hu l hd he
    refine ⟨a,s.tick 3,by simp [loop,hs],?_,?_⟩
    · cases a <;> simp [path,ht,Bill.tick]
    · rw [Nat.one_mul,Nat.one_mul]
      exact Bill.more hf (by unfold roundsCost; omega)
  | succ n ih =>
    let b := (lo+hi)/2
    obtain ⟨hb,hbh,hg₁,hg₂⟩ := children n lo hi hr hg
    have hu' : b ≤ goal p := hbh.trans hu
    obtain ⟨a,s,hs,ht,hf,_⟩ := scan_spec p bank ok S L b hu' l hd he
    have hw := (power p).2.2
    have ht₂ : goal p+1 < 2^(digits p+1) := by rw [pow_succ]; have := small_one p; omega
    obtain ⟨hv,hk⟩ := half_spec lo hi (digits p+1) (by omega) (by omega)
    change (half lo hi).1 = b at hv
    cases a with
    | some t =>
      obtain ⟨u,r,hu₁,hu₂,hf'⟩ := ih lo b hb hu' hg₁
      refine ⟨u,(s.plus r).tick ((half lo hi).2+3),by simp [loop,hv,hs,hu₁],?_,?_⟩
      · unfold b at ht hu₂
        cases u <;> simp [path,ht,hu₂,Bill.tick,Bill.plus]
      · rw [Nat.succ_mul,Nat.add_comm _ l.length,Nat.succ_mul (n+1) (roundsCost _)]
        apply Bill.more (Bill.join hf hf')
        unfold roundsCost
        omega
    | none =>
      obtain ⟨hj,hk'⟩ := advance_spec b (digits p) (by omega)
      obtain ⟨u,r,hu₁,hu₂,hf'⟩ := ih (b+1) hi (by omega) hu hg₂
      refine ⟨u,(s.plus r).tick ((half lo hi).2+(advance b).2+3),
        by simp [loop,hv,hs,hj,hu₁],?_,?_⟩
      · unfold b at ht hu₂
        cases u <;> simp [path,ht,hu₂,Bill.tick,Bill.plus]
      · rw [Nat.succ_mul,Nat.add_comm _ l.length,Nat.succ_mul (n+1) (roundsCost _)]
        apply Bill.more (Bill.join hf hf')
        unfold roundsCost
        omega

end CuttingStockProblem.Cells820.Control
