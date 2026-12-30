/-
Authors: Ziyu Wang, Zaiwen Wen
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: TropicalFatFish/ReasBook-integer-programming@d380aaa277a7a97379616d8bd2809e751c1052f4:ReasBook/Books/IntegerProgramming_Conforti_2014/README.md (Confirmed formalization attribution).
Attribution scope: project formalization contributors, confirmed by the submitter on 2026-11-04.
-/

import IntegerProgramming_Conforti_2014.Integer.Chapters.Chap08.section_8_4.ch8_sec8_4_theorem_8_20.Control.Dispatch

namespace CuttingStockProblem.Cells820.Control
open Polynomial
variable {m : ℕ} (p : CuttingStockProblem m) (bank : Bank m)

/-- Instrumentation only. A solver instruction is kept separate from a
local transition of the controller, including a clock transition. -/
structure Bill where
  solver : Stats
  localSteps : ℕ
  deriving Repr

def Bill.plus (s t : Bill) : Bill :=
  ⟨s.solver.plus t.solver,s.localSteps+t.localSteps⟩

def Bill.tick (s : Bill) (k : ℕ) : Bill := ⟨s.solver,s.localSteps+k⟩

def Bill.fits (s : Bill) (countLimit rate overhead : ℕ) : Prop :=
  s.solver.calls ≤ countLimit ∧ s.solver.calls ≤ s.solver.instructions ∧
    s.localSteps+s.solver.instructions ≤ s.solver.calls*rate + overhead

lemma Bill.join {s t : Bill} {a b r x y : ℕ} (hs : s.fits a r x) (ht : t.fits b r y) :
    (s.plus t).fits (a+b) r (x+y) := by
  simp only [fits,plus,Stats.plus,Nat.add_mul] at *
  omega

lemma Bill.more {s : Bill} {a r x y k : ℕ} (hs : s.fits a r x) (hk : x+k ≤ y) :
    (s.tick k).fits a r y := by
  unfold fits tick at *
  simp only at *
  omega

/-- Jobs are shared. Test the cons tag, then inspect the returned status.
A hit returns without reading the tail. An exhausted list costs one tag
test. Neither a plan nor a returned table is copied. -/
def scan (d : Deck) (B : ℕ) : List (Job p) → Option (Option p.Table × Bill)
  | [] => some (none,⟨⟨0,0⟩,1⟩)
  | q::qs => do
    let (ans,k,w) ← launch p d B q
    let s : Bill := ⟨⟨1,k⟩,w+2⟩
    match ans with
    | some t => return (some t,s)
    | none =>
      let (v,t) ← scan d B qs
      return (v,s.plus t)

/-- Two local transitions per visited job, in addition to launch. -/
noncomputable def rate (S : Polynomial ℕ) := perCall bank S + C 2

def Sized (l : List (Job p)) := ∀ q ∈ l, dim p q ≤ maxDim m

def Encoded (l : List (Job p)) (N : ℕ) :=
  ∀ q ∈ l, ∀ B ≤ goal p, (payload p q B).length ≤ N

theorem scan_spec (ok : Certified bank) (S : Polynomial ℕ) (L B : ℕ) (hb : B ≤ goal p)
    (l : List (Job p)) (hd : Sized p l) (he : Encoded p l (S.eval L)) :
    ∃ a s, scan p (deck bank) B l = some (a,s) ∧
      tryJobs p bank B l = some (a,s.solver) ∧
      s.fits l.length ((rate bank S).eval L) 1 ∧ outcome p B l a ∧
      (a = none → s.solver.calls = l.length) := by
  induction l with
  | nil => exact ⟨none,⟨⟨0,0⟩,1⟩,rfl,rfl,by simp [Bill.fits],by simp [outcome],by simp⟩
  | cons q qs ih =>
    obtain ⟨a,k,w,hl,hc,hk,hw,ha⟩ := launch_spec p bank ok S L B q
      (hd _ List.mem_cons_self) (he _ List.mem_cons_self B hb)
    let s : Bill := ⟨⟨1,k⟩,w+2⟩
    have hf : s.fits 1 ((rate bank S).eval L) 0 := by
      simp only [s,Bill.fits,rate,eval_add,eval_C,Nat.one_mul]
      omega
    cases a with
    | some t =>
      refine ⟨some t,s,by simp [scan,hl,s],by simp [tryJobs,hc,s],?_,ha,by simp⟩
      simp only [Bill.fits,List.length_cons] at *
      omega
    | none =>
      obtain ⟨v,t,hs,ht,hf',hv,hn⟩ := ih
        (fun j h => hd j (List.mem_cons_of_mem _ h))
        (fun j h => he j (List.mem_cons_of_mem _ h))
      refine ⟨v,s.plus t,by simp [scan,hl,hs,s],by simp [tryJobs,hc,ht,s,Bill.plus],
        by simpa [Nat.add_comm] using Bill.join hf hf',?_,?_⟩
      · cases v with
        | some _ => exact hv
        | none =>
          intro j hj
          rcases List.mem_cons.mp hj with rfl|h
          · exact ha
          · exact hv j h
      · intro h
        simp [Bill.plus,Stats.plus,s,hn h,Nat.add_comm]

end CuttingStockProblem.Cells820.Control
