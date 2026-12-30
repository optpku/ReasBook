/-
Authors: Ziyu Wang, Zaiwen Wen
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: TropicalFatFish/ReasBook-integer-programming@d380aaa277a7a97379616d8bd2809e751c1052f4:ReasBook/Books/IntegerProgramming_Conforti_2014/README.md (Confirmed formalization attribution).
Attribution scope: project formalization contributors, confirmed by the submitter on 2026-11-04.
-/

import IntegerProgramming_Conforti_2014.Integer.Chapters.Chap04.section_4_3_2.ch4_sec4_3_2_remark_4_12.InitialLP

/-! Use the first answer once. Only a finite optimum starts the
original arc deletion pass. Report the minimum with its original sign. -/
namespace Path412
open LPCalls EllipsoidCut.Grid.Objective EncodingSize
variable (d : Net)

inductive Result (d : Net) where
  | empty
  | unbounded
  | path (cost : ℚ) (arcs : Mask d)
  deriving Repr

def Result.size : Result d → ℕ
  | .path v _ => 2 + rational v + d.m.size + d.m
  | _ => 2

structure Report (d : Net) where
  result : Result d
  calls : ℕ
  solver : ℕ
  other : ℕ
  deriving Repr

def Report.total (r : Report d) := r.solver + r.other

def execute (a b : Phase) : Report d :=
  let s := Dense.solver a b
  let z := s (query d (blank d))
  let w := assemble d (blank d) + z.1.bits
  match z.1 with
  | .empty => ⟨.empty,1,z.2,w+4⟩
  | .unbounded => ⟨.unbounded,1,z.2,w+4⟩
  | .optimum v =>
    let t := prune d s v (List.finRange d.m)
    ⟨.path (-v) (Vector.ofFn fun i => !(t.excluded.get i)),t.calls+1,t.solver+z.2,
      t.other+w+Equal324.move (bits d)+2*z.1.bits+4⟩

def Valid (r : Report d) : Prop :=
  match r.result with
  | .empty => ¬ Reachable d ∧ r.calls = 1
  | .unbounded => (Reachable d ∧ (graph d).HasNegativeLengthCircuit) ∧ r.calls = 1
  | .path v u => Given d ∧ r.calls = d.m+1 ∧
      ∃ p, (graph d).IsShortestStPath p ∧ (graph d).pathLength p = (v:ℝ) ∧
        ∀ i, u.get i = true ↔ i ∈ p

variable {a b : Phase}

lemma finite_eq {v : ℚ} (he : (Dense.solver a b (query d (blank d))).1 = .optimum v) :
    (execute d a b).result = .path (-v) (run d (Dense.solver a b)).arcs ∧
    (execute d a b).calls = (run d (Dense.solver a b)).calls ∧
    (execute d a b).solver = (run d (Dense.solver a b)).solver := by
  simp only [execute,run,he,target,and_self]

lemma classified (hst : d.s ≠ d.t) (h : Correct (Dense.solver a b)) :
    Valid d (execute d a b) := by
  have hh := h (query d (blank d))
  cases he : (Dense.solver a b (query d (blank d))).1 with
  | empty =>
    rw [he] at hh
    simp only [Valid,execute,he]
    exact ⟨initial_empty d hst hh,trivial⟩
  | unbounded =>
    rw [he] at hh
    simp only [Valid,execute,he]
    exact ⟨initial_unbounded d hst hh,trivial⟩
  | optimum v =>
    rw [he] at hh
    have g := initial_optimum d hst hh
    obtain ⟨hp,hl⟩ := initial d g hh
    obtain ⟨q,hq,_,hqv⟩ := hp
    obtain ⟨p,hp,hu⟩ := correct d g h
    obtain ⟨hr,hc,_⟩ := finite_eq d he
    rw [Valid,hr,hc,calls]
    refine ⟨g,rfl,p,hp,?_,hu⟩
    rw [Rat.cast_neg]
    exact le_antisymm ((hp.2 q hq).trans hqv) (hl p hp.1)

lemma charge :
    Report.total d (execute d a b) + Result.size d (execute d a b).result ≤
    (run d (Dense.solver a b)).solver + (run d (Dense.solver a b)).other +
    3*(Dense.solver a b (query d (blank d))).1.bits + d.m.size + d.m + 6 := by
  have neg (v : ℚ) : rational (-v) = rational v := by simp
  cases he : (Dense.solver a b (query d (blank d))).1 <;>
    simp only [Report.total,execute,run,he,target,Result.size,Reply.bits,neg] <;>
    omega

end Path412
