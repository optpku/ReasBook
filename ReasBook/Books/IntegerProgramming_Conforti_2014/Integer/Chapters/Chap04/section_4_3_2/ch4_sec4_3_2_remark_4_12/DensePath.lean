/-
Authors: Ziyu Wang, Zaiwen Wen
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: TropicalFatFish/ReasBook-integer-programming@d380aaa277a7a97379616d8bd2809e751c1052f4:ReasBook/Books/IntegerProgramming_Conforti_2014/README.md (Confirmed formalization attribution).
Attribution scope: project formalization contributors, confirmed by the submitter on 2026-11-04.
-/

import IntegerProgramming_Conforti_2014.Integer.Chapters.Chap04.section_4_3_2.ch4_sec4_3_2_remark_4_12.Classified

/-! Uniform bit costs for both the tagged answer and the original
chapter-one map on the textbook domain. -/
namespace Path412
open LPCalls EllipsoidCut.Grid.Objective Polynomial

noncomputable def totalBound (p : Polynomial ℕ) : Polynomial ℕ :=
  let u := p.comp ((4*(2*(X+3))+2)^3+X+2)
  time (p+p) + 3*u + X + X + 6

variable {a b : Phase} {p : Polynomial ℕ}

theorem paid (ht : Timed (Dense.solver a b) p) (d : Net) :
    Report.total d (execute d a b) + Result.size d (execute d a b).result ≤
      (totalBound p).eval (bits d) := by
  have hr : (run d (Dense.solver a b)).solver + (run d (Dense.solver a b)).other ≤
      (time (p+p)).eval (bits d) := (machine (Dense.routine a b p ht)).runtime_le d
  have hz : (Dense.solver a b (query d (blank d))).1.bits ≤ p.eval (width (bits d)) :=
    (Nat.le_add_left ..).trans (subroutine d _ ht)
  have hm := arc_bound d
  have hw := (ChapterOneCheck.size_le d.m).trans hm
  refine (charge d).trans ?_
  simp only [totalBound,eval_add,eval_mul,eval_comp,eval_X,eval_ofNat,eval_pow]
  unfold width side at hz
  gcongr

lemma textbook (hc : Correct (Dense.solver a b)) (d : Net) (g : Given d) :
    (execute d a b).calls = d.m+1 ∧
    ∃ v u, (execute d a b).result = .path v u ∧ u = (run d (Dense.solver a b)).arcs ∧
      (graph d).IsCharacteristicVectorOfShortestStPath (fun i => if u.get i then 1 else 0) ∧
      ∃ l, (graph d).IsShortestStPath l ∧ (graph d).pathLength l = (v:ℝ) ∧
        ∀ i, u.get i = true ↔ i ∈ l := by
  have h := hc (query d (blank d))
  cases he : (Dense.solver a b (query d (blank d))).1 with
  | empty =>
    rw [he] at h
    exact False.elim (initial_empty d g.distinct h g.path)
  | unbounded =>
    rw [he] at h
    obtain ⟨c,hc,ht⟩ := (initial_unbounded d g.distinct h).2
    exact False.elim (ht.not_ge (g.nonneg c hc))
  | optimum v =>
    have hv := classified d g.distinct hc
    have heq := (finite_eq d he).1
    rw [Valid,heq] at hv
    exact ⟨hv.2.1,_,_,heq,rfl,characteristic d g hc,hv.2.2⟩

/-- Uniform time and output length on every input. Distinct terminals
suffice for the interpretation of all three tags, including empty LPs. -/
theorem end_to_end : ∃ a b : Phase, ∃ p : Polynomial ℕ, ∀ d : Net,
    (d.s ≠ d.t → Valid d (execute d a b)) ∧
    Report.total d (execute d a b) + Result.size d (execute d a b).result ≤
      p.eval (bits d) := by
  obtain ⟨a,b,p,hc,ht⟩ := Dense.certified
  exact ⟨a,b,totalBound p,fun d => ⟨fun h => classified d h hc,paid ht d⟩⟩

/-- Instantiate the old unconditional arc-vector runner as well. The
numeric parameters are the same for that runner and the tagged one. -/
theorem compiled : ∃ a b : Phase,
    ∃ f : PolynomialTimeMap Net ArcSet bits (fun y => y.1.size+y.1+1),
    ∀ d : Net, f.toFun d = ⟨d.m,(run d (Dense.solver a b)).arcs⟩ ∧
      f.runtime d = (run d (Dense.solver a b)).solver + (run d (Dense.solver a b)).other ∧
      (Given d → (execute d a b).calls = d.m+1 ∧
        ∃ v u, (execute d a b).result = .path v u ∧ f.toFun d = ⟨d.m,u⟩ ∧
          (graph d).IsCharacteristicVectorOfShortestStPath (fun i => if u.get i then 1 else 0)) := by
  obtain ⟨a,b,p,hc,ht⟩ := Dense.certified
  refine ⟨a,b,machine (Dense.routine a b p ht),fun d => ⟨rfl,rfl,fun g => ?_⟩⟩
  obtain ⟨h,v,u,he,rfl,hu,_⟩ := textbook hc d g
  exact ⟨h,v,_,he,rfl,hu⟩

end Path412
