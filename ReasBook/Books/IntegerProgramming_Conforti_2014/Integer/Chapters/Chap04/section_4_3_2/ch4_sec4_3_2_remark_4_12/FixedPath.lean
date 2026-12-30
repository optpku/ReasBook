/-
Authors: Ziyu Wang, Zaiwen Wen
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: TropicalFatFish/ReasBook-integer-programming@d380aaa277a7a97379616d8bd2809e751c1052f4:ReasBook/Books/IntegerProgramming_Conforti_2014/README.md (Confirmed formalization attribution).
Attribution scope: project formalization contributors, confirmed by the submitter on 2026-11-04.
-/

import IntegerProgramming_Conforti_2014.Integer.Chapters.Chap04.section_4_3_2.ch4_sec4_3_2_remark_4_12.DensePath
import IntegerProgramming_Conforti_2014.Integer.Chapters.Chap03.section_3_18.ch3_sec3_18_exercise_3_24.DirectLP

/-! Two existing output interfaces, now without any numerical parameters.
The tagged one uses the general two-phase implementation. The original
textbook arc-vector map shares the dimension dispatch with Exercise 3.24. -/
namespace Path412
open LPCalls

def algorithm (d : Net) := execute d Dense.Fixed.primal Dense.Fixed.recession

theorem algorithm_spec : ∃ p : Polynomial ℕ, ∀ d : Net,
    (d.s ≠ d.t → Valid d (algorithm d)) ∧
    Report.total d (algorithm d) + Result.size d (algorithm d).result ≤ p.eval (bits d) := by
  obtain ⟨p,h⟩ := Dense.Fixed.time
  exact ⟨totalBound p,fun d => ⟨fun hst => classified d hst Dense.Fixed.correct,paid h d⟩⟩

theorem algorithm_path (d : Net) (g : Given d) :
    (algorithm d).calls = d.m+1 ∧
    ∃ v u, (algorithm d).result = .path v u ∧ u = (run d Dense.Fixed.solve).arcs ∧
      (graph d).IsCharacteristicVectorOfShortestStPath (fun i => if u.get i then 1 else 0) ∧
      ∃ l, (graph d).IsShortestStPath l ∧ (graph d).pathLength l = (v:ℝ) ∧
        ∀ i, u.get i = true ↔ i ∈ l :=
  textbook Dense.Fixed.correct d g

def direct (d : Net) := run d Dense.Fixed.direct

theorem direct_spec : ∃ p : Polynomial ℕ, ∀ d : Net, Given d →
    (∃ l, (graph d).IsShortestStPath l ∧ ∀ i, (direct d).arcs.get i = true ↔ i ∈ l) ∧
    (direct d).calls = d.m+1 ∧
    (direct d).solver + (direct d).other ≤ p.eval (bits d) := by
  obtain ⟨p,h⟩ := Dense.Fixed.direct_time
  exact ⟨time p,fun d g => remark_4_12 d g Dense.Fixed.direct_correct h⟩

/-- Both reductions use one closed LP code and the same time polynomial
for that code. The only existential data below are proof bounds. -/
theorem shared : ∃ p : Polynomial ℕ, Timed Dense.Fixed.direct p ∧
    (∀ i : Equal324.Input, ((Equal324.direct i).yes = true ↔ region i.left = region i.right) ∧
      (Equal324.direct i).calls = i.right.m+i.left.m ∧
      (Equal324.direct i).total ≤ (Equal324.time p).eval (Equal324.bits i.left i.right)) ∧
    (∀ d : Net, Given d →
      (graph d).IsCharacteristicVectorOfShortestStPath
        (fun i => if (direct d).arcs.get i then 1 else 0) ∧
      (direct d).solver + (direct d).other ≤ (time p).eval (bits d)) := by
  obtain ⟨p,h⟩ := Dense.Fixed.direct_time
  have hc := Dense.Fixed.direct_correct
  exact ⟨p,h,fun i => Equal324.exercise_3_24 hc h i.left i.right,fun d g =>
    ⟨characteristic d g hc,(remark_4_12 d g hc h).2.2⟩⟩

end Path412
