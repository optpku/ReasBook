/-
Authors: Ziyu Wang, Zaiwen Wen
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: TropicalFatFish/ReasBook-integer-programming@d380aaa277a7a97379616d8bd2809e751c1052f4:ReasBook/Books/IntegerProgramming_Conforti_2014/README.md (Confirmed formalization attribution).
Attribution scope: project formalization contributors, confirmed by the submitter on 2026-11-04.
-/

import IntegerProgramming_Conforti_2014.Integer.Chapters.Chap02.section_2_14.ch2_sec2_14_proposition_2_23

theorem exercise_2_14 {V : Type*} (G : SimpleGraph V) :
    G.IsBipartite ↔ ¬ ∃ v : V, ∃ p : G.Walk v v, p.IsCycle ∧ Odd p.length := by
  rw [G.isBipartite_iff_no_odd_cycle]
  simp
