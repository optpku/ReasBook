/-
Authors: Ziyu Wang, Zaiwen Wen
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: TropicalFatFish/ReasBook-integer-programming@d380aaa277a7a97379616d8bd2809e751c1052f4:ReasBook/Books/IntegerProgramming_Conforti_2014/README.md (Confirmed formalization attribution).
Attribution scope: project formalization contributors, confirmed by the submitter on 2026-11-04.
-/

import Mathlib.Tactic.Recall
import IntegerProgramming_Conforti_2014.Integer.Chapters.Chap10.section_10_4.ch10_sec10_4_1_proposition_10_12

/- Exercise 10.20 asks for Proposition 10.12. Part (ii) fails at degree t+1.
These theorems give the two valid bounds and the obstruction at the endpoint. -/
namespace Exercise1020
open SheraliAdams
open scoped SheraliAdamsNotation
variable {n t : ℕ} {P : System n} {y : Moment n}

theorem bounds (hy : y ∈ R_{t}(P)) {I J : Finset (Fin n)}
    (hs : J ⊆ I) (hc : I.card ≤ t+1) : 0 ≤ y I ∧ y I ≤ y J ∧ y J ≤ 1 :=
  proposition_10_12_i hy hs hc

theorem vanishing (hy : y ∈ R_{t}(P)) {I : Finset (Fin n)} (hc : I.card ≤ t)
    (hf : {x ∈ P.points | ∀ i ∈ I, x i = 1} = ∅) : y I = 0 :=
  sherali_adams_coordinate_eq_zero_of_empty_all_one_face hy hc hf

theorem failure_at_next_degree :
    ¬ (∀ y ∈ R_{1}(Counterexample.poly), ∀ I : Finset (Fin 2), I.card ≤ 1+1 →
      {x ∈ Counterexample.poly.points | ∀ i ∈ I, x i = 1} = ∅ → y I = 0) :=
  Counterexample.refute_printed_bound
end Exercise1020
