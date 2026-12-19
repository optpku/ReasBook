/-
Authors: Yankun Wang
-/

import ErdosStrausCongruences_Lopez_2024.ESExperiment.Statements
import Mathlib.Tactic.NormNum

namespace ESExperiment

/-- A composite square has this primitive Type A triple. -/
theorem source_counterexample_typeA_thirtySix : TypeAWith 36 1 10 99 := by
  norm_num [TypeAWith]

theorem source_counterexample_solution_thirtySix : Solution 36 10 99 990 := by
  norm_num [Solution]

/-- Inheritance by a proper scalar would divide both 10 and 99, hence divide 1. -/
theorem source_counterexample_not_inherited : ¬ InheritedSolution 36 10 99 990 := by
  rintro ⟨a,m,X,Y,Z,hm,ha,hp,hs,hx,hy,hz⟩
  have hm10 : m ∣ 10 := ⟨X,hx⟩
  have hm99 : m ∣ 99 := ⟨Y,hy⟩
  have hmg : m ∣ Nat.gcd 10 99 := Nat.dvd_gcd hm10 hm99
  have hg : Nat.gcd 10 99 = 1 := by decide
  have hm1 : m ∣ 1 := by rwa [hg] at hmg
  have hmeq : m=1 := Nat.eq_one_of_dvd_one hm1
  omega

/-- This refutes the inherited-from-a-divisor tail of JSON item21. It does not
refute its separate preceding assertion about Type I/II square obstructions. -/
theorem source_item21_false : ¬ Items.item21 := by
  intro h
  have hc := h.2 6 1 10 99 (by decide) source_counterexample_typeA_thirtySix
  change InheritedSolution 36 10 99 990 at hc
  exact source_counterexample_not_inherited hc

end ESExperiment
