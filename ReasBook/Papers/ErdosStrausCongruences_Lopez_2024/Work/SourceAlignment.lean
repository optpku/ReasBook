/-
Authors: Yankun Wang
-/

import ErdosStrausCongruences_Lopez_2024.ESExperiment.Statements
import ErdosStrausCongruences_Lopez_2024.Work.PrimeClassification
import ErdosStrausCongruences_Lopez_2024.Work.TypeIIEgyptian

/-!
Source-facing supplementary clauses for the semantic alignment pass.
Only paper assertions with actual local proofs are exported here.
The empirical assertions in entries 15, 28, 29 and 30 are not postulated.
-/
namespace ESExperiment

/-- In the paper's increasing-order convention, 2 has the unique ES triple
(1,2,2). The ordering is essential for literal uniqueness. -/
theorem ordered_solution_two_unique {x y z : ℕ}
    (h : OrderedSolution 2 x y z) : x = 1 ∧ y = 2 ∧ z = 2 := by
  obtain ⟨hs, hxy, hyz⟩ := h
  have hlt : x < 2 := ordered_solution_first_lt hs hxy (hxy.trans hyz)
  obtain ⟨_, hx, hy, hz, he⟩ := hs
  have hx1 : x = 1 := by omega
  subst x
  have heq : y * z = y + z := by nlinarith only [he]
  have hm : y * z ≤ 2 * z := by omega
  have hy2 : y ≤ 2 := Nat.le_of_mul_le_mul_right hm hz
  have hy1 : y ≠ 1 := by
    intro h
    rw [h, Nat.one_mul] at heq
    omega
  have hyeq : y = 2 := by omega
  subst y
  exact ⟨rfl, rfl, by omega⟩

theorem ordered_solution_two_exists : OrderedSolution 2 1 2 2 := by
  norm_num [OrderedSolution, Solution]

/-- The text's existence of values with no Type II solution, using its
own concrete composite example 6 rather than a new unsupported assertion. -/
theorem exists_number_without_typeII :
    ∃ n : ℕ, 2 ≤ n ∧ ¬ HasTypeII n :=
  ⟨6, by decide, not_hasTypeII_six⟩

/-- Entry 20's precise local assertion: one explicit Type B solution of 6
is not Type II. This does not replace that source sentence by a stronger
global nonexistence assertion. -/
theorem source_six_non_typeII_B_witness :
    0 < (2 : ℕ) ∧ 0 < (1 : ℕ) ∧ 0 < (1 : ℕ) ∧
      4 * (2 * (1 * 1)) = 6 + 1 + 1 ∧
      Solution 6 2 12 12 ∧ ¬ TypeII 6 2 12 12 := by
  refine ⟨by decide, by decide, by decide, by decide, ?_, ?_⟩
  · norm_num [Solution]
  · intro h
    have hx := h.2.2.2
    exact (by decide : Nat.gcd 6 2 ≠ 1) hx

/-- The universally quantified Type B classification intended by entry 20. -/
theorem every_prime_typeB_witness_is_typeII {p d u v : ℕ}
    (hp : Nat.Prime p) (hd : 0 < d) (hu : 0 < u) (hv : 0 < v)
    (he : 4 * (d * (u * v)) = p + u + v) :
    TypeII p (d * u * v) (d * u * p) (d * v * p) :=
  prime_typeBWith_typeII hp hd hu hv he

/-- Source entry 13 explicitly recalls the unscaled prime solution's type. -/
theorem unscaled_prime_typeA_is_typeII {p d u v : ℕ}
    (hp : Nat.Prime p) (h : TypeAWith p d u v) (huv : u ≤ v) :
    TypeII p (d * u) (d * v) (d * u * v) :=
  prime_sorted_typeAWith_typeII hp h huv

end ESExperiment
