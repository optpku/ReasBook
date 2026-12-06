/-
Authors: Yankun Wang
-/

module
import Mathlib.Data.Nat.Size
import Mathlib.Topology.Algebra.InfiniteSum.ENNReal
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.ReasLib.ANTLocalIntegration.Ch20.Theorem_20_5_2
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch20.Remark_20_5_5
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.ANTLocal.CountedRandomFieldRAM
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch20.Definition_20_5_2
@[expose] public section
open Polynomial ANTLocal.Computation
namespace ANTLocal.Ch20.Proposition_20_5_6




end ANTLocal.Ch20.Proposition_20_5_6

@[expose] public section
open scoped ENNReal
open ANTLocal.Computation

namespace ANTLocal.Ch20.Proposition_20_5_6

private theorem weighted_indicator_sum (n : ℕ) (w : ℝ≥0∞) :
    (∑' t : ℕ, if t<n then w else 0) = w*(n:ℝ≥0∞) := by
  calc
    _ = ∑ t ∈ Finset.range n, if t<n then w else 0 := by
      apply tsum_eq_sum
      intro t ht
      have h : ¬t<n := fun p => ht (Finset.mem_range.mpr p)
      simp [h]
    _ = _ := by
      rw [Finset.sum_congr rfl (fun i hi => if_pos (Finset.mem_range.mp hi))]
      simp [mul_comm]

private theorem weighted_round_bound {S : Type*} (w : S → ℝ≥0∞) (round : S → ℕ) (r : ℕ)
    (tail : ∀ t : ℕ,
      (∑' s, if t<round s then w s else 0) ≤ min 1 ((r:ℝ≥0∞)^2*(1/2:ℝ≥0∞)^t)) :
    (∑' s, w s*(round s:ℝ≥0∞)) ≤ ((2*Nat.size r+2:ℕ):ℝ≥0∞) := by
  calc
    _ = ∑' s, ∑' t : ℕ, if t<round s then w s else 0 := by
      exact tsum_congr fun s => (weighted_indicator_sum _ _).symm
    _ = ∑' t : ℕ, ∑' s, if t<round s then w s else 0 := ENNReal.tsum_comm
    _ ≤ ∑' t : ℕ, min 1 ((r:ℝ≥0∞)^2*(1/2:ℝ≥0∞)^t) := ENNReal.tsum_le_tsum tail
    _ ≤ _ := ANTLocal.Ch20.EqualDegreeOutput.capped_geometric_tsum_le r

private theorem cost_of_round_bound {S : Type*} (w : S → ℝ≥0∞) (charge round : S → ℕ)
    (r B : ℕ) (caps : ∀ s, w s≠0 → charge s ≤ B*round s)
    (tail : ∀ t : ℕ,
      (∑' s, if t<round s then w s else 0) ≤ min 1 ((r:ℝ≥0∞)^2*(1/2:ℝ≥0∞)^t)) :
    (∑' s, w s*(charge s:ℝ≥0∞)) ≤ (B:ℝ≥0∞)*((2*Nat.size r+2:ℕ):ℝ≥0∞) := by
  calc
    _ ≤ ∑' s, (B:ℝ≥0∞)*(w s*(round s:ℝ≥0∞)) := by
      apply ENNReal.tsum_le_tsum
      intro s
      by_cases h : w s=0
      · simp [h]
      · have b : (charge s:ℝ≥0∞) ≤ (B:ℝ≥0∞)*(round s:ℝ≥0∞) := by
          exact_mod_cast caps s h
        calc
          _ ≤ w s*((B:ℝ≥0∞)*(round s:ℝ≥0∞)) := mul_le_mul_right b _
          _ = _ := by ac_rfl
    _ = _ * (∑' s, w s*(round s:ℝ≥0∞)) := ENNReal.tsum_mul_left
    _ ≤ _ := mul_le_mul_right (weighted_round_bound w round r tail) _

/-- Transfers a uniform round cap and the geometric survival bound at
every finite prefix to the actual arithmetic expectation of the program. -/
theorem expected_field_ops_from_rounds {F : Type*} [Field F] [Fintype F]
    (code : RandomFieldRAM.Program) (input : FieldRAM.Input F) (r B : ℕ)
    (round : ℕ → FieldRAM.State F → ℕ)
    (caps : ∀ fuel s, s ∈ (RandomFieldRAM.run code input fuel).support →
      s.fieldOps ≤ B*round fuel s)
    (tail : ∀ fuel t : ℕ,
      (∑' s, if t<round fuel s then RandomFieldRAM.run code input fuel s else 0) ≤
        min 1 ((r:ℝ≥0∞)^2*(1/2:ℝ≥0∞)^t)) :
    RandomFieldRAM.expectedFieldOps code input ≤
      (B:ℝ≥0∞)*((2*Nat.size r+2:ℕ):ℝ≥0∞) := by
  apply iSup_le
  intro fuel
  exact cost_of_round_bound (RandomFieldRAM.run code input fuel) (·.fieldOps) (round fuel)
    r B (fun s h => caps fuel s h) (tail fuel)

/-- The same finite-prefix argument applies to the actual charged sum
when field draws also incur one operation each. -/
theorem expected_counted_ops_from_rounds {F : Type*} [Field F] [Fintype F]
    (code : RandomFieldRAM.Program) (input : FieldRAM.Input F) (r B : ℕ)
    (round : ℕ → FieldRAM.State F × ℕ → ℕ)
    (caps : ∀ fuel s, s ∈ (ANTLocal.Ch19.countedRandomRun code input fuel).support →
      ANTLocal.Ch19.totalFieldOperations s ≤ B*round fuel s)
    (tail : ∀ fuel t : ℕ,
      (∑' s, if t<round fuel s then ANTLocal.Ch19.countedRandomRun code input fuel s else 0) ≤
        min 1 ((r:ℝ≥0∞)^2*(1/2:ℝ≥0∞)^t)) :
    CountedRandomFieldRAM.expectedOperations code input ≤
      (B:ℝ≥0∞)*((2*Nat.size r+2:ℕ):ℝ≥0∞) := by
  apply iSup_le
  intro fuel
  exact cost_of_round_bound (ANTLocal.Ch19.countedRandomRun code input fuel)
    ANTLocal.Ch19.totalFieldOperations (round fuel) r B
    (fun s h => caps fuel s h) (tail fuel)

end ANTLocal.Ch20.Proposition_20_5_6
end

@[expose] public section
open Polynomial ANTLocal.Computation
open scoped ENNReal

universe u

namespace ANTLocal.Ch20.Proposition_20_5_6

private theorem cost_le_logarithmic_cost {F : Type*} [Field F] [Fintype F]
    (f : F[X]) (k C : ℕ) (hf : EqualDegreeInput f k) :
    (C : ℝ≥0∞) * k * f.natDegree ^ 2 * Nat.size (Fintype.card F) ≤
      (C : ℝ≥0∞) * Nat.size (f.natDegree / k) * k * f.natDegree ^ 2 * Nat.size (Fintype.card F) := by
  rcases hf with ⟨hm, hs, hp, hk, each⟩
  have factors := ANTLocal.Ch20.EqualDegreeOutput.equalDegree_factorCount_pos f k hm hs hp hk each
  have hsize : 1 ≤ Nat.size (f.natDegree / k) := Nat.size_pos.mpr factors
  have hm : (1 : ℝ≥0∞) ≤ Nat.size (f.natDegree / k) := by exact_mod_cast hsize
  calc
    _ = (C : ℝ≥0∞) * 1 * k * f.natDegree ^ 2 * Nat.size (Fintype.card F) := by rw [mul_one]
    _ ≤ _ := by gcongr

/-- Any actual EDF execution satisfying the tighter field - arithmetic bound
also satisfies the logarithmic iteration estimate, with the same space bound. -/
theorem logarithmic_cost_of_edf {F : Type*} [Field F] [Fintype F]
    (code : RandomFieldRAM.Program) (f : F[X]) (k C : ℕ) (hf : EqualDegreeInput f k)
    (run : RandomFieldRAM.LasVegasWithin code (polynomialInput [k, Fintype.card F] [f])
      (EqualDegreeOutput f k) (C * k * f.natDegree ^ 2 * Nat.size (Fintype.card F))
      (C * (f.natDegree + 1) ^ 2)) :
    RandomFieldRAM.LasVegasWithin code (polynomialInput [k, Fintype.card F] [f])
      (EqualDegreeOutput f k)
      (C * Nat.size (f.natDegree / k) * k * f.natDegree ^ 2 * Nat.size (Fintype.card F))
      (C * (f.natDegree + 1) ^ 2) := by
  obtain ⟨done, output, cost, space⟩ := run
  exact ⟨done, output, cost.trans (cost_le_logarithmic_cost f k C hf), space⟩

/-- The same implication preserves the counted charge for uniform draws. -/
theorem logarithmic_counted_cost_of_edf {F : Type*} [Field F] [Fintype F]
    (code : RandomFieldRAM.Program) (f : F[X]) (k C : ℕ) (hf : EqualDegreeInput f k)
    (run : CountedRandomFieldRAM.LasVegasWithin code (polynomialInput [k, Fintype.card F] [f])
      (EqualDegreeOutput f k) (C * k * f.natDegree ^ 2 * Nat.size (Fintype.card F))
      (C * (f.natDegree + 1) ^ 2)) :
    CountedRandomFieldRAM.LasVegasWithin code (polynomialInput [k, Fintype.card F] [f])
      (EqualDegreeOutput f k)
      (C * Nat.size (f.natDegree / k) * k * f.natDegree ^ 2 * Nat.size (Fintype.card F))
      (C * (f.natDegree + 1) ^ 2) :=
  ⟨logarithmic_cost_of_edf code f k C hf run.1,
    run.2.trans (cost_le_logarithmic_cost f k C hf)⟩

/-- Uses the certified stronger EDF property directly, without invoking
`Theorem_20_5_2.equal_degree_factorization_char_two`. -/
theorem logarithmic_iteration_factor_cost_of_certified_strong
    (certified :
      ∃ (code : RandomFieldRAM.Program) (C : ℕ), 0 < C ∧
        ∀ (F : Type u) [Field F] [Fintype F],
          ringChar F = 2 →
        ∀ (f : F[X]) (k : ℕ), f.Monic → Squarefree f → 0 < f.natDegree →
          0 < k →
          (∀ r : F[X], Irreducible r → r ∣ f → r.natDegree = k) →
          RandomFieldRAM.LasVegasWithin code
            (polynomialInput [k, Fintype.card F] [f])
            (fun out ↦ ∃ factors : List (F[X] × ℕ),
              ANTLocal.Ch20.factorizationOutput out factors ∧
              (∀ z ∈ factors,
                z.1.Monic ∧ Irreducible z.1 ∧ z.1.natDegree = k ∧ z.2 = 1) ∧
              factors.Pairwise (fun a b ↦ a.1 ≠ b.1) ∧
              (factors.map Prod.fst).prod = f)
            (C * k * f.natDegree ^ 2 * Nat.size (Fintype.card F))
            (C * (f.natDegree + 1) ^ 2)) :
    ∃ (code : RandomFieldRAM.Program) (C : ℕ), 0 < C ∧
      ∀ (F : Type u) [Field F] [Fintype F] [DecidableEq F], ringChar F = 2 →
        ∀ (f : F[X]) (k : ℕ), EqualDegreeInput f k →
          RandomFieldRAM.LasVegasWithin code
            (polynomialInput [k, Fintype.card F] [f])
            (EqualDegreeOutput f k)
            (C * Nat.size (f.natDegree / k) * k * f.natDegree ^ 2 *
              Nat.size (Fintype.card F))
            (C * (f.natDegree + 1) ^ 2) := by
  obtain ⟨code, C, hC, hEDF⟩ := certified
  refine ⟨code, C, hC, ?_⟩
  intro F _ _ _ hchar f k hi
  rcases hi with ⟨hm, hs, hn, hk, degree⟩
  exact logarithmic_cost_of_edf code f k C ⟨hm, hs, hn, hk, degree⟩
    (hEDF F hchar f k hm hs hn hk degree)


/-- Counted version, again taking the stronger certified tape as an explicit
hypothesis. The one-operation charge per random draw is already included in
the hypothesis and conclusion. -/
theorem logarithmic_iteration_factor_cost_counted_of_certified_strong
    (certified :
      ∃ (code : RandomFieldRAM.Program) (C : ℕ), 0 < C ∧
        ∀ (F : Type u) [Field F] [Fintype F],
          ringChar F = 2 →
        ∀ (f : F[X]) (k : ℕ), f.Monic → Squarefree f → 0 < f.natDegree →
          0 < k →
          (∀ r : F[X], Irreducible r → r ∣ f → r.natDegree = k) →
          CountedRandomFieldRAM.LasVegasWithin code
            (polynomialInput [k, Fintype.card F] [f])
            (fun out ↦ ∃ factors : List (F[X] × ℕ),
              ANTLocal.Ch20.factorizationOutput out factors ∧
              (∀ z ∈ factors,
                z.1.Monic ∧ Irreducible z.1 ∧ z.1.natDegree = k ∧ z.2 = 1) ∧
              factors.Pairwise (fun a b ↦ a.1 ≠ b.1) ∧
              (factors.map Prod.fst).prod = f)
            (C * k * f.natDegree ^ 2 * Nat.size (Fintype.card F))
            (C * (f.natDegree + 1) ^ 2)) :
    ∃ (code : RandomFieldRAM.Program) (C : ℕ), 0 < C ∧
      ∀ (F : Type u) [Field F] [Fintype F] [DecidableEq F], ringChar F = 2 →
        ∀ (f : F[X]) (k : ℕ), EqualDegreeInput f k →
          CountedRandomFieldRAM.LasVegasWithin code
            (polynomialInput [k, Fintype.card F] [f])
            (EqualDegreeOutput f k)
            (C * Nat.size (f.natDegree / k) * k * f.natDegree ^ 2 *
              Nat.size (Fintype.card F))
            (C * (f.natDegree + 1) ^ 2) := by
  obtain ⟨code, C, hC, hEDF⟩ := certified
  refine ⟨code, C, hC, ?_⟩
  intro F _ _ _ hchar f k hi
  rcases hi with ⟨hm, hs, hn, hk, degree⟩
  exact logarithmic_counted_cost_of_edf code f k C ⟨hm, hs, hn, hk, degree⟩
    (hEDF F hchar f k hm hs hn hk degree)

end ANTLocal.Ch20.Proposition_20_5_6
end

@[expose] public section
open Polynomial ANTLocal.Computation

namespace ANTLocal.Ch20.Proposition_20_5_6

theorem logarithmic_iteration_factor_cost :
    ∃ (code : RandomFieldRAM.Program) (C : ℕ), 0 < C ∧
      ∀ (F : Type*) [Field F] [Fintype F] [DecidableEq F], ringChar F=2 →
        ∀ (f : F[X]) (k : ℕ), EqualDegreeInput f k →
          RandomFieldRAM.LasVegasWithin code (polynomialInput [k,Fintype.card F] [f])
            (EqualDegreeOutput f k)
            (C*Nat.size (f.natDegree/k)*k*f.natDegree^2*Nat.size (Fintype.card F))
            (C*(f.natDegree+1)^2) :=
  logarithmic_iteration_factor_cost_of_certified_strong ANTLocal.Ch20.Theorem_20_5_2.equal_degree_factorization_char_two

/-- Includes the source charge of one field operation per random draw. -/
theorem logarithmic_iteration_factor_cost_counted :
    ∃ (code : RandomFieldRAM.Program) (C : ℕ), 0 < C ∧
      ∀ (F : Type*) [Field F] [Fintype F] [DecidableEq F], ringChar F=2 →
        ∀ (f : F[X]) (k : ℕ), EqualDegreeInput f k →
          CountedRandomFieldRAM.LasVegasWithin code (polynomialInput [k,Fintype.card F] [f])
            (EqualDegreeOutput f k)
            (C*Nat.size (f.natDegree/k)*k*f.natDegree^2*Nat.size (Fintype.card F))
            (C*(f.natDegree+1)^2) :=
  logarithmic_iteration_factor_cost_counted_of_certified_strong ANTLocal.Ch20.Theorem_20_5_2.equal_degree_factorization_char_two_counted

end ANTLocal.Ch20.Proposition_20_5_6
end
