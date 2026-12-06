/-
Authors: Yankun Wang
-/

module
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch9.Proposition_9_10_4
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch9.Proposition_9_10_6
@[expose] public section
namespace AntStatements.Ch9
/-- The RS filtering/threshold iteration and its faithful actual machine realization. -/
alias rfn_source_first_iteration := rfn_first_iteration_actual_time
/-- Repeat the genuine iterations and output the prime subsequence with multiplicity. -/
alias rfn_source_algorithm := rfn_actual_expected_runtime
end AntStatements.Ch9

public section
namespace AntStatements.Ch9
/-- The product loop stops immediately when the partial product exceeds m. -/
def sourceCutoffFrom (m : ℕ) : ℕ → List ℕ → ℕ
  | acc, [] => acc
  | acc, p :: ps => if m < acc then acc else sourceCutoffFrom m (acc * p) ps

def sourceCutoffProduct (m : ℕ) (ps : List ℕ) : ℕ := sourceCutoffFrom m 1 ps

/-- This is a genuine early-stopping implementation, so its time is independent of an unread tail. -/
theorem cutoff_product_actual_quadratic_program :
    ∃ program : ANTLocal.IntRAM.Program, ∃ C d K : ℕ, 0 < C ∧ 0 < K ∧
      ∀ (m : ℕ), 0 < m → ∀ ps : List ℕ, (∀ p ∈ ps, 2 ≤ p ∧ p ≤ m) →
      ANTLocal.IntRAM.ComputesWithin program ([(m : ℤ)] ++ ps.map Int.ofNat)
        [(sourceCutoffProduct m ps : ℤ)] (K * (m.size + 1)^2) C d := by sorry

/-- Prime filtering preserves exactly the source multiplicity of every prime. -/
theorem rfn_prime_filter_multiplicity {m : ℕ} (ns : SourceRSPath m) (p : ℕ) (hp : p.Prime) :
    (sourceRFNFactors ns).count p = ns.val.count p := by sorry
end AntStatements.Ch9
