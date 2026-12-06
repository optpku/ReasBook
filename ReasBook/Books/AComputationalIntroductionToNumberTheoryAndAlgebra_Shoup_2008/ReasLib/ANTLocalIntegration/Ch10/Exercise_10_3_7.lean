/-
Authors: Yankun Wang
-/

module
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.ANTLocal.PrimeGeneration
@[expose] public section
namespace ANT.Ch10
open ANTLocal.PrimeGeneration ANTLocal.RandomPrime
open scoped ENNReal
/-- SourceExercise10.11. A sufficient explicit relative size is m≥q^3, together
with an absolute lower threshold. Conjecture5.22 is an explicit assumption.
Candidates are uniform in the progression and screened to s=len(m). -/
theorem random_prime_in_progression (hGRH : ProgressionConjecture) :
    ∃ P : ANTLocal.RandomIntRAM.Program, ∃ C d M : ℕ, ∃ A : ℝ, 0 < A ∧
      ∀ q m k : ℕ, q.Prime → M ≤ m → q^3 ≤ m → 1 ≤ k →
      let ell : ℝ := ANTLocal.IntRAM.bitLength m
      let lenell : ℝ := ANTLocal.IntRAM.bitLength (ANTLocal.IntRAM.bitLength m)
      ANTLocal.RandomIntRAM.ExpectedWithin P [(q:ℤ),(m:ℤ),(k:ℤ)]
        (fun out => ∃ n : ℕ, n ∈ progressionWindow q m ∧ out = [(n:ℤ)])
        (ENNReal.ofReal (A*(ell^4/lenell+(k:ℝ)*ell^3))) C d ∧
      HasOutputLaw P [(q:ℤ),(m:ℤ),(k:ℤ)] (progressionMass q m k) ∧
      (∑ n ∈ (progressionWindow q m).filter (fun n => ¬ n.Prime),
        progressionMass q m k n) ≤ A*(4:ℝ)^(-(k:ℤ))*ell ∧
      (∀ p r : ℕ, p ∈ progressionWindow q m → r ∈ progressionWindow q m →
        p.Prime → r.Prime → progressionMass q m k p = progressionMass q m k r) := by sorry
end ANT.Ch10
