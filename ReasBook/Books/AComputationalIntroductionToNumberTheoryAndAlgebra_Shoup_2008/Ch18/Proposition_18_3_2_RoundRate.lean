/-
Authors: Yankun Wang
-/

module

public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch18.Proposition_18_3_4

@[expose] public section

open scoped ENNReal

namespace AlgorithmMP

open ANTLocal.Ch18

/-- The expected number of executed rounds, read from the actual process tail. -/
noncomputable def roundRate {F : Type*} [Field F] [Fintype F] [DecidableEq F] {ell : ℕ}
    (s : ℕ → Fin ell → F) : ℝ :=
  (MPProcess.expectedIterations s).toReal

/-- The process survives round `n` exactly on the support states still marked active.
The resulting probabilities have a summable real tail and give the expected number of rounds. -/
theorem roundRate_eq_tsum {F : Type*} [Field F] [Fintype F] [DecidableEq F] {ell : ℕ}
    (s : ℕ → Fin ell → F) (hell : 0 < ell) (hphi : sequenceMinpoly (F := F) s ≠ 0)
    (hfull : LinearIndependent F (fun i : Fin (sequenceMinpoly (F := F) s).natDegree ↦ s i.val)) :
    Summable (fun n ↦ (MPProcess.tailProbability s n).toReal) ∧
      roundRate s = ∑' n, (MPProcess.tailProbability s n).toReal := by
  have h := (MPProcess.mp_tail_and_expectation ell s hell hphi hfull).2.2
  have fin : (∑' n, MPProcess.tailProbability s n) ≠ ⊤ := (lt_of_le_of_lt h (by norm_num)).ne
  exact ⟨ENNReal.summable_toReal fin, ENNReal.tsum_toReal_eq (ENNReal.ne_top_of_tsum_ne_top fin)⟩

/-- A uniform bound on the number of rounds of MP. -/
theorem roundRate_le_three {F : Type*} [Field F] [Fintype F] [DecidableEq F] {ell : ℕ}
    (s : ℕ → Fin ell → F) (hell : 0 < ell) (hphi : sequenceMinpoly (F := F) s ≠ 0)
    (hfull : LinearIndependent F (fun i : Fin (sequenceMinpoly (F := F) s).natDegree ↦ s i.val)) :
    roundRate s ≤ 3 := by
  have h := (MPProcess.mp_tail_and_expectation ell s hell hphi hfull).2.2
  simpa [roundRate] using ENNReal.toReal_mono (b := (3 : ℝ≥0∞)) (by norm_num) h

end AlgorithmMP
