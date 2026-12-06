/-
Authors: Yankun Wang
-/

module

public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch18.Proposition_18_3_2_RoundRate
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.ReasLib.ANTLocalIntegration.Ch18.MPReachable
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch18.Theorem_18_3_3
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch18.Theorem_18_3_3_AlgorithmMP
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.ANTLocal.FieldRAM

/-!
# Algorithm MP: correctness and operation counts

The round projects the first `2M` vectors, computes the scalar recurrence,
updates the monic lcm, and tests the first vector combination. A stopped state
contains the minimal polynomial. The expected number of actual rounds is at
most three, and the per-round and total expected field-operation bounds are
`O(M * ell)`.
-/

@[expose] public section

open ANTLocal.Computation Polynomial

namespace GeneratingPolynomial

/-- The abstract halt test of MP identifies the unique monic minimal polynomial. -/
theorem algMP_correct_at_halt {F V : Type*} [Field F] [AddCommGroup V] [Module F V]
    [FiniteDimensional F V] {Ψ : ℕ → V} {φ g : F[X]}
    (hmin : IsMinimalPolynomial Ψ φ) (hgmonic : g.Monic)
    (hgen : IsGeneratingPolynomialOfSequence Ψ g) (hdvd : g ∣ φ) :
    g = φ := by
  exact eq_of_monic_dvd_of_isGenerating hmin hgmonic hgen hdvd

end GeneratingPolynomial

namespace ANTLocal.Ch18

/-- The deterministic update after a coordinate projection has been drawn. -/
noncomputable def mpProjectedRound {F : Type*} [Field F] [DecidableEq F] {ell : ℕ}
    (s : ℕ → Fin ell → F) (g : F[X]) (π : Fin ell → F) : MPProcess.State F :=
  let projected := sequenceMinpoly (F := F) (fun n ↦ ∑ j, π j * s n j)
  let updated := normalizedLCM g projected
  ⟨updated, decide (MPProcess.firstCombination s updated = 0)⟩

/-- An actual active process step applies the deterministic update to a fresh uniform projection. -/
theorem mp_active_round_law {F : Type*} [Field F] [Fintype F] [DecidableEq F] {ell : ℕ}
    (s : ℕ → Fin ell → F) (g : F[X]) :
    MPProcess.step s ⟨g, false⟩ =
      (PMF.uniformOfFintype (Fin ell → F)).map (mpProjectedRound s g) := by
  classical
  rw [MPProcess.step]
  simp only [Bool.false_eq_true, ↓reduceIte]
  rfl

/-- Every stopped state reachable by the actual process outputs the minimal polynomial. -/
theorem mp_halt_output_correct {F : Type*} [Field F] [Fintype F] [DecidableEq F] {ell : ℕ}
    (s : ℕ → Fin ell → F) (hell : 0 < ell) (hphi : sequenceMinpoly (F := F) s ≠ 0)
    (hfull : LinearIndependent F (fun i : Fin (sequenceMinpoly (F := F) s).natDegree ↦ s i.val))
    (n : ℕ) (state : MPProcess.State F) (hstate : state ∈ (MPProcess.run s n).support)
    (hstopped : state.stopped = true) : state.polynomial = sequenceMinpoly (F := F) s :=
  MPProcess.reachable_halt_correct s hphi hfull n state hstate hstopped

/-- A finite field program implements the whole round after receiving the projection vector.
The updated polynomial and the halt flag are the outputs of that run. -/
theorem algMP_roundCost_bigO {F : Type*} [Field F] [Fintype F] [DecidableEq F] :
    ∃ (code : FieldRAM.Program) (C : ℕ), 0 < C ∧
      ∀ (ell M : ℕ) (s : ℕ → Fin ell → F) (g : F[X]) (π : Fin ell → F),
        0 < ell → 0 < M → M ≤ ell → sequenceMinpoly (F := F) s ≠ 0 →
        (sequenceMinpoly (F := F) s).natDegree ≤ M →
        LinearIndependent F (fun i : Fin (sequenceMinpoly (F := F) s).natDegree ↦ s i.val) →
        g.Monic → g ∣ sequenceMinpoly (F := F) s →
        let round := mpProjectedRound s g π
        FieldRAM.ComputesWithin code
          ⟨[ell, M, g.natDegree],
            (List.ofFn fun i : Fin (2 * M) ↦ List.ofFn (s i.val)).flatten ++
              List.ofFn π ++ polynomialCoefficients g⟩
          ⟨[if round.stopped then 1 else 0], polynomialCoefficients round.polynomial⟩
          (C * M * ell) (C * M * ell) := by sorry

alias algMP_expectedRounds_bigO := AlgorithmMP.roundRate_le_three
alias algMP_totalExpectedCost_bigO := minpoly_expected_linear_input_cost

end ANTLocal.Ch18
