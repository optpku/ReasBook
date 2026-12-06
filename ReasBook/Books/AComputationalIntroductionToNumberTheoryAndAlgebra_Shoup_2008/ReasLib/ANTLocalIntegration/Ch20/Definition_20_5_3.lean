/-
Authors: Yankun Wang
-/

module
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.ANTLocal.CountedRandomFieldRAM
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch20.Definition_20_5_9_OmegaCount
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch20.Exercise_20_5_3

/-! PDF page 553. The irreducible-factor counts and the finite nested sum
are the original data owners. The prefix model gives the random variable
and links its expectation to actual field operations. -/
@[expose] public section
open scoped Classical ENNReal
open Polynomial ANTLocal.Computation

namespace ANTLocal.Ch20.EDFPartitions

/-- The distinct block polynomials belonging to the current bit prefixes. -/
noncomputable def prefixBlocks {F : Type*} [Field F] {r n : ℕ}
    (g : Fin r → F[X]) (a : Prefix r n) : Finset F[X] :=
  Finset.univ.image fun i : Fin r ↦
    ∏ j ∈ Finset.univ.filter (SamePrefix a i), g j

/-- The source's S, truncated to the first n rounds. Stopped paths contribute
no further terms. Every omega(h) counts the actual factors of h. -/
noncomputable def omegaPrefixWork {F : Type*} [Field F] {r n : ℕ}
    (g : Fin r → F[X]) (a : Prefix r n) : ℕ :=
  ∑ t : Fin n, if Active (initialPrefix a t) then
    EdFComplexity.omegaSqSum F (prefixBlocks g (initialPrefix a t)) else 0

theorem omega_work_eq_pair_work {F : Type*} [Field F] {r n : ℕ}
    (g : Fin r → F[X]) (a : Prefix r n)
    (hg : ∀ i, (g i).Monic ∧ Irreducible (g i)) (hDistinct : Function.Injective g) :
    omegaPrefixWork g a = totalWork a := by sorry

end ANTLocal.Ch20.EDFPartitions

namespace EdFComplexity
open ANTLocal.Ch20

/-- A real iteration has budget proportional to k³ len(q) times the sum of
omega(h)². Each equal-degree block has degree k*omega(h). Summing this bound
over the active rounds gives the displayed S-dependent budget. -/
theorem edf_round_omega_budget :
    ∃ (code : FieldRAM.Program) (C : ℕ), 0 < C ∧
      ∀ (F : Type*) [Field F] [Fintype F] [DecidableEq F]
        (w k : ℕ) (H samples : List F[X]),
        0 < w → 0 < k → Fintype.card F = 2^w → H.Nodup → H.Pairwise IsCoprime →
        samples.length = H.length →
        (∀ h ∈ H, h.Monic ∧ Squarefree h ∧ 0 < h.natDegree ∧
          ∀ g : F[X], Irreducible g → g ∣ h → g.natDegree = k) →
        (∀ i : Fin H.length, (samples[i.val]?.getD 0).degree < (H.get i).degree) →
        ∃ (out : FieldRAM.Output F) (result : List F[X]), result.Nodup ∧
          result.toFinset = edfIteration w k H.toFinset (listDraw H samples) ∧
          factorizationOutput out (result.map fun h ↦ (h,1)) ∧
          FieldRAM.ComputesWithWorkspace code
            (polynomialInput [w,k,H.length] (H ++ samples)) out
            (C * k^3 * Nat.size (Fintype.card F) * omegaSqSum F H.toFinset)
            (C * ((H.map Polynomial.natDegree).sum+1)^2) := by sorry

/-- The expected S is quadratic in r. The budget below applies to the real
randomized EDF program with the same expected work, rather than a free cost. -/
theorem edfExpectedOps_isBigO_of_expectedStepBound :
    (∀ r : ℕ, 2 ≤ r → EDFPartitions.expectedWork r ≤ 8*(r : ℝ≥0∞)^2) ∧
    ∃ (code : RandomFieldRAM.Program) (C : ℕ), 0 < C ∧
      ∀ (F : Type*) [Field F] [Fintype F] [DecidableEq F], ringChar F = 2 →
        ∀ (f : F[X]) (k : ℕ), EqualDegreeInput f k → 2 ≤ f.natDegree/k →
          RandomFieldRAM.LasVegasWithin code (polynomialInput [k,Fintype.card F] [f])
            (EqualDegreeOutput f k)
            ((C : ℝ≥0∞)*EDFPartitions.expectedWork (f.natDegree/k)*(k : ℝ≥0∞)^3*
              (Nat.size (Fintype.card F) : ℝ≥0∞)) (C*(f.natDegree+1)^2) :=
  ⟨EDFPartitions.expected_work_quadratic,
    Exercise_20_5_3.field_cost_from_actual_partition_work⟩


/-- The bound includes one unit per random draw. -/
theorem edfExpectedOps_isBigO_of_expectedStepBound_counted :
    (∀ r : ℕ, 2 ≤ r → EDFPartitions.expectedWork r ≤ 8*(r : ℝ≥0∞)^2) ∧
    ∃ (code : RandomFieldRAM.Program) (C : ℕ), 0 < C ∧
      ∀ (F : Type*) [Field F] [Fintype F] [DecidableEq F], ringChar F = 2 →
        ∀ (f : F[X]) (k : ℕ), EqualDegreeInput f k → 2 ≤ f.natDegree/k →
          CountedRandomFieldRAM.LasVegasWithin code (polynomialInput [k,Fintype.card F] [f])
            (EqualDegreeOutput f k)
            ((C : ℝ≥0∞)*EDFPartitions.expectedWork (f.natDegree/k)*(k : ℝ≥0∞)^3*
              (Nat.size (Fintype.card F) : ℝ≥0∞)) (C*(f.natDegree+1)^2):= by sorry
end EdFComplexity
