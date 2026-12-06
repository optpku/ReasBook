/-
Authors: Yankun Wang
-/

module

public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch21.Theorem_21_3_2_Runtime
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch21.Theorem_21_3_2_Cost
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.ANTLocal.IntRAM
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch21.AKSMachine.AKSMachine

/-!
# Theorem 21.3.2 (Shoup, Theorem 21.3): Algorithm AKS runs in time `O(len(n)^16.5)`

Shoup, §21.2.1, Theorem 21.3: "Algorithm AKS can be implemented so that its running time is
`O(len(n)^16.5)`", where `len(n) = Nat.size n`. The proof (numbered Theorem 21.3.2 here) substitutes
the step-2 estimate `r = O(len(n)^5)` of Theorem 21.3.1 into the step-5 cost `r^(5/2) · len(n)^4`.

The running-time carrier `AKS.IsAks16Time`, the cost model `AKS.IsAksCostModel` and the explicit
operation count `AKS.aksCostOf` are owned by the directly importable foundation modules
`Ch21.Theorem_21_3_2_Runtime` and `Ch21.Theorem_21_3_2_Cost`; the labeled source-facing entry is
the theorem `AKS.aks_runningTime` below.
-/

public section

namespace AKS

/-- Theorem 21.3.2 (Shoup, Theorem 21.3): Algorithm AKS can be implemented so that its
running time is `O(len(n)^16.5)`.

The implementation is the explicit integer operation count `fun n ↦ AKS.aksCostOf step5 n` of the
procedure `AKS.aks`, where `step5 n r` is the cost of one step-5 congruence test and `len(n)` is
`Nat.size n`. The hypotheses `hstep5` and `hlevel` say that these tests are executed at least twice
and run in linear time in the bit length, uniformly in `r`. The cost is bounded by the source's
step-5 estimate `r^(5/2) · len(n)^4`, with `r = AKS.aksAdmissibleR n`, and Theorem 21.3.1 enters
through `AKS.aksAdmissibleR_isBigO_size_pow_five`. The conclusion is the explicit
`O(len(n)^16.5)` bound, i.e. `AKS.IsAks16Time (fun n ↦ AKS.aksCostOf step5 n)`. -/
theorem aks_runningTime {step5 : ℕ → ℕ → ℕ} (hstep5 : ∀ n r : ℕ, 2 ≤ step5 n r)
    (hlevel : ∃ C : ℝ, ∀ᶠ n : ℕ in Filter.atTop, ∀ r : ℕ,
      (step5 n r : ℝ) ≤ C * (Nat.size n : ℝ)) :
    IsAks16Time fun n ↦ aksCostOf step5 n :=
  by
    exact aksCostOf_isAks16Time hstep5 hlevel

/-- Explicit constant/threshold form of the running-time bound: for the operation count
`AKS.aksCostOf step5` of the implementation of Algorithm AKS, there is a constant `C : ℝ`
such that `aksCostOf step5 n ≤ C · len(n)^(33/2)` for all sufficiently large inputs `n`. -/
theorem aks_runningTime_explicit {step5 : ℕ → ℕ → ℕ}
    (hstep5 : ∀ n r : ℕ, 2 ≤ step5 n r)
    (hlevel : ∃ C : ℝ, ∀ᶠ n : ℕ in Filter.atTop, ∀ r : ℕ,
      (step5 n r : ℝ) ≤ C * (Nat.size n : ℝ)) :
    ∃ C : ℝ, ∀ᶠ n : ℕ in Filter.atTop,
      (aksCostOf step5 n : ℝ) ≤ C * (Nat.size n : ℝ) ^ (33 / 2 : ℝ) :=
  by
    exact (isAks16Time_iff _).mp (aks_runningTime hstep5 hlevel)

/-- Transport of the running-time bound to an implementation-level cost model: if `cost` is a
cost model `AKS.IsAksCostModel step5` of Algorithm AKS, i.e. on `n > 1` it is dominated by a
constant multiple of the explicit count `AKS.aksCostOf step5`, then `cost` also runs in time
`O(len(n)^16.5)` under the same linear-time step-5 hypotheses. -/
theorem aks_runningTime_of_costModel {step5 : ℕ → ℕ → ℕ} {cost : ℕ → ℕ}
    (hstep5 : ∀ n r : ℕ, 2 ≤ step5 n r)
    (hlevel : ∃ C : ℝ, ∀ᶠ n : ℕ in Filter.atTop, ∀ r : ℕ,
      (step5 n r : ℝ) ≤ C * (Nat.size n : ℝ))
    (hmodel : IsAksCostModel step5 cost) : IsAks16Time cost :=
  by
    obtain ⟨C, hC⟩ := hmodel.cost_le
    obtain ⟨D, hD⟩ := aks_runningTime_explicit hstep5 hlevel
    apply (isAks16Time_iff _).2
    refine ⟨max C 0 * D, ?_⟩
    filter_upwards [hD, Filter.eventually_ge_atTop (2 : ℕ)] with n h₁ h₂
    calc
      _ ≤ C * (aksCostOf step5 n : ℝ) := hC n h₂
      _ ≤ max C 0 * (aksCostOf step5 n : ℝ) :=
        mul_le_mul_of_nonneg_right (le_max_left _ _) (Nat.cast_nonneg _)
      _ ≤ max C 0 * (D * (Nat.size n : ℝ)^(33/2:ℝ)) :=
        mul_le_mul_of_nonneg_left h₁ (le_max_right _ _)
      _ = _ := (mul_assoc _ _ _).symm

end AKS

end

public section
namespace AKS
/-- A single finite integer RAM program implements the verdict of Figure 21.1
with the source's bound on actual instruction count. -/
theorem aks_integer_ram_time :
    ∃ (program : ANTLocal.IntRAM.Program) (C K D : ℕ), 0 < C ∧
      ∀ n : ℕ, 1 < n →
        ANTLocal.IntRAM.ComputesWithin program [(n : ℤ)]
          [if aks n then 1 else 0]
          ((C : ℝ) * (Nat.size n : ℝ) ^ (33 / 2 : ℝ)) K D :=
  ⟨IntProgram.aksProgram, IntProgram.aksProgram_time⟩
end AKS
end
