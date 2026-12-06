/-
Authors: Yankun Wang
-/

module
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.ReasLib.ANTLocalIntegration.Ch15.SEDLContractCost
import Mathlib.Tactic

/-! Eventual outcome probabilities of the actual finite RAM runs.
Disjoint tagged outputs can be added before or after taking the fuel supremum. -/
@[expose] public section
noncomputable section
open scoped ENNReal
namespace ANTLocal.Ch15.SEDLOutcomeLaw
open ANTLocal.IntRAM ANTLocal.RandomIntRAM ANTLocal.SmoothRelations
attribute [local instance] Classical.propDecidable

private def accepts (s : RandomIntRAM.State) (spec : List ℤ → Prop) : Prop :=
  s.status = .done ∧ ∃ o, outputMatches s.core.memory o ∧ spec o

private def massAt (code : RandomIntRAM.Program) (xs : List ℤ) (spec : List ℤ → Prop)
    (fuel : ℕ) : ℝ≥0∞ :=
  ∑' s, if accepts s spec then run code noOracles xs fuel s else 0

private theorem increasing (code : RandomIntRAM.Program) (xs : List ℤ) (spec : List ℤ → Prop) :
    Monotone (massAt code xs spec) := by
  apply monotone_nat_of_le_succ
  intro n
  apply ENNReal.tsum_le_tsum
  intro s
  by_cases h : accepts s spec
  · rw [if_pos h, if_pos h, RandomIntRAM.run, PMF.bind_apply]
    have stay : step code noOracles s = PMF.pure s := by
      simp [RandomIntRAM.step, h.1]
    have le := ENNReal.le_tsum (f := fun t : RandomIntRAM.State =>
      run code noOracles xs n t * step code noOracles t s) s
    simpa [stay, PMF.pure_apply] using le
  · simp [h]

private theorem unique_header {m : Memory} {a b : List ℤ}
    (ha : outputMatches m a) (hb : outputMatches m b) : a.length = b.length := by
  have x := ha 0 (by simp [serialize])
  have y := hb 0 (by simp [serialize])
  simpa [serialize] using (x.symm.trans y : (serialize a).getD 0 0 = (serialize b).getD 0 0)

theorem add_of_incompatible (code : RandomIntRAM.Program) (xs : List ℤ)
    (A B : List ℤ → Prop)
    (separate : ∀ a b, A a → B b → a.length ≠ b.length) :
    outcomeProbability code noOracles xs (fun o => A o ∨ B o) =
      outcomeProbability code noOracles xs A + outcomeProbability code noOracles xs B := by
  have asSup (Q : List ℤ → Prop) : outcomeProbability code noOracles xs Q =
      ⨆ n, massAt code xs Q n := by
    unfold outcomeProbability massAt accepts
    congr 1
    funext n
    apply tsum_congr
    intro s
    split_ifs <;> rfl
  simp only [asSup]
  rw [ENNReal.iSup_add_iSup_of_monotone (increasing code xs A) (increasing code xs B)]
  congr 1
  funext n
  unfold massAt
  rw [← ENNReal.tsum_add]
  apply tsum_congr
  intro s
  have union : accepts s (fun o => A o ∨ B o) ↔ accepts s A ∨ accepts s B := by
    unfold accepts
    aesop
  have disj : ¬ (accepts s A ∧ accepts s B) := by
    rintro ⟨⟨_, a, ha, hA⟩, _, b, hb, hB⟩
    exact separate a b hA hB (unique_header ha hb)
  by_cases hA : accepts s A <;> by_cases hB : accepts s B <;> simp_all

/-- Once the finite machine implements SEDL, the registered failure mass uniquely
determines its success mass. The argument uses the physical output count header. -/
theorem success_mass {p q : ℕ} {γ α : (ZMod p)ˣ} (code : RandomIntRAM.Program)
    (xs : List ℤ) (hq : 0 < q)
    (total : outcomeProbability code noOracles xs (DLAttempt γ α q) = 1)
    (failure : outcomeProbability code noOracles xs (fun o => o = [0]) = (q : ℝ≥0∞)⁻¹) :
    outcomeProbability code noOracles xs (DLSuccess γ α q) = 1 - (q : ℝ≥0∞)⁻¹ := by
  have partition := add_of_incompatible code xs (fun o => o = [0]) (DLSuccess γ α q)
    (by rintro _ _ rfl ⟨e, _, _, rfl⟩; simp)
  rw [← total]
  change _ = outcomeProbability code noOracles xs (fun o => o = [0] ∨ DLSuccess γ α q o) - _
  rw [partition, failure, add_comm]
  exact (ENNReal.add_sub_cancel_right (by simp [hq.ne'])).symm

open ANTLocal.SEDL
open Filter

/-- This is the optimal-cutoff conclusion of Theorem 15.2.1 for the same
concrete program that realizes its all-cutoffs implementation contract. -/
theorem optimal_of_implements (code : RandomIntRAM.Program) (hc : Implements code) :
      ∀ ε : ℝ, 0<ε → ∃ N : ℕ, ∀ p q : ℕ, N≤p →
        ∀ hp : p.Prime, ∀ hq : q.Prime,
          letI : Fact p.Prime := ⟨hp⟩
          letI : Fact q.Prime := ⟨hq⟩
          q∣p-1 → ¬ q^2∣p-1 → ∀ γ α : (ZMod p)ˣ,
            orderOf γ=q → α∈Subgroup.zpowers γ →
            outcomeProbability code noOracles (input q (smoothnessChoice p) γ α)
              (DLSuccess γ α q)=1-(q:ℝ≥0∞)⁻¹ ∧
            outcomeProbability code noOracles (input q (smoothnessChoice p) γ α)
              (fun out => out=[0])=(q:ℝ≥0∞)⁻¹ ∧
            expectedTime code noOracles (input q (smoothnessChoice p) γ α) ≤
              ENNReal.ofReal (Real.exp ((2*Real.sqrt 2+ε)*subexpScale p)) := by
  intro ε he
  obtain ⟨T, hT⟩ := SEDLOptimalCost.time_of_implements code hc ε he
  obtain ⟨U, hU⟩ := eventually_atTop.mp
    (RoundedSmoothness.cutoff_eventually_ge_two.and OptimalSmoothDensity.cutoff_lt_input)
  obtain ⟨C, d, storeC, storeD, _, contract⟩ := hc
  refine ⟨max T U, ?_⟩
  intro p q hP hp hq
  letI : Fact p.Prime := ⟨hp⟩
  letI : Fact q.Prime := ⟨hq⟩
  intro hd hs γ α hg ha
  obtain ⟨lo, hi⟩ := hU p ((le_max_right T U).trans hP)
  obtain ⟨expected, failure⟩ := contract p q hp hq hd hs γ α hg ha _ lo hi
  refine ⟨success_mass code _ hq.pos expected.2.1 failure, failure, ?_⟩
  exact hT p q ((le_max_left T U).trans hP) hp hq hd hs γ α hg ha

end ANTLocal.Ch15.SEDLOutcomeLaw
