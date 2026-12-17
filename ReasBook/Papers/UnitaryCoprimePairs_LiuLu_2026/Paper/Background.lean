/-
Authors: Yankun Wang
-/

import UnitaryCoprimePairs_LiuLu_2026.Paper.Probability
import UnitaryCoprimePairs_LiuLu_2026.Paper.ArithmeticAsymptotics
namespace Paper

noncomputable def unitaryTotient (kind : PairKind) (n : ℕ) : ℝ :=
  ((Finset.Icc 1 n).filter (fun k ↦ pairGCD kind k n = 1)).card
noncomputable def totientSum (kind : PairKind) (x : ℝ) : ℝ :=
  ∑ n ∈ Finset.Icc 1 ⌊x⌋₊, unitaryTotient kind n

/-- The two external asymptotic claims cited in Remark1.1.6; no PDF proof. -/
def UnitaryTotientSummaries : Prop :=
  (∃ C > (0:ℝ), ∃ N : ℝ, ∀ x : ℝ, N ≤ x → 2 ≤ x →
    |totientSum .semi x - (1/2:ℝ) * primeProduct 1 (fun p ↦ 1-1/(p*(p+1))) * x^2|
      ≤ C * (x * Real.log x ^ 2)) ∧
  (∃ C > (0:ℝ), ∃ N : ℝ, ∀ x : ℝ, N ≤ x → 2 ≤ x →
    |totientSum .unitary x - (1/2:ℝ) * primeProduct 1 (fun p ↦ 1-(p-1)/(p^2*(p+1))) * x^2|
      ≤ C * (x * Real.log x ^ 2))

/-- Remark1.1.7 defines two gcd sums; its remaining text is literature history. -/
noncomputable def gcdSum (kind : PairKind) (n : ℕ) : ℕ :=
  ∑ k ∈ Finset.Icc 1 n, pairGCD kind k n

/-- A complete owner of the three count and normalization definitions (items1,8,10). -/
def CountDefinitionStatement (kind : PairKind) : Prop :=
  ∀ m n l : ℕ, 2 ≤ m → 2 ≤ n → 0 < l → l ≤ n → ∀ x : Sample m n,
    count kind l m n x =
      (∑ i : Fin m, ∑ j : Fin m, if i ≠ j then indicator kind l x i j else 0) ∧
    normalized kind l m n x =
      (count kind l m n x - expectation kind l m n) / Real.sqrt (variance kind l m n)

theorem countDefinition_proof (kind : PairKind) : CountDefinitionStatement kind := by
  intro m n l _ _ _ _ x
  exact ⟨rfl,rfl⟩

end Paper
