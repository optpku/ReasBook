/-
Authors: Yankun Wang
-/

import UnitaryCoprimePairs_LiuLu_2026.Paper.Background
import UnitaryCoprimePairs_LiuLu_2026.Paper.AnalyticStatements
import UnitaryCoprimePairs_LiuLu_2026.Ch1.Definition_1_1_1
import UnitaryCoprimePairs_LiuLu_2026.Ch1.Definition_1_1_3
import UnitaryCoprimePairs_LiuLu_2026.Ch1.Definition_1_1_4
import UnitaryCoprimePairs_LiuLu_2026.Ch1.Definition_1_1_5
import UnitaryCoprimePairs_LiuLu_2026.Ch1.Notation_1_2_4
import UnitaryCoprimePairs_LiuLu_2026.Ch2.Definition_2_1_1
import UnitaryCoprimePairs_LiuLu_2026.Ch2.Definition_2_1_2
import UnitaryCoprimePairs_LiuLu_2026.Ch2.Example_2_1_3
import UnitaryCoprimePairs_LiuLu_2026.Ch2.Notation_2_1_5
import UnitaryCoprimePairs_LiuLu_2026.Ch2.Remark_2_1_4
import UnitaryCoprimePairs_LiuLu_2026.Ch2.Proposition_2_3_3
import UnitaryCoprimePairs_LiuLu_2026.Paper.DensityComparison
import UnitaryCoprimePairs_LiuLu_2026.Paper.OneVariableEulerProbability
import UnitaryCoprimePairs_LiuLu_2026.Paper.MainTheoremProofs
import UnitaryCoprimePairs_LiuLu_2026.Paper.SourceFiniteProofs
import UnitaryCoprimePairs_LiuLu_2026.Paper.SharedAsymptoticBridges
import UnitaryCoprimePairs_LiuLu_2026.Ch2.SourceMultiplicativeProofs
import UnitaryCoprimePairs_LiuLu_2026.Ch2.SourceUnitaryGCDProofs
import UnitaryCoprimePairs_LiuLu_2026.Paper.CountingEstimate
import UnitaryCoprimePairs_LiuLu_2026.Paper.VarianceCombinatorics
import UnitaryCoprimePairs_LiuLu_2026.Paper.OrientationCombinatorics
import UnitaryCoprimePairs_LiuLu_2026.Ch2.SourceProbabilityMetricProofs

/-! Labeled entry interfaces. A `Statement : Prop` declares the proposition to
prove; it does not assert that proposition. Only explicit `proof` declarations
below certify a complete attached goal. Source issue variants remain separate. -/
namespace M2FItems
namespace Definition_1_1_1
def Statement : Prop := Paper.CountDefinitionStatement .gcd
theorem proof : Statement := Paper.countDefinition_proof .gcd
end Definition_1_1_1
namespace Remark_1_1_2
def Statement : Prop := Paper.PriorGcdLimitStatement
end Remark_1_1_2
namespace Definition_1_1_3
def Statement : Prop := ∀ p k a : ℕ, p.Prime → 0 < k → 0 < a →
   (p^k ∈ Nat.unitaryDivisors a ↔ p^k ∣ a ∧ k = a.factorization p)
theorem proof : Statement := fun _ _ _ hp hk ha ↦
   unitaryDivisor_prime_pow_valuation hp (Nat.ne_of_gt ha) hk
end Definition_1_1_3
namespace Definition_1_1_4
def Statement : Prop :=
   (∀ a b : ℕ, 0 < a → 0 < b → Nat.gcdUnitary a b = Nat.gcdUnitary b a) ∧
   (∀ a b d : ℕ, 0 < a → 0 < b → ((d = Nat.gcdSemi a b) ↔
     d ∣ a ∧ Nat.IsUnitaryDivisor b d ∧
       ∀ e, e ∣ a → Nat.IsUnitaryDivisor b e → e ≤ d)) ∧
   Nat.unitaryDivisors 10 = {1,2,5,10} ∧ Nat.unitaryDivisors 12 = {1,3,4,12} ∧
   Nat.gcdSemi 10 12 = 1 ∧ Nat.gcdSemi 12 10 = 2
theorem proof : Statement :=
   ⟨fun a b _ _ ↦ Nat.gcdUnitary_comm a b,
    fun _ _ _ _ _ ↦ Nat.gcdSemi_isGreatest,
    Paper.unitaryDivisors_ten, Paper.unitaryDivisors_twelve,
    Nat.gcdSemi_ten_twelve, Nat.gcdSemi_twelve_ten⟩
end Definition_1_1_4
namespace Definition_1_1_5
def Statement : Prop := Nat.UnitaryCoprimalityStatement
theorem proof : Statement := Nat.unitaryCoprimalityStatement_proof
end Definition_1_1_5
namespace Remark_1_1_6
def Statement : Prop := Paper.UnitaryTotientSummaries
end Remark_1_1_6
namespace Remark_1_1_7
def Statement : Prop := ∀ n : ℕ,
   Paper.gcdSum .semi n = (∑ k ∈ Finset.Icc 1 n, Paper.pairGCD .semi k n) ∧
   Paper.gcdSum .unitary n = (∑ k ∈ Finset.Icc 1 n, Paper.pairGCD .unitary k n)
theorem proof : Statement := fun _ ↦ ⟨rfl,rfl⟩
end Remark_1_1_7
namespace Definition_1_2_1
def Statement : Prop := Paper.CountDefinitionStatement .semi
theorem proof : Statement := Paper.countDefinition_proof .semi
end Definition_1_2_1
namespace Theorem_1_2_2
def Statement : Prop := Paper.MainTheoremStatement .semi
def OriginalNeighborhoodCount : Prop := Paper.OriginalNeighborhoodCountStatement
theorem proof : Statement := Paper.semi_main_proof
end Theorem_1_2_2
namespace Theorem_1_2_3
def Statement : Prop := Paper.CountDefinitionStatement .unitary ∧ Paper.UnitaryMainStatement
def OriginalNeighborhoodCount : Prop := Paper.OriginalNeighborhoodCountStatement
theorem proof : Statement := ⟨Paper.countDefinition_proof .unitary, Paper.unitary_main_proof⟩
end Theorem_1_2_3
namespace Notation_1_2_4
def Statement : Prop := _root_.Notation_1_2_4.BigOComparisonStatement
theorem proof : Statement := Paper.source_bigO_comparison
end Notation_1_2_4
namespace Definition_2_1_1
def Statement : Prop := ∀ r : ℕ, 1 ≤ r →
   MultiplicativeTuple.PrimePowerDeterminationStatement r ∧
   (∀ f : (Fin r → ℕ) → ℂ, MultiplicativeTuple.IsMultiplicative f →
     f (MultiplicativeTuple.tupleOne r) = 1) ∧
   (∀ f g : (Fin r → ℕ) → ℂ,
     MultiplicativeTuple.IsMultiplicative f → MultiplicativeTuple.IsMultiplicative g →
       MultiplicativeTuple.IsMultiplicative (MultiplicativeTuple.pointwiseMul f g)) ∧
   (∀ f : ArithmeticFunction ℂ, ArithmeticFunction.IsMultiplicative f →
     MultiplicativeTuple.IsMultiplicative (MultiplicativeTuple.prodOfFactor r f))
theorem proof : Statement := by
   intro r hr
   exact ⟨MultiplicativeTuple.source_primePowerDeterminationStatement r,
     fun _ hf ↦ hf.map_one hr,
     fun _ _ hf hg ↦ MultiplicativeTuple.map_mul hf hg,
     fun _ hf ↦ MultiplicativeTuple.prodOfFactor_isMultiplicative hf⟩
end Definition_2_1_1
namespace Definition_2_1_2
def OriginalPDFStatement : Prop := ∀ r : ℕ, _root_.OriginalPDFConvergenceStatement r
def CandidateConvergenceStatement : Prop := ∀ r : ℕ, _root_.StandardAbsoluteConvergenceStatement r
def Statement : Prop := OriginalPDFStatement ∧
   ∀ r : ℕ, _root_.EulerProductExpansionStatement r
end Definition_2_1_2
namespace Example_2_1_3
def Statement : Prop :=
   (∀ r : ℕ, MultiplicativeTuple.tupleGCDMultiplicativeStatement r ∧
     MultiplicativeTuple.tupleLCMMultiplicativeStatement r) ∧
   ArithmeticFunction.IsMultiplicative ArithmeticFunction.muStar ∧
   ArithmeticFunction.IsMultiplicative (ArithmeticFunction.moebius : ArithmeticFunction ℂ) ∧
   ArithmeticFunction.IsMultiplicative
     ((ArithmeticFunction.sigma 0 : ArithmeticFunction ℕ) : ArithmeticFunction ℂ) ∧
   ArithmeticFunction.IsMultiplicative MultiplicativeTuple.totient
theorem proof : Statement :=
   ⟨fun r ↦ ⟨MultiplicativeTuple.source_tupleGCDMultiplicativeStatement r,
       MultiplicativeTuple.source_tupleLCMMultiplicativeStatement r⟩,
    MultiplicativeTuple.isMultiplicative_muStar,
    MultiplicativeTuple.isMultiplicative_moebius,
    MultiplicativeTuple.isMultiplicative_divisor,
    MultiplicativeTuple.isMultiplicative_totient⟩
end Example_2_1_3
namespace Remark_2_1_4
def Statement : Prop := UnitaryGCDProperties.Statement
theorem proof : Statement := UnitaryGCDProperties.Statement_proof
end Remark_2_1_4
namespace Notation_2_1_5
def Statement : Prop := ∀ s t : ℕ+, (PNat.delta s t : ℕ) = (s:ℕ) / Nat.gcd s t
theorem proof : Statement := PNat.delta_def
end Notation_2_1_5
namespace Lemma_2_1_6
def Statement : Prop := Paper.entry17
theorem proof : Statement := Paper.Counting.lemma21
end Lemma_2_1_6
namespace Proposition_2_2_1
def Statement : Prop := Paper.entry18
end Proposition_2_2_1
namespace Lemma_2_2_2
def Statement : Prop := Paper.entry19
theorem proof : Statement := Paper.OneVariableEuler.semi_probability_asymptotic
end Lemma_2_2_2
namespace Remark_2_2_3
def Statement : Prop := Paper.entry20
theorem proof : Statement := Paper.OneVariableEuler.reversed_semi_probability_asymptotic
end Remark_2_2_3
namespace Remark_2_2_4
def Statement : Prop := Paper.entry21
end Remark_2_2_4
namespace Remark_2_2_5
def Statement : Prop := Paper.entry22
theorem proof : Statement := Paper.VarianceCombinatorics.entry22_proof
end Remark_2_2_5
namespace Remark_2_2_6
def Statement : Prop := Paper.entry23
theorem proof : Statement := Paper.OrientationCombinatorics.entry23_proof
end Remark_2_2_6
namespace Remark_2_2_7
def Statement : Prop := Paper.entry24
end Remark_2_2_7
namespace Remark_2_2_8
def Statement : Prop := Paper.entry25
end Remark_2_2_8
namespace Remark_2_2_9
def Statement : Prop := Paper.entry26
end Remark_2_2_9
namespace Remark_2_2_10
def Statement : Prop := Paper.entry27
end Remark_2_2_10
namespace Remark_2_2_11
def Statement : Prop := Paper.entry28
end Remark_2_2_11
namespace Remark_2_2_12
def Statement : Prop := Paper.entry29
end Remark_2_2_12
namespace Remark_2_2_13
def Statement : Prop := Paper.entry30
end Remark_2_2_13
namespace Remark_2_2_14
def Statement : Prop := Paper.entry31
end Remark_2_2_14
namespace Remark_2_2_15
def Statement : Prop := Paper.entry32
end Remark_2_2_15
namespace Remark_2_2_16
def Statement : Prop := Paper.entry33
end Remark_2_2_16
namespace Remark_2_2_17
def Statement : Prop := Paper.entry34
end Remark_2_2_17
namespace Proposition_2_4_1
def Statement : Prop := Paper.entry39
end Proposition_2_4_1
namespace Remark_2_4_2
def Statement : Prop := Paper.entry40
end Remark_2_4_2
namespace Remark_2_4_3
def Statement : Prop := Paper.entry41
theorem refutation : ¬ Statement := Paper.entry41_false
end Remark_2_4_3
namespace Remark_2_2_18
def Statement : Prop := Paper.entry42
end Remark_2_2_18
namespace Definition_2_3_1
-- This JSON entry contains historical introduction only. No theorem invented.
abbrev TestFamily := Set (ℝ → ℝ)
end Definition_2_3_1
namespace Definition_2_3_2
def Statement : Prop := ProbabilityMetric.KolmogorovCDFStatement
theorem proof : Statement := ProbabilityMetric.source_kolmogorovCDFStatement
end Definition_2_3_2
namespace Proposition_2_3_3
def Statement : Prop := ProbabilityMetric.DensityComparisonStatement
theorem proof : Statement := Paper.DensityComparison.source_density_comparison
end Proposition_2_3_3
namespace Proposition_2_3_4
def OriginalPDFStatement : Prop := Paper.SteinStatement false
def Statement : Prop := OriginalPDFStatement
def NondegenerateCandidateStatement : Prop := Paper.SteinStatement true
end Proposition_2_3_4
end M2FItems
