/-
Authors: Yankun Wang
-/

module

public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch8.Example_8_1_8_CoinToss
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch8.Definition_8_2_4
public import Mathlib.Probability.Independence.Basic

/-!
# Example 8.2.9 (source Example 8.15): pairwise but not mutually independent events

Three fair coin tosses are modeled by the `CoinToss` experiment `T = ⟨3, fairCoinProb⟩` of
Example 8.1.8. For `i : Fin 3`, the event `A i = headEvent T i` consists of the outcomes whose
`i`-th toss is heads; its mutual independence and its probability `1 / 2` are recorded below.

The agreement events `B_{12}`, `B_{13}`, `B_{23}` of the three tosses are `agreementEvent T i j`
for `i < j`, and `agreementFamily T hT` enumerates them in that order. Their family is pairwise
independent, every individual event has probability `1 / 2`, any two of them have intersection
probability `1 / 4`, and their three-fold intersection also has probability `1 / 4` rather than
`1 / 8 = (1 / 2)³`; hence the family is not mutually independent.

Independence of events is the canonical `ProbabilityTheory.iIndepSet` / `IndepSet`, and pairwise
independence is `ProbabilityTheory.eventPairwiseIndep` of Definition 8.2.4.
-/

open MeasureTheory ProbabilityTheory
open scoped ENNReal

@[expose] public section

namespace ProbabilityTheory

namespace CoinToss

/-- The event `A_i` that toss `i` of the experiment `T` comes up heads. -/
def headEvent (T : CoinToss) (i : Fin T.n) : Set (sampleSpace T) :=
  {ω | ω i = BernoulliTrial.heads}

/-- Membership in the head event `A_i` is the equality `ω i = heads`. -/
theorem mem_headEvent (T : CoinToss) (i : Fin T.n) (ω : sampleSpace T) :
    ω ∈ headEvent T i ↔ ω i = BernoulliTrial.heads := sorry

/-- The event `B_ij` that tosses `i` and `j` of the experiment `T` agree. -/
def agreementEvent (T : CoinToss) (i j : Fin T.n) : Set (sampleSpace T) :=
  {ω | ω i = ω j}

/-- Membership in the agreement event `B_ij` is the equality `ω i = ω j`. -/
theorem mem_agreementEvent (T : CoinToss) (i j : Fin T.n) (ω : sampleSpace T) :
    ω ∈ agreementEvent T i j ↔ ω i = ω j := sorry

/-- The three agreement events of a three-toss experiment, enumerated in the source order
`B_12, B_13, B_23` by the index `0, 1, 2`. -/
def agreementFamily (T : CoinToss) (hT : T.n = 3) : Fin 3 → Set (sampleSpace T) :=
  fun k ↦ match k with
    | 0 => agreementEvent T ⟨0, hT ▸ (by decide)⟩ ⟨1, hT ▸ (by decide)⟩
    | 1 => agreementEvent T ⟨0, hT ▸ (by decide)⟩ ⟨2, hT ▸ (by decide)⟩
    | 2 => agreementEvent T ⟨1, hT ▸ (by decide)⟩ ⟨2, hT ▸ (by decide)⟩

/-- The enumeration `agreementFamily T hT` is the ordered list `B_12, B_13, B_23`. -/
theorem agreementFamily_apply (T : CoinToss) (hT : T.n = 3) :
    agreementFamily T hT 0 = agreementEvent T ⟨0, hT ▸ (by decide)⟩ ⟨1, hT ▸ (by decide)⟩ ∧
      agreementFamily T hT 1 = agreementEvent T ⟨0, hT ▸ (by decide)⟩ ⟨2, hT ▸ (by decide)⟩ ∧
        agreementFamily T hT 2 = agreementEvent T ⟨1, hT ▸ (by decide)⟩ ⟨2, hT ▸ (by decide)⟩ :=
  sorry

/-- The fair three-toss experiment of the example. -/
noncomputable abbrev fairThree : CoinToss := ⟨3, BernoulliTrial.fairCoinProb⟩

/-- The source's three-fold intersection `B_12 ∩ B_13 ∩ B_23` of the agreement events. -/
def agreementTriple (T : CoinToss) (hT : T.n = 3) : Set (sampleSpace T) :=
  agreementFamily T hT 0 ∩ agreementFamily T hT 1 ∩ agreementFamily T hT 2

/-- Example 8.2.9 (1). The head events `A_i`, `i = 1, 2, 3`, of three fair coin tosses form a
mutually independent family. -/
theorem example_8_2_9_headEvents_iIndepSet :
    iIndepSet (fun i : Fin fairThree.n ↦ headEvent fairThree i) (law fairThree) := sorry

/-- Example 8.2.9 (2). Each head event `A_i` of three fair coin tosses occurs with probability
`1 / 2`. -/
theorem example_8_2_9_headEvent_mass (i : Fin 3) :
    law fairThree (headEvent fairThree i) = (2 : ENNReal)⁻¹ := sorry

/-- Example 8.2.9 (3). The agreement events `B_12, B_13, B_23` of three fair coin tosses are
pairwise independent. -/
theorem example_8_2_9_agreement_pairwise_indep :
    eventPairwiseIndep (agreementFamily fairThree rfl) (law fairThree) := sorry

/-- Example 8.2.9 (4). Each agreement event `B_ij` of three fair coin tosses, `i < j`, occurs with
probability `1 / 2`. -/
theorem example_8_2_9_agreement_mass (i j : Fin 3) (hij : i < j) :
    law fairThree (agreementEvent fairThree i j) = (2 : ENNReal)⁻¹ := sorry

/-- Example 8.2.9 (5). Any two distinct agreement events of three fair coin tosses have
intersection probability `1 / 4`. -/
theorem example_8_2_9_agreement_pair_mass {a b : Fin 3} (hab : a < b) :
    law fairThree (agreementFamily fairThree rfl a ∩ agreementFamily fairThree rfl b) =
      (4 : ENNReal)⁻¹ := sorry

/-- Example 8.2.9 (6). All three agreement events of three fair coin tosses occur simultaneously
with probability `1 / 4`: if any two toss pairs agree, then so does the third pair. -/
theorem example_8_2_9_agreement_triple_mass :
    law fairThree (agreementTriple fairThree rfl) = (4 : ENNReal)⁻¹ := sorry

/-- Example 8.2.9 (7). The agreement events `B_12, B_13, B_23` of three fair coin tosses are not
mutually independent: their three-fold intersection has probability `1 / 4`, not the product
`(1 / 2)³ = 1 / 8` of the individual probabilities. -/
theorem example_8_2_9_agreement_not_iIndepSet :
    ¬ iIndepSet (agreementFamily fairThree rfl) (law fairThree) := sorry

end CoinToss

end ProbabilityTheory
