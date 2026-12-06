/-
Authors: Yankun Wang
-/

module

public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch8.Example_8_1_7
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch8.Definition_8_3_1_RandomVariable
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.ReasLib.Probability.ConditionalProbability
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch8.Example_8_2_3_Sums

/-!
# Exercise 8.2.5 (source Exercise 8.9): the two-dice guess after the sum modulo 6

Source numbering: EXERCISE 8.9 (orchestrator label `Exercise 8.2.5`). In the two-dice experiment
of Example 8.1.6, Alice tells Bob only the value of the sum of the two dice modulo `6`. For a
revealed residue `r` the conditional law is uniform on six ordered pairs. A face `k` occurs in
one of them if its doubled face has residue `r`, and in two otherwise. Bob chooses physical
face 1 except at residue 2, where he chooses face 2. This wins with probability 1/3 at each
residue and hence with overall probability 1/3.

The residue event is the preimage `ProbabilityTheory.rvEvent moduloSum r` of the concrete residue
function `moduloSum`, and the conditional masses are mathlib's conditional measures
`Dice.distribution[𝒞 k | rvEvent moduloSum r]`.
-/

open MeasureTheory ProbabilityTheory
open scoped ProbabilityTheory ENNReal

@[expose] public section

namespace Dice

/-- The observation Alice reveals: the residue `(i + j) mod 6` of the sum of the two dice. -/
def moduloSum (p : Space) : Fin 6 := ⟨faceTotal p % 6, Nat.mod_lt _ (by decide)⟩

/-- The residue event is the sum-event `Dice.sumIs` indexed by the matching total: for a residue
`r`, the pairs with `(i + j) mod 6 = r` are exactly the union of the sum events `Dice.sumIs ℓ` over
the totals `ℓ ≤ 12` with `ℓ ≡ r (mod 6)`. -/
theorem moduloSum_eq_sumIs (r : Fin 6) :
    rvEvent moduloSum r =
      (sumIs r.val ∪ sumIs (r.val + 6) ∪ sumIs (r.val + 12)) := sorry

/-- Each residue fiber of Alice's observation has exactly `6` sample points. -/
theorem ncard_rvEvent_moduloSum (r : Fin 6) : (rvEvent moduloSum r).ncard = 6 := sorry

/-- The event `rvEvent moduloSum r` has nonzero mass, so conditioning on Alice's revealed residue is
well defined. -/
theorem distribution_rvEvent_moduloSum_ne_zero (r : Fin 6) :
    distribution (rvEvent moduloSum r) ≠ 0 := sorry

/-- Bob guesses physical face 2 when the residue is 2, and face 1 otherwise. -/
def BobModuloFace (r : Fin 6) : Fin 6 := if r = 2 then 1 else 0

theorem BobModuloFace_apply (r : Fin 6) : BobModuloFace r = if r = 2 then 1 else 0 := rfl

/-- The event that Bob's modulo-`6` strategy wins: the guessed face `BobModuloFace (moduloSum p)`
appears on one of the two dice. -/
def bobWinsEvent : Set Space :=
  {p | p.1 = BobModuloFace (moduloSum p) ∨ p.2 = BobModuloFace (moduloSum p)}

/-- Bridge to the chapter's face event: on a revealed residue `r` the winning event agrees with
the event `appearsOnEither (BobModuloFace r)` that the guessed face appears on either die. -/
theorem bobWinsEvent_inter (r : Fin 6) :
    bobWinsEvent ∩ rvEvent moduloSum r =
      appearsOnEither (BobModuloFace r) ∩ rvEvent moduloSum r := sorry

/-- `moduloWinMass r k` is the conditional probability `P[𝒞 k | sum ≡ r (mod 6)]` that the guessed
face `k` appears on either die, given that Alice revealed the residue `r`. -/
noncomputable def moduloWinMass (r k : Fin 6) : ENNReal :=
  distribution[appearsOnEither k | rvEvent moduloSum r]

/-- Defining equation of `moduloWinMass`: the value of the conditional measure given the residue
event on the face event. -/
theorem moduloWinMass_def (r k : Fin 6) :
    moduloWinMass r k = distribution[appearsOnEither k | rvEvent moduloSum r] := rfl

/-- The two ordered ways a fixed face can appear coincide precisely at the double. -/
theorem moduloWinMass_eq (r k : Fin 6) :
    moduloWinMass r k =
      if (2 * faceValueNat k) % 6 = r.val then (1 : ℝ≥0∞) / 6 else (1 : ℝ≥0∞) / 3 := by sorry

/-- No guess beats the modular strategy: for every revealed residue and every face, the conditional
success probability is at most `1/3`. -/
theorem moduloWinMass_le_third (r k : Fin 6) : moduloWinMass r k ≤ ((1 : ℝ≥0∞) / 3) := sorry

/-- The concrete modulo strategy attains the optimal bound `1/3` at every revealed residue. -/
theorem moduloWinMass_BobModuloFace (r : Fin 6) :
    moduloWinMass r (BobModuloFace r) = ((1 : ℝ≥0∞) / 3) := sorry

/-- The strategy `BobModuloFace` is optimal: at every revealed residue it achieves the maximum
conditional winning probability over all guesses. -/
theorem BobModuloFace_isOptimal (r k : Fin 6) :
    moduloWinMass r k ≤ moduloWinMass r (BobModuloFace r) := sorry

/-- Exercise 8.2.5: Bob's overall probability of winning under the modulo-`6` observation is
`1/3`. -/
theorem overall_moduloWin : distribution bobWinsEvent = ((1 : ℝ≥0∞) / 3) := sorry

end Dice
