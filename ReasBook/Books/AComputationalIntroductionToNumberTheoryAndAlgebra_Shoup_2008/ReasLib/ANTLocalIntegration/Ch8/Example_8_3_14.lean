/-
Authors: Yankun Wang
-/

module

public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch8.Example_8_3_13

/-!
# Example 8.3.14 (source Example 8.26): the degenerate two-officer Shamir scheme

When `k = 1`, `ℓ = 2` and `S = {0, 1}`, the threshold construction of Example 8.3.13 degenerates
to the two-officer secret-sharing construction of source Example 8.26 over the additive group
`ZMod p`: the officers' shares are `W = H 0` at the point `0` and `Y = H 0 + σ (Z)` at the point
`1`, each share is uniformly distributed over `ZMod p`, and each share is independent of the
encoded secret `σ (Z)`. The generic Shamir layer of `Shamir.shareAt` and
`Shamir.thresholdShare` remains the construction owner; this file only names the concrete points
and shares of the degenerate scheme and records its degeneration and security properties.
-/

open MeasureTheory ProbabilityTheory

open scoped BigOperators

@[expose] public section

namespace ProbabilityTheory

namespace Shamir

universe u

variable {Ω : Type u} {U : Type u} {p : ℕ} [Fact p.Prime]

variable [MeasurableSpace Ω] [MeasurableSingletonClass Ω] [Fintype Ω]
  [MeasurableSpace U] [DiscreteMeasurableSpace U] [Fintype U]

/-- The point set `S = {0, 1}` of the degenerate two-officer scheme. -/
abbrev twoSharePointSet : Finset (ZMod p) := {0, 1}

/-- The member `0` of the degenerate point set `S = {0, 1}`. -/
def pointZero (C : Encoding U p) : ShareView C twoSharePointSet :=
  ⟨0, by simp [twoSharePointSet]⟩

/-- The member `1` of the degenerate point set `S = {0, 1}`. -/
def pointOne (C : Encoding U p) : ShareView C twoSharePointSet :=
  ⟨1, by simp [twoSharePointSet]⟩

/-- The first officer's share of the degenerate `k = 1`, `S = {0, 1}` scheme, namely the point-`0`
value `Y 0` of `Shamir.shareAt`. -/
noncomputable def pointZeroShare (C : Encoding U p) (H : Fin 1 → Ω → ZMod p) (Z : Ω → U) :
    Ω → ZMod p :=
  shareAt C H Z twoSharePointSet (pointZero C)

/-- The second officer's share of the degenerate `k = 1`, `S = {0, 1}` scheme, namely the
point-`1` value `Y 1` of `Shamir.shareAt`. -/
noncomputable def pointOneShare (C : Encoding U p) (H : Fin 1 → Ω → ZMod p) (Z : Ω → U) :
    Ω → ZMod p :=
  shareAt C H Z twoSharePointSet (pointOne C)

/-- Value companion of `pointZeroShare`: the first officer's share is `H 0`. -/
theorem pointZeroShare_apply (C : Encoding U p) (H : Fin 1 → Ω → ZMod p) (Z : Ω → U)
    (ω : Ω) : pointZeroShare C H Z ω = H 0 ω := sorry

/-- Value companion of `pointOneShare`: the second officer's share is `H 0 + σ (Z)`. -/
theorem pointOneShare_apply (C : Encoding U p) (H : Fin 1 → Ω → ZMod p) (Z : Ω → U)
    (ω : Ω) : pointOneShare C H Z ω = H 0 ω + C (Z ω) := sorry

/-- Example 8.3.14 (1): when `k = 1`, `ℓ = 2` and `S = {0, 1}`, the share of the point `s` of
the threshold construction is `H 0 + (if s = 0 then 0 else σ (Z))`; this is
`Shamir.shareAt_eval` for `H : Fin 1` and `X ^ 1 = X`. -/
theorem twoShareAt (C : Encoding U p) (H : Fin 1 → Ω → ZMod p) (Z : Ω → U)
    (s : ShareView C twoSharePointSet) (ω : Ω) :
    shareAt C H Z twoSharePointSet s ω = H 0 ω + (if s.val = 0 then 0 else C (Z ω)) := sorry

/-- Example 8.3.14 (2): when `k = 1`, `ℓ = 2` and `S = {0, 1}`, the two shares of the threshold
construction are `H 0` at the point `0` and `H 0 + σ (Z)` at the point `1`, the construction of
Example 8.26 with the additive group `ZMod p`. -/
theorem twoShareDegenerates (C : Encoding U p) (H : Fin 1 → Ω → ZMod p) (Z : Ω → U) :
    thresholdShare C H Z twoSharePointSet
        (fun i : Fin 2 ↦ if i = 0 then pointZero C else pointOne C) =
      fun ω i ↦ if i = 0 then pointZeroShare C H Z ω else pointOneShare C H Z ω := sorry

/-- Example 8.3.14 (3): under the uniform randomizer `H 0` and the jointly independent family
`H 0, Z` of Theorem 8.3.8, the first officer's share `W = H 0` of the degenerate `k = 1`,
`S = {0, 1}` scheme is uniformly distributed over the additive group `ZMod p`. -/
theorem pointZeroShare_hasLaw (P : PMF Ω) (C : Encoding U p) (H : Fin 1 → Ω → ZMod p)
    (Z : Ω → U)
    (hH : HasLaw (H 0) (PMF.uniformOfFintype (ZMod p)).toMeasure P.toMeasure)
    (hInd : iIndepFun (secretRandomizerFamily C H Z) P.toMeasure) :
    HasLaw (pointZeroShare C H Z) (PMF.uniformOfFintype (ZMod p)).toMeasure P.toMeasure := sorry

/-- Example 8.3.14 (4): under the uniform randomizer `H 0` and the jointly independent family
`H 0, Z` of Theorem 8.3.8, the second officer's share `Y = H 0 + σ (Z)` of the degenerate
`k = 1`, `S = {0, 1}` scheme is uniformly distributed over the additive group `ZMod p`. -/
theorem pointOneShare_hasLaw (P : PMF Ω) (C : Encoding U p) (H : Fin 1 → Ω → ZMod p)
    (Z : Ω → U)
    (hH : HasLaw (H 0) (PMF.uniformOfFintype (ZMod p)).toMeasure P.toMeasure)
    (hInd : iIndepFun (secretRandomizerFamily C H Z) P.toMeasure) :
    HasLaw (pointOneShare C H Z) (PMF.uniformOfFintype (ZMod p)).toMeasure P.toMeasure := sorry

/-- Example 8.3.14 (5): the first officer's share `W = H 0` and the encoded secret `σ (Z)` are
independent, so the first share leaks no information about the launch code, as required in
Example 8.26. -/
theorem pointZeroShare_iIndep_secret (P : PMF Ω) (C : Encoding U p)
    (H : Fin 1 → Ω → ZMod p) (Z : Ω → U)
    (hH : HasLaw (H 0) (PMF.uniformOfFintype (ZMod p)).toMeasure P.toMeasure)
    (hInd : iIndepFun (secretRandomizerFamily C H Z) P.toMeasure) :
    iIndepFun
      (fun j : Option (Fin 1) ↦
        (j.elim (fun ω ↦ C (Z ω)) (fun _ ↦ pointZeroShare C H Z) : Ω → ZMod p))
      P.toMeasure := sorry

/-- Example 8.3.14 (6): the second officer's share `Y = H 0 + σ (Z)` and the encoded secret
`σ (Z)` are independent, so the second share leaks no information about the launch code, as
required in Example 8.26. -/
theorem pointOneShare_iIndep_secret (P : PMF Ω) (C : Encoding U p)
    (H : Fin 1 → Ω → ZMod p) (Z : Ω → U)
    (hH : HasLaw (H 0) (PMF.uniformOfFintype (ZMod p)).toMeasure P.toMeasure)
    (hInd : iIndepFun (secretRandomizerFamily C H Z) P.toMeasure) :
    iIndepFun
      (fun j : Option (Fin 1) ↦
        (j.elim (fun ω ↦ C (Z ω)) (fun _ ↦ pointOneShare C H Z) : Ω → ZMod p))
      P.toMeasure := sorry

end Shamir

end ProbabilityTheory
