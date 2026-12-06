/-
Authors: Yankun Wang
-/

module

public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch11.Exercise_11_6_6_Reduction
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch10.Notation_10_5_1
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch11.Exercise_11_6_6

/-!
# Using a representation oracle to compute `log_γ α` (Shoup §11.3, Exercise 11.6.11)

Source (Shoup, Exercise 11.6.11, under the notation of Exercise 11.12): suppose we are given access
to an "oracle" that, when presented with any `δ ∈ G`, tells us some representation of `δ` with
respect to `γ` and `α`. Show how to use this oracle to efficiently compute `log_γ α`.

The source's oracle is the bundled data owner `DiscreteLog.RepresentationOracle` from the sibling
foundation module `Ch11.Exercise_11_6_6_Reduction`: a function `G → Representation γ α · q` together
with the honesty field that the returned pair `(r, s)` satisfies `γ ^ r * α ^ s = δ`. The algorithm
queries it *once*, at `δ = 1`, obtaining a representation `(r, s)` of `1`, i.e. `γ ^ r * α ^ s = 1`.
When the oracle's answer has `s ≠ 0` (mod `q`) it inverts `s` and reads off `-r · s⁻¹ (mod q)`, whose
natural representative is the named exponent helper `DiscreteLog.representationExponent r s q`; the
discrete logarithm is then that exponent.

This file holds the labeled source-facing entry, stated over the source's concrete setting
`G = ⟨γ⟩ ⊆ (ZMod p)ˣ` with `p`, `q` prime, `q ∣ p - 1` and `orderOf γ = q`, together with a bridge
companion connecting the algorithmic output to the canonical `ℤ_q` discrete logarithm owner
`Ch10.logZMod` / `Ch10.powZMod`.

Statements only; every theorem-like body is exactly `:= sorry`.
-/

@[expose] public section

namespace DiscreteLog

/-- Exercise 11.6.11: given access to an "oracle" that, presented with any `δ ∈ G`, tells us some
representation of `δ` with respect to `γ` and `α` (notation of Exercise 11.12), one can use this
oracle to efficiently compute `log_γ α`. In the source's setting `G = ⟨γ⟩ ⊆ (ZMod p)ˣ` with `p`, `q`
prime, `q ∣ p - 1` and `orderOf γ = q`, the algorithm queries the oracle once at `δ = 1`; writing
`(r, s) = (O.repr 1).r, (O.repr 1).s`, the oracle's honesty gives `γ ^ r * α ^ s = 1`, and when
`s ≠ 0` the value `-r · s⁻¹ (mod q)` exponentiates back to `α`. The computation is therefore the
named exponent `representationExponent (O.repr 1).r (O.repr 1).s q`, and the conclusion exhibits it
as a discrete logarithm of `α` to base `γ`. The hypothesis `(O.repr 1).s ≠ 0` is necessary: an
honest oracle may answer the query at `1` with the always-valid `s = 0` representation, for which
`-r · s⁻¹` is undefined. Since `s < q` and `q` is prime, nonzero `s` is a unit modulo `q`. -/
theorem exercise_11_6_11_oracleComputesLog (p q : ℕ) (hp : p.Prime) (hq : q.Prime)
    (hqdiv : q ∣ p - 1) (γ α : (ZMod p)ˣ) (hγ : orderOf γ = q)
    (hα : α ∈ Subgroup.zpowers γ) (O : RepresentationOracle γ α q) (hs : (O.repr 1).s ≠ 0)
    (hsunit : Nat.Coprime (O.repr 1).s q) :
    γ ^ representationExponent (O.repr 1).r (O.repr 1).s q = α :=
  sorry

/-- `ℤ_q` bridge for the single-query algorithm: the exponent read off the oracle query at `1`,
`representationExponent (O.repr 1).r (O.repr 1).s q`, is exactly the canonical `ℤ_q` discrete
logarithm `Ch10.logZMod γ q (orderOf γ ∣ q) α hα` of `α` to base `γ`. This connects the source's
algorithmic output `-r · s⁻¹ (mod q)` to the canonical ownership of `log_γ α` as a class in `ℤ_q`,
so downstream statements can phrase the result in the `Ch10.logZMod` / `Ch10.powZMod` surface. -/
theorem exercise_11_6_11_oracleComputesLog_logZMod (p q : ℕ) (hp : p.Prime) (hq : q.Prime)
    (hqdiv : q ∣ p - 1) (γ α : (ZMod p)ˣ) (hγ : orderOf γ = q)
    (hα : α ∈ Subgroup.zpowers γ) (O : RepresentationOracle γ α q) (hs : (O.repr 1).s ≠ 0)
    (hsunit : Nat.Coprime (O.repr 1).s q) :
    (representationExponent (O.repr 1).r (O.repr 1).s q : ZMod q) =
      Ch10.logZMod γ q (hγ ▸ dvd_refl q) α hα :=
  sorry

/-- Query-side fact for the single-query algorithm: the single oracle query at `δ = 1` returns a
pair `(r, s)` in range with `γ ^ r * α ^ s = 1`, the concrete data the algorithm inverts via
`DiscreteLog.RepresentationOracle.spec`. -/
theorem exercise_11_6_11_query_one (p q : ℕ) (hp : p.Prime) (hq : q.Prime)
    (hqdiv : q ∣ p - 1) (γ α : (ZMod p)ˣ) (hγ : orderOf γ = q)
    (hα : α ∈ Subgroup.zpowers γ) (O : RepresentationOracle γ α q) :
    (O.repr 1).r < q ∧ (O.repr 1).s < q ∧ γ ^ (O.repr 1).r * α ^ (O.repr 1).s = 1 :=
  sorry

end DiscreteLog

-- Canonical anchors reused by the single-query discrete-log algorithm.
#check @DiscreteLog.RepresentationOracle
#check @DiscreteLog.RepresentationOracle.spec
#check @DiscreteLog.Representation
#check @DiscreteLog.representationExponent
#check @DiscreteLog.representationExponent_spec
#check @Ch10.logZMod
#check @Ch10.logZMod_powZMod
#check @Ch10.powZMod
#check @Subgroup.zpowers
#check @orderOf

-- A general oracle may return a representation of 1 with s = 0.
#check AntStatements.Ch11.representation_oracle_actual_reduction
