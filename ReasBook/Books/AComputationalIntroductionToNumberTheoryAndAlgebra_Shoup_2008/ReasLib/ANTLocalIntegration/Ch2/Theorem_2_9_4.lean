/-
Authors: Yankun Wang
-/

module

public import Mathlib.NumberTheory.LegendreSymbol.Basic
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch2.Notation_2_8_1_MthPowers
import all AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch2.Notation_2_8_1_MthPowers

/-!
# Theorem 2.9.4: Euler's criterion for the unit group `Z_p^*`

Source (Shoup, printed as Theorem 2.21, §2.8.1 "Quadratic residues modulo `p`"): let `p` be an odd
prime and `α ∈ Z_p^*`.
(i) `α ^ ((p - 1) / 2) = ± 1`;
(ii) if `α ∈ (Z_p^*)^2` then `α ^ ((p - 1) / 2) = 1`;
(iii) if `α ∉ (Z_p^*)^2` then `α ^ ((p - 1) / 2) = -1`.

Translation dictionary used below: the unit group `Z_p^*` is the bundled unit group `(ZMod p)ˣ`;
`p` odd prime is carried as `[Fact p.Prime]` together with the explicit hypothesis `hpodd : Odd p`;
the set of squares `(Z_p^*)^2` is the project's set of `m`th powers `ZMod.Units.mthPowers p 2`; and
the source's `± 1` is the disjunction `· = 1 ∨ · = -1`.

Mathlib owns the underlying criterion with the exponent `p / 2`, which agrees with the source's
`(p - 1) / 2` at odd `p`: `ZMod.euler_criterion_units` is the square/power biconditional and
`ZMod.pow_div_two_eq_neg_one_or_one` is the sign dichotomy. The labeled entries below are thin,
source-faithful bridges keeping the source's oddness hypothesis and exponent; no new owner is
introduced.
-/

public section

namespace ZMod.Units

/-- Theorem 2.9.4 (1): for an odd prime `p` and a unit `α ∈ Z_p^* = (ZMod p)ˣ`, the power
`α ^ ((p - 1) / 2)` is `1` or `-1`. -/
theorem eulerCriterion_pow_div_two_eq_one_or_neg_one (p : ℕ) [Fact p.Prime] (hpodd : Odd p)
    (α : (ZMod p)ˣ) : α ^ ((p - 1) / 2) = 1 ∨ α ^ ((p - 1) / 2) = -1 :=
  by
    obtain ⟨k, hk⟩ := hpodd
    have he : (p - 1) / 2 = p / 2 := by omega
    rw [he]
    rcases ZMod.pow_div_two_eq_neg_one_or_one p (Units.ne_zero α) with h | h
    · left
      apply Units.ext
      simpa using h
    · right
      apply Units.ext
      simpa using h

/-- Theorem 2.9.4 (2): for an odd prime `p`, a square `α ∈ (Z_p^*)^2` of the unit group has
`α ^ ((p - 1) / 2) = 1`. -/
theorem eulerCriterion_sq_implies_pow_div_two_eq_one (p : ℕ) [Fact p.Prime] (hpodd : Odd p)
    {α : (ZMod p)ˣ} (hα : α ∈ mthPowers p 2) : α ^ ((p - 1) / 2) = 1 :=
  by
    obtain ⟨k, hk⟩ := hpodd
    have he : (p - 1) / 2 = p / 2 := by omega
    rw [he]
    apply (ZMod.euler_criterion_units p α).mp
    change ∃ y : (ZMod p)ˣ, y ^ 2 = α at hα
    simpa only [zpow_ofNat] using hα

/-- Theorem 2.9.4 (3): for an odd prime `p`, a nonsquare unit `α ∉ (Z_p^*)^2` has
`α ^ ((p - 1) / 2) = -1`. -/
theorem eulerCriterion_not_sq_implies_pow_div_two_eq_neg_one (p : ℕ) [Fact p.Prime] (hpodd : Odd p)
    {α : (ZMod p)ˣ} (hα : α ∉ mthPowers p 2) : α ^ ((p - 1) / 2) = -1 :=
  by
    obtain ⟨k, hk⟩ := hpodd
    have he : (p - 1) / 2 = p / 2 := by omega
    rcases eulerCriterion_pow_div_two_eq_one_or_neg_one p ⟨k, hk⟩ α with h | h
    · apply False.elim
      apply hα
      change ∃ y : (ZMod p)ˣ, y ^ 2 = α
      rw [he] at h
      exact (ZMod.euler_criterion_units p α).mpr h
    · exact h

/-- Companion to Theorem 2.9.4, the biconditional form recorded by the source: for an odd prime `p`
and a unit `α ∈ Z_p^*`, `α` is a square, i.e. `α ∈ (Z_p^*)^2 = ZMod.Units.mthPowers p 2`, if and
only if `α ^ ((p - 1) / 2) = 1`. -/
theorem eulerCriterion_sq_iff_pow_div_two_eq_one (p : ℕ) [Fact p.Prime] (hpodd : Odd p)
    (α : (ZMod p)ˣ) : α ∈ mthPowers p 2 ↔ α ^ ((p - 1) / 2) = 1 :=
  by
    obtain ⟨k, hk⟩ := hpodd
    have he : (p - 1) / 2 = p / 2 := by omega
    rw [he]
    change (∃ y : (ZMod p)ˣ, y ^ 2 = α) ↔ _
    exact ZMod.euler_criterion_units p α

end ZMod.Units

/-! Canonical API used by the statements above. -/

#check ZMod.Units.mthPowers
#check ZMod.Units.mem_mthPowers
#check ZMod.euler_criterion_units
#check ZMod.euler_criterion
#check ZMod.pow_div_two_eq_neg_one_or_one

end
