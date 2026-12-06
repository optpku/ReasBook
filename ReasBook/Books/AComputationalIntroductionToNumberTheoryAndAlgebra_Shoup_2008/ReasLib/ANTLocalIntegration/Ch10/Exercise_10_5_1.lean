/-
Authors: Yankun Wang
-/

module

public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch10.Definition_10_5_1
public import Mathlib.GroupTheory.SpecificGroups.Cyclic.Basic

/-!
# Exercise 10.5.1: finding generators and discrete logarithms in `Z_p^*`

Source (Shoup §10.5, book §11): for a prime `p`, `Z_p^* = (ZMod p)ˣ` is cyclic of order `p - 1`,
so there is a generator `γ`; given `γ` and `α ∈ Z_p^*`, `log_γ α` is the unique integer `x`
with `0 ≤ x < p - 1` and `α = γ ^ x`. The passage then discusses the computational problems of
efficiently finding `γ` and of computing `log_γ α`; it states no algorithm, cost model, or
efficiency bound, so none is formalized here.

The generator hypothesis is the canonical `Subgroup.zpowers γ = ⊤` and the integer logarithm
owner is `Ch10.discreteLog`; the labelled statements are thin bridges to
`ZMod.isCyclic_units_prime`, `IsCyclic.exists_generator`, `Ch10.discreteLog_spec`, and
`Ch10.discreteLog_unique`.

Statements only; every deferred proof body is exactly `:= sorry`.
-/

@[expose] public section

namespace Ch10

/-- Exercise 10.5.1 (1): for a prime `p`, the unit group `Z_p^* = (ZMod p)ˣ` is cyclic. -/
theorem exercise_10_5_1_units_isCyclic (p : ℕ) (hp : p.Prime) :
    IsCyclic (ZMod p)ˣ :=
  sorry

/-- Exercise 10.5.1 (2): for a prime `p`, the unit group `Z_p^* = (ZMod p)ˣ` has a generator `γ`,
i.e. some `γ` with `Subgroup.zpowers γ = ⊤`. -/
theorem exercise_10_5_1_exists_generator (p : ℕ) (hp : p.Prime) :
    ∃ γ : (ZMod p)ˣ, Subgroup.zpowers γ = ⊤ :=
  sorry

/-- Exercise 10.5.1 (3): for a prime `p`, any generator `γ` of `Z_p^*` has order `p - 1`, the
order `|Z_p^*|` of the unit group. -/
theorem exercise_10_5_1_generator_order (p : ℕ) (hp : p.Prime) (γ : (ZMod p)ˣ)
    (hgen : Subgroup.zpowers γ = ⊤) :
    orderOf γ = p - 1 :=
  sorry

/-- Exercise 10.5.1 (4): for a prime `p`, a generator `γ` of `Z_p^*`, and `α ∈ Z_p^*`, the
discrete logarithm `log_γ α = Ch10.discreteLog γ (p - 1) _ α _` satisfies `α = γ ^ log_γ α`,
i.e. `γ ^ log_γ α = α`. -/
theorem exercise_10_5_1_log_pow (p : ℕ) (hp : p.Prime) (γ : (ZMod p)ˣ)
    (hgen : Subgroup.zpowers γ = ⊤) (α : (ZMod p)ˣ) :
    γ ^ discreteLog γ (p - 1) (zmodUnits_orderOf_dvd hp hgen) α
        (hgen.symm ▸ Subgroup.mem_top α) = α :=
  sorry

/-- Exercise 10.5.1 (5): for a prime `p`, a generator `γ` of `Z_p^*`, and `α ∈ Z_p^*`, the
discrete logarithm `log_γ α = Ch10.discreteLog γ (p - 1) _ α _` lies in the source range
`0 ≤ log_γ α < p - 1`. -/
theorem exercise_10_5_1_log_lt (p : ℕ) (hp : p.Prime) (γ : (ZMod p)ˣ)
    (hgen : Subgroup.zpowers γ = ⊤) (α : (ZMod p)ˣ) :
    discreteLog γ (p - 1) (zmodUnits_orderOf_dvd hp hgen) α (hgen.symm ▸ Subgroup.mem_top α) <
      p - 1 :=
  sorry

/-- Exercise 10.5.1 (6): uniqueness of `log_γ α` in `Z_p^*`: if `γ ^ x = α` and `x < p - 1`,
then `x = log_γ α`. -/
theorem exercise_10_5_1_log_unique (p : ℕ) (hp : p.Prime) (γ : (ZMod p)ˣ)
    (hgen : Subgroup.zpowers γ = ⊤) (α : (ZMod p)ˣ) {x : ℕ}
    (hx : γ ^ x = α) (hxq : x < p - 1) :
    x = discreteLog γ (p - 1) (zmodUnits_orderOf_dvd hp hgen) α
          (hgen.symm ▸ Subgroup.mem_top α) :=
  sorry

end Ch10

/-! Canonical-reuse anchors for this item. -/
#check @ZMod.isCyclic_units_prime
#check @IsCyclic.exists_generator
#check @ZMod.card_units
#check @Ch10.discreteLog
#check @Ch10.discreteLog_spec
#check @Ch10.discreteLog_unique
#check @Ch10.zmodUnits_orderOf_dvd
