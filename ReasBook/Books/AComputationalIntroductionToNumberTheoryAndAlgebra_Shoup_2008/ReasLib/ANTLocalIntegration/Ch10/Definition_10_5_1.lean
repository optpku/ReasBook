/-
Authors: Yankun Wang
-/

module

public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch10.Definition_10_5_1_DiscreteLog
public import Mathlib.RingTheory.ZMod.UnitsCyclic

/-!
# Definition 10.5.1: the discrete logarithm `log_γ α`

Source (Shoup, §10.5 / book §11): "for a prime `p`, `Z_p^*` is a cyclic group of order `p - 1`.
This means that there exists a generator `γ ∈ Z_p^*`, such that each `α ∈ Z_p^*` can be written
uniquely as `α = γ ^ x`, where `x` is an integer with `0 ≤ x < p - 1`; the integer `x` is called the
discrete logarithm of `α` to the base `γ`, and is denoted `log_γ α`." More generally, "if `γ`
generates a subgroup `G` of `Z_p^*` of order `q`, where `q ∣ (p - 1)`, and `α ∈ G`, then `log_γ α`
is defined to be the unique integer `x` with `0 ≤ x < q` and `α = γ ^ x`." The source adds that
`log_γ α` may also be viewed as an element of `ℤ_q`, but "in this chapter, we shall view `log_γ α`
as an integer."

The general integer-valued owner `log_γ α` is `Ch10.discreteLog` from the sibling foundation module
`Ch10.Definition_10_5_1_DiscreteLog` (with companions `discreteLog_spec`, `discreteLog_unique`,
`discreteLog_eq_iff`, and the `ℤ_q` bridge `discreteLog_eq_logZMod_val`). The source's concrete
`Z_p^* = (ZMod p)ˣ` with `q = p - 1` is recovered here by the specialization bridges below.

Statements only; every deferred proof body is exactly `:= sorry`.
-/

@[expose] public section

namespace Ch10

variable {G : Type*} [Group G]

/-- The source's general statement of Definition 10.5.1: `log_γ α` is the unique integer `x` with
`0 ≤ x < q` and `α = γ ^ x`. Exposes the defining relation, the range, and the uniqueness of
`Ch10.discreteLog` together. -/
theorem discreteLog_isUnique (γ : G) (q : ℕ) (h : orderOf γ ∣ q) (α : G)
    (hα : α ∈ Subgroup.zpowers γ) (hq : 0 < q) (hord : orderOf γ = q) :
    (γ ^ discreteLog γ q h α hα = α ∧ discreteLog γ q h α hα < q) ∧
      ∀ x : ℕ, γ ^ x = α → x < q → x = discreteLog γ q h α hα :=
  ⟨Ch10.discreteLog_spec γ q h α hα hq,
    fun x hx hxq ↦ Ch10.discreteLog_unique γ q h α hα hord hx hxq⟩

/-- The source's concrete setting `Z_p^* = (ZMod p)ˣ` with `q = p - 1`: for a prime `p` and a
generator `γ` of `Z_p^*` (recorded as `Subgroup.zpowers γ = ⊤`), the order `p - 1` divides itself,
discharging the divisibility hypothesis of `Ch10.discreteLog`. -/
theorem zmodUnits_orderOf_dvd {p : ℕ} (hp : p.Prime) {γ : (ZMod p)ˣ}
    (hgen : Subgroup.zpowers γ = ⊤) :
    orderOf γ ∣ p - 1 :=
  sorry

/-- Definition 10.5.1 specialized to the source's `Z_p^*`: for a prime `p`, a generator `γ` of
`Z_p^*` (so `q = p - 1`), and `α ∈ Z_p^*`, `log_γ α` is the unique integer `x` with `0 ≤ x < p - 1`
and `α = γ ^ x`, here `Ch10.discreteLog γ (p - 1) _ α _`. -/
theorem zmodUnits_log_spec {p : ℕ} (hp : p.Prime) {γ : (ZMod p)ˣ}
    (hgen : Subgroup.zpowers γ = ⊤) (α : (ZMod p)ˣ) (hα : α ∈ Subgroup.zpowers γ) :
    γ ^ discreteLog γ (p - 1) (zmodUnits_orderOf_dvd hp hgen) α hα = α ∧
      discreteLog γ (p - 1) (zmodUnits_orderOf_dvd hp hgen) α hα < p - 1 ∧
      ∀ x : ℕ, γ ^ x = α → x < p - 1 → x = discreteLog γ (p - 1) (zmodUnits_orderOf_dvd hp hgen) α hα :=
  sorry

end Ch10

/-! Canonical-reuse anchors for this definition item. -/
#check @Subgroup.zpowers
#check @Subgroup.mem_zpowers_iff
#check @orderOf
#check @IsOfFinOrder.pow_eq_pow_iff_modEq
#check @ZMod.isCyclic_units_prime
#check @Ch10.logZMod
#check @Ch10.powZMod
#check @Ch10.discreteLog
