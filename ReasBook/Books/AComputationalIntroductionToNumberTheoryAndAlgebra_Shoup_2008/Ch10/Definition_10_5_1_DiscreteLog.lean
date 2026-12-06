/-
Authors: Yankun Wang
-/

module

public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch10.Notation_10_5_1
public import Mathlib.GroupTheory.OrderOfElement

/-!
# Definition 10.5.1: the integer discrete logarithm `log_γ α`

Source (Shoup, §10.5 / book §11): for a prime `p`, `Z_p^*` is cyclic of order `p - 1`, so there is a
generator `γ ∈ Z_p^*` with each `α ∈ Z_p^*` written uniquely as `α = γ ^ x`, `0 ≤ x < p - 1`; the
integer `x` is the *discrete logarithm* of `α` to the base `γ`, written `log_γ α`. More generally,
if `γ` generates a subgroup `G` of `Z_p^*` of order `q` (`q ∣ (p - 1)`) and `α ∈ G`, then `log_γ α`
is the unique integer `x` with `0 ≤ x < q` and `α = γ ^ x`. In this chapter `log_γ α` is viewed as
an integer.

This module owns the chapter's reusable integer-valued owner `Ch10.discreteLog` in the general form
stated by the source (arbitrary base `γ : G` of finite order dividing `q`, `α` in `⟨γ⟩`). It is
defined from the existing canonical `ℤ_q`-valued owner `Ch10.logZMod` through `ZMod.val`, so the
canonical representative `0 ≤ x < q` is explicit and no fresh witness choice is introduced.

Statements only; every deferred proof body is exactly `:= sorry`.
-/

@[expose] public section

namespace Ch10

variable {G : Type*} [Group G]

/-- Definition 10.5.1: the integer discrete logarithm `log_γ α` of `α` to the base `γ`. For a
base `γ : G` of finite order dividing `q` (`h : orderOf γ ∣ q`) and `α ∈ ⟨γ⟩` (`hα`), it is the
canonical integer representative `0 ≤ x < q` of `Ch10.logZMod γ q h α hα ∈ ℤ_q`. Its defining
properties `γ ^ discreteLog = α` and `discreteLog < q`, together with uniqueness, are `_spec` and
`_unique`. -/
noncomputable def discreteLog (γ : G) (q : ℕ) (h : orderOf γ ∣ q) (α : G)
    (hα : α ∈ Subgroup.zpowers γ) : ℕ :=
  (Ch10.logZMod γ q h α hα).val

/-- Defining property of `Ch10.discreteLog`: the source's `α = γ ^ x` with `0 ≤ x < q`. The integer
`discreteLog γ q h α hα` satisfies `γ ^ discreteLog γ q h α hα = α` and lies in the range
`discreteLog γ q h α hα < q`. -/
theorem discreteLog_spec (γ : G) (q : ℕ) (h : orderOf γ ∣ q) (α : G)
    (hα : α ∈ Subgroup.zpowers γ) (hq : 0 < q) :
    γ ^ discreteLog γ q h α hα = α ∧ discreteLog γ q h α hα < q :=
  sorry

/-- Uniqueness of `Ch10.discreteLog`: it is the source's *unique* integer `x` with `0 ≤ x < q` and
`α = γ ^ x`. Any natural `x` with `γ ^ x = α` and `x < q` equals `discreteLog γ q h α hα`. -/
theorem discreteLog_unique (γ : G) (q : ℕ) (h : orderOf γ ∣ q) (α : G)
    (hα : α ∈ Subgroup.zpowers γ) (hord : orderOf γ = q) {x : ℕ} (hx : γ ^ x = α) (hxq : x < q) :
    x = discreteLog γ q h α hα :=
  sorry

/-- Characterization of `Ch10.discreteLog`: `x` is `log_γ α` exactly when `γ ^ x = α` and
`x < q`. Combines the defining property `_spec` with uniqueness `_unique` into an `↔` for later
rewrite/solve use. -/
theorem discreteLog_eq_iff (γ : G) (q : ℕ) (h : orderOf γ ∣ q) (α : G)
    (hα : α ∈ Subgroup.zpowers γ) (hord : orderOf γ = q) (x : ℕ) :
    x = discreteLog γ q h α hα ↔ γ ^ x = α ∧ x < q :=
  sorry

/-- Bridge from the integer view `Ch10.discreteLog` to the `ℤ_q` owner `Ch10.logZMod`: casting the
discrete logarithm to `ZMod q` recovers `Ch10.logZMod γ q h α hα`. This is the source's remark that
`log_γ α` may equivalently be viewed as an element of `ℤ_q`. -/
theorem discreteLog_eq_logZMod_val (γ : G) (q : ℕ) (h : orderOf γ ∣ q) (α : G)
    (hα : α ∈ Subgroup.zpowers γ) (hq : 0 < q) :
    (discreteLog γ q h α hα : ZMod q) = Ch10.logZMod γ q h α hα :=
  sorry

end Ch10
