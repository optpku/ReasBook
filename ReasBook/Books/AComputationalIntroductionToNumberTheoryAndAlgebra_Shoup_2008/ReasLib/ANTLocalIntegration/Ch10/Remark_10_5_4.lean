/-
Authors: Yankun Wang
-/

module

public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch10.Notation_10_5_1

/-!
# Remark 10.5.4: the discrete logarithm `log_γ α` is viewed as an integer

Source (Shoup, §10.5 / book §11): with `γ` generating a subgroup `G ≤ Z_p^*` of order `q` and
`α ∈ G`, the discrete logarithm `log_γ α` is the unique integer `x` with `0 ≤ x < q` and
`α = γ ^ x`. The sibling item Notation 10.5.1 (`Ch10.logZMod`, `Ch10.powZMod`) records that in some
situations one prefers to view `log_γ α` as an element of `ℤ_q`; this remark instead pins the
convention used throughout the chapter: "however, in this chapter, we shall view `log_γ α` as an
integer."

Concretely, the integer `Ch10.logNat γ q h α hα : ℕ` is the canonical representative
`(logZMod γ q h α hα).val` in the range `[0, q)`, defined explicitly from the already-owned class
view so that no witness is hidden. Its defining property `γ ^ x = α` together with the range bound
and the bridges to the class view (`logNat_cast_zmod`) and to the exponentiation
(`logNat_powZMod`) are recorded as companion facts.

Statements only; every deferred proof body is exactly `:= sorry`.
-/

@[expose] public section

namespace Ch10

variable {G : Type*} [Group G]

/-- Remark 10.5.4: the discrete logarithm `log_γ α` viewed as an integer. For a generator-like
element `γ : G` of finite order dividing `q` (`h : orderOf γ ∣ q`) and `α` in the subgroup generated
by `γ` (`hα : α ∈ Subgroup.zpowers γ`), the integer logarithm `logNat γ q h α hα : ℕ` is the
canonical representative `(logZMod γ q h α hα).val` in the range `[0, q)`, i.e. the source's unique
integer `x` with `α = γ ^ x` and `0 ≤ x < q`. -/
noncomputable def logNat (γ : G) (q : ℕ) (h : orderOf γ ∣ q) (α : G)
    (hα : α ∈ Subgroup.zpowers γ) : ℕ :=
  (logZMod γ q h α hα).val

/-- Defining property of the integer logarithm: `γ ^ (logNat γ q h α hα) = α`, and the value lies in
the source's range `0 ≤ x < q`. This is the "unique integer `x` with `0 ≤ x < q` and `α = γ ^ x`"
clause of Remark 10.5.4. -/
theorem logNat_spec (γ : G) (q : ℕ) (h : orderOf γ ∣ q) (α : G)
    (hα : α ∈ Subgroup.zpowers γ) (hq : 0 < q) :
    γ ^ (logNat γ q h α hα) = α ∧ logNat γ q h α hα < q :=
  sorry

/-- Range bound of the integer logarithm: for `0 < q`, the integer `logNat γ q h α hα` lies in
`[0, q)`. This isolates the source's `x < q` condition (the lower bound is automatic for `ℕ`). -/
theorem logNat_lt (γ : G) (q : ℕ) (h : orderOf γ ∣ q) (α : G)
    (hα : α ∈ Subgroup.zpowers γ) (hq : 0 < q) :
    logNat γ q h α hα < q :=
  sorry

/-- Bridge between the two views of the discrete logarithm: the integer `logNat γ q h α hα`,
regarded in `ℤ_q`, is the class-view logarithm `logZMod γ q h α hα`. This is the precise comparison
between the integer convention of Remark 10.5.4 and the `ℤ_q` convention of Notation 10.5.1. -/
theorem logNat_cast_zmod (γ : G) (q : ℕ) (h : orderOf γ ∣ q) (α : G)
    (hα : α ∈ Subgroup.zpowers γ) (hq : 0 < q) :
    (logNat γ q h α hα : ZMod q) = logZMod γ q h α hα :=
  sorry

/-- The integer logarithm recovers `α` through the canonical exponentiation: applying
`powZMod γ q h : ZMod q → G` to `logNat γ q h α hα` gives back `α`. This is the integer-level form
of `α = γ ^ x`. -/
theorem logNat_powZMod (γ : G) (q : ℕ) (h : orderOf γ ∣ q) (α : G)
    (hα : α ∈ Subgroup.zpowers γ) (hq : 0 < q) :
    powZMod γ q h (logNat γ q h α hα) = α :=
  sorry

end Ch10

/-! Canonical-reuse anchors: the integer logarithm and the class view it refines. -/
#check @Ch10.logNat
#check @Ch10.logZMod
#check @Ch10.powZMod
