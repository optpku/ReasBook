/-
Authors: Yankun Wang
-/

module

public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch10.Definition_10_5_1
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch10.Definition_10_5_1_DiscreteLog

/-!
# Remark 10.5.2: the general discrete logarithm in a subgroup of `Z_p^*`

Source (Shoup, §10.5 / book §11): "More generally, if `γ` generates a subgroup `G` of `Z_p^*` of
order `q`, where `q ∣ (p - 1)`, and `α ∈ G`, then `log_γ α` is defined to be the unique integer `x`
with `0 ≤ x < q` and `α = γ ^ x`."

This remark introduces no new object. The chapter's integer-valued owner `Ch10.discreteLog`
(Definition 10.5.1, sibling module `Ch10.Definition_10_5_1_DiscreteLog`) is already stated in the
general form `γ : G`, `h : orderOf γ ∣ q`, `α ∈ Subgroup.zpowers γ` (that is, `G = ⟨γ⟩`). The item
contributes the source-facing existence-and-uniqueness of that integer logarithm and its
`Z_p^*` specialization, by reuse of the canonical `_spec`/`_unique` API.

The general clause requires the source's order condition `h : orderOf γ ∣ q` (the subgroup `⟨γ⟩`
has order `q`). Uniqueness genuinely needs it: in `(ZMod 5)ˣ` the base `γ = 1`, `q = 6`,
`α = 1` admits both `x = 0` and `x = 1` with `x < q` and `γ ^ x = α`, so the claim would fail
without the order hypothesis.

Statements only; every deferred proof body is exactly `:= sorry`.
-/

@[expose] public section

namespace Ch10

variable {G : Type*} [Group G]

/-- Remark 10.5.2 (1): the general clause. In a group, let `γ` generate a cyclic subgroup
`Subgroup.zpowers γ` (`hα : α ∈ Subgroup.zpowers γ` encodes `α ∈ G`) whose order divides `q`
(`h : orderOf γ ∣ q`, the source condition that `G` has order `q`). Then every `α ∈ G` has a
unique exponent `x` with `x < q` and `α = γ ^ x`; with `x : ℕ`, the source bound `0 ≤ x < q` is
automatic. The witness is the integer logarithm `Ch10.discreteLog γ q h α hα`, whose properties
and uniqueness are `Ch10.discreteLog_spec` and `Ch10.discreteLog_unique`. -/
theorem discreteLog_existsUnique (γ : G) (q : ℕ) (h : orderOf γ ∣ q)
    (hq : 0 < q) (hord : orderOf γ = q) (α : G)
    (hα : α ∈ Subgroup.zpowers γ) :
    ∃! x : ℕ, x < q ∧ γ ^ x = α :=
  sorry

/-- Remark 10.5.2 (2): the source's concrete setting `G ≤ Z_p^* = (ZMod p)ˣ`. Let `γ` generate a
subgroup `G` of `Z_p^*` of order `q`, where `0 < q` and `q ∣ p - 1` (`hdvd`), and let `α ∈ G`. Then
`log_γ α` is the unique integer `x` with `0 ≤ x < q` and `α = γ ^ x`. The subgroup `G` is
`Subgroup.zpowers γ` and the order datum is `q = orderOf γ` (`hord`); the source's case
`G = Z_p^*` is `q = p - 1`. The concrete witness is
`Ch10.discreteLog γ q (hord ▸ dvd_rfl) α hα`, whose properties are `Ch10.discreteLog_spec`
and `Ch10.discreteLog_unique`. -/
theorem zmodUnits_discreteLog_existsUnique {p q : ℕ} (hp : p.Prime) (hq : 0 < q)
    (hdvd : q ∣ p - 1) {γ : (ZMod p)ˣ} (hord : q = orderOf γ) (α : (ZMod p)ˣ)
    (hα : α ∈ Subgroup.zpowers γ) :
    ∃! x : ℕ, x < q ∧ γ ^ x = α :=
  sorry

end Ch10
