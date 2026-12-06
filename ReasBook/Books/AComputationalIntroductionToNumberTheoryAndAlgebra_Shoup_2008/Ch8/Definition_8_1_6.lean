/-
Authors: Yankun Wang
-/

module

public import Mathlib.Probability.ProbabilityMassFunction.Basic

/-!
# Definition 8.1.6: the support of a probability distribution

For a probability distribution `P : Ω → [0, 1]`, the *support* of `P` is the set of sample points
to which `P` assigns nonzero probability, `{ω ∈ Ω : P ω ≠ 0}`.

Mathlib already owns this notion exactly: a probability distribution is a `p : PMF Ω` for an
arbitrary sample space `Ω`, and its support is `PMF.support p`, defined by `p.support = {a | p a ≠ 0}`.
No finiteness hypothesis on `Ω` is needed by `PMF.support`; `[Fintype Ω]` is the finiteness carried by
the distribution owner (Definition 8.1.1), not a requirement of support. The defining `≠ 0` condition
is the library characterization `PMF.mem_support_iff` (`a ∈ p.support ↔ p a ≠ 0`), with positivity
reading `PMF.apply_pos_iff` (`0 < p a ↔ a ∈ p.support`) as a companion. Nonemptiness
`PMF.support_nonempty` records that a probability mass function always has nonempty support. No new
owner, alias, or sibling foundation module is warranted, so the labeled main entry is the canonical
`#check` block below.
-/

/-
Definition 8.1.6. Suppose `P : Ω → [0,1]` is a probability distribution. The support of `P` is
defined to be the set `{ω ∈ Ω : P ω ≠ 0}`. Mathlib's canonical owner is `PMF.support p`, defined as
`{a | p a ≠ 0}`; membership is `PMF.mem_support_iff`, the positivity reading is
`PMF.apply_pos_iff`, and nonemptiness is `PMF.support_nonempty`. A probability distribution is
`p : PMF Ω` for an arbitrary sample space `Ω`; `[Fintype Ω]` is the finiteness carried by the
distribution owner (Definition 8.1.1), not required by `PMF.support`.
-/
#check (PMF.support : {α : Type} → PMF α → Set α)
#check (PMF.mem_support_iff : ∀ {α : Type} (p : PMF α) (a : α), a ∈ p.support ↔ p a ≠ 0)
#check (PMF.apply_pos_iff : ∀ {α : Type} (p : PMF α) (a : α), 0 < p a ↔ a ∈ p.support)
#check (PMF.support_nonempty : ∀ {α : Type} (p : PMF α), p.support.Nonempty)
