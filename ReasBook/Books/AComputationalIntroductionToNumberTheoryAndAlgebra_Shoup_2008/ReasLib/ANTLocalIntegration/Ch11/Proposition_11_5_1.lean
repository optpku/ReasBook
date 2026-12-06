/-
Authors: Yankun Wang
-/

module

public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch11.Definition_11_5_1
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch11.Definition_11_5_2_BetaSequence
public import Mathlib.Data.ZMod.Units
public import Mathlib.GroupTheory.OrderOfElement

/-!
# Proposition 11.5.1 (§11.2.5): the step function and the heuristic random-function assumption

See Shoup, *A Computational Introduction to Number Theory and Algebra* (2008), PDF p. 351.





The passage then settles the §11.2.5 setup: `p` prime, `q` prime with `q ∣ p − 1`, `γ ∈ Z_p^*`
generating a subgroup `G ≤ Z_p^*` of order `q`, `α ∈ G`, `F : G → {0, …, q − 1}`, and
`H : G → G` sending `β` to `β·α·γ^{F(β)}`.

The two opening sentences are methodological: they name no mathematical object, quantifier, or
conclusion (no distribution is fixed here; the uniform law on `G → Fin q` belongs to Exercise 11.8),
so they are recorded in prose and not as a Lean assertion. The formal content of the passage is the
defining equation of `H`, owned by `DiscreteLog.source_step` (Definition 11.5.1); the labeled
theorem below states it at the exact §11.2.5 setup.

Statements only; the deferred proof body is exactly `:= sorry`.
-/

@[expose] public section

namespace DiscreteLog

/-- Proposition 11.5.1 (§11.2.5): with `p` prime, `q` prime dividing `p − 1`, and `γ : (ZMod p)ˣ`
of order `q`, for every `α` in the subgroup `G := Subgroup.zpowers γ` and every function
`F : G → Fin q` (the source's `{0, …, q − 1}`), the step function `H` of the passage satisfies
`H(β) = β·α·γ^{F(β)}`, read in `Z_p^* = (ZMod p)ˣ`. The heuristic assumption that `F` behaves like a
random function is not needed for this equation and is not formalized here. -/
theorem proposition_11_5_1_stepFunction
    {p q : ℕ} [Fact p.Prime] [Fact q.Prime] (hq : q ∣ p - 1)
    (γ : (ZMod p)ˣ) (hord : orderOf γ = q)
    (α : Subgroup.zpowers γ) (F : Subgroup.zpowers γ → Fin q) (β : Subgroup.zpowers γ) :
    (source_step (Subgroup.zpowers γ) (Subgroup.mem_zpowers γ) α F β : (ZMod p)ˣ) =
      (β : (ZMod p)ˣ) * (α : (ZMod p)ˣ) * γ ^ (F β).val :=
  sorry

/- Canonical reuse anchors for the §11.2.5 step function: the step function `H` on the subgroup
`Subgroup.zpowers γ`, its ambient-value bridge, the generic foundation owner, the orbit of
Definition 11.5.2, and the generated subgroup. -/
#check @source_step
#check @source_step_coe
#check @stepFunction
#check @betaSequence
#check @Subgroup.zpowers

end DiscreteLog
