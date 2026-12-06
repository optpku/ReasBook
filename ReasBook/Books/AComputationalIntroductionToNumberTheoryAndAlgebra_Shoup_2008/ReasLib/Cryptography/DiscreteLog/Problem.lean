/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yankun Wang
-/

module

public import Mathlib.Data.ZMod.Units
public import Mathlib.GroupTheory.OrderOfElement
public import Mathlib.RingTheory.ZMod.UnitsCyclic

/-!
# The discrete-logarithm problem

Fix a prime `p`, a subgroup `⟨γ⟩ ≤ (ZMod p)ˣ` of order `q > 1`, and a target `α ∈ ⟨γ⟩`. This is
the data needed to pose the discrete-logarithm problem: find an exponent `x` with `γ ^ x = α`.
The tuple `(p, q, γ, α)` together with the side conditions that `p` is prime, `1 < q`,
`orderOf γ = q` and `α ∈ ⟨γ⟩` is bundled in the structure `DiscreteLogProblem`; the generator and
the order are explicit noncanonical choices, so this is a structure in `Type` rather than a class.
-/

public section

namespace ReasLib.DiscreteLog

/-- A discrete-log view of a multiplicative setting: a prime `p`, a base `γ ∈ (ZMod p)ˣ` whose
cyclic subgroup has order `q > 1`, and a target `α` lying in that subgroup. -/
structure DiscreteLogProblem where
  /-- The prime `p`, so that the ambient group is `(ZMod p)ˣ`. -/
  p : ℕ
  /-- The primality of `p`. -/
  hp : p.Prime
  /-- The order `q` of the subgroup `⟨γ⟩`. -/
  q : ℕ
  /-- The condition `q > 1`. -/
  hq : 1 < q
  /-- The base `γ ∈ (ZMod p)ˣ`. -/
  γ : (ZMod p)ˣ
  /-- The order condition `orderOf γ = q`. -/
  horder : orderOf γ = q
  /-- The target `α ∈ (ZMod p)ˣ`. -/
  α : (ZMod p)ˣ
  /-- The membership condition `α ∈ ⟨γ⟩`. -/
  hmem : α ∈ Subgroup.zpowers γ

/-- The discrete-log problem determined by a prime `p`, an order `q > 1`, a base `γ` of order `q`,
and a target `α` in `⟨γ⟩`. -/
def DiscreteLogProblem.mkProblem (p : ℕ) (hp : p.Prime) (q : ℕ) (hq : 1 < q)
    (γ α : (ZMod p)ˣ) (horder : orderOf γ = q) (hmem : α ∈ Subgroup.zpowers γ) :
    DiscreteLogProblem where
  p := p
  hp := hp
  q := q
  hq := hq
  γ := γ
  horder := horder
  α := α
  hmem := hmem

/-- The order of the base divides the order of the cyclic subgroup it generates. -/
theorem DiscreteLogProblem.orderOf_dvd_q (P : DiscreteLogProblem) :
    orderOf P.γ ∣ P.q :=
  sorry

end ReasLib.DiscreteLog

end
