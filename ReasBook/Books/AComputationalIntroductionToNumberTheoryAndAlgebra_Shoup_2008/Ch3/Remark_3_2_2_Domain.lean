/-
Authors: Yankun Wang
-/

module

public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch3.Definition_3_2_2

/-!
# Remark 3.2.2: the degenerate "entire domain" filter

`Asymptotics.domainFilter X` is the filter under which "eventually" means "throughout the entire
domain `X`". The asymptotic relations `IsBigO`, `IsBigOmega`, and `IsThetaWithin` already accept an
arbitrary filter, so reading the notations on a domain without an asymptotic process is the
specialization to `domainFilter X`; the directed lemmas below rewrite that reading into the source's
pointwise inequalities.
-/

open Filter Asymptotics

namespace Asymptotics

public section

/-- The filter under which `∀ᶠ x in domainFilter α, p x` means that `p x` holds for every `x`:
the degenerate filter `⊤`. This is the owner for "throughout the entire domain" in Remark 3.2.2. -/
def domainFilter (α : Type u) : Filter α := ⊤

/-- Spec lemma for `domainFilter`: a property holds eventually along `domainFilter α` exactly when
it holds at every point of the domain. -/
theorem eventually_domainFilter_iff {α : Type u} (p : α → Prop) :
    (∀ᶠ x in domainFilter α, p x) ↔ ∀ x, p x :=
  sorry

/-- Domain-wide form of big-`O`: for everywhere positive `g`, `f =O[domainFilter X] g` holds exactly
when some positive `c` satisfies `|f x| ≤ c * g x` for every `x` in the domain. Positivity of `g`
identifies the norm `‖g x‖` with `g x`. -/
theorem isBigO_domainFilter_iff {X : Type u} (f g : X → ℝ) (hg : ∀ x, 0 < g x) :
    f =O[domainFilter X] g ↔ ∃ c, 0 < c ∧ ∀ x, |f x| ≤ c * g x :=
  sorry

/-- Domain-wide form of big-`Ω`: `IsBigOmega (domainFilter X) f g` holds exactly when some positive
`c` satisfies `c * g x ≤ f x` for every `x` in the domain. -/
theorem isBigOmega_domainFilter_iff {X : Type u} (f g : X → ℝ) :
    IsBigOmega (domainFilter X) f g ↔ ∃ c, 0 < c ∧ ∀ x, c * g x ≤ f x :=
  sorry

/-- Domain-wide form of big-`Θ`: `IsThetaWithin (domainFilter X) f g` holds exactly when positive
constants `c`, `d` satisfy `c * g x ≤ f x` and `f x ≤ d * g x` for every `x` in the domain. -/
theorem isThetaWithin_domainFilter_iff {X : Type u} (f g : X → ℝ) :
    IsThetaWithin (domainFilter X) f g ↔
      ∃ c d, 0 < c ∧ 0 < d ∧ ∀ x, c * g x ≤ f x ∧ f x ≤ d * g x :=
  sorry

end

end Asymptotics
