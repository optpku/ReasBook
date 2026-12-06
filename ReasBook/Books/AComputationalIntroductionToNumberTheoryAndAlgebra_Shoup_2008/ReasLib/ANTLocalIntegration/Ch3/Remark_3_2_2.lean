/-
Authors: Yankun Wang
-/

module

public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch3.Definition_3_2_2
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch3.Remark_3_2_2_Domain

/-!
# Remark 3.2.2: big-`O`, big-`Ω`, big-`Θ` on an arbitrary domain

The source extends the notation `O`, `Ω`, `Θ` to functions on an arbitrary domain `X` — including
several independent variables or a set with no natural ordering — by requiring the relevant
inequalities to hold throughout the entire domain (no limit, no eventual tail). The relation owners
`Asymptotics.IsBigO`, `Asymptotics.IsBigOmega`, and `Asymptotics.IsThetaWithin` are already generic
in a filter; the "throughout the domain" reading is their specialization to the named filter
`Asymptotics.domainFilter X`, whose spec lemma `eventually_domainFilter_iff` identifies eventual
truth with truth at every point.

`#check`-only examples for the two source situations:

* functions of several independent variables, `X = ℕ × ℕ`;
* a domain with no natural ordering, `X = Finset (Fin 3)`.
-/
#check (fun p : ℕ × ℕ ↦ (p.1 : ℝ)) =O[Asymptotics.domainFilter (ℕ × ℕ)]
  (fun p : ℕ × ℕ ↦ (p.1 + p.2 : ℝ))
#check Asymptotics.IsThetaWithin (Asymptotics.domainFilter (Finset (Fin 3)))
  (fun _ : Finset (Fin 3) ↦ (1 : ℝ)) (fun _ : Finset (Fin 3) ↦ (1 : ℝ))

open Filter Asymptotics

namespace Asymptotics

public section

/-- Remark 3.2.2 (1): on an arbitrary domain `X`, big-`O` in the domain-wide reading
`=O[domainFilter X]` holds exactly when some positive `c` satisfies `|f x| ≤ c * g x` for every
`x` in the domain. -/
theorem remark3_2_2_bigO_domain {X : Type u} (f g : X → ℝ) (hg : ∀ x, 0 < g x) :
    f =O[domainFilter X] g ↔ ∃ c, 0 < c ∧ ∀ x, |f x| ≤ c * g x :=
  sorry

/-- Remark 3.2.2 (2): on an arbitrary domain `X`, big-`Ω` in the domain-wide reading
`IsBigOmega (domainFilter X)` holds exactly when some positive `c` satisfies `c * g x ≤ f x` for
every `x` in the domain. -/
theorem remark3_2_2_bigOmega_domain {X : Type u} (f g : X → ℝ) :
    IsBigOmega (domainFilter X) f g ↔ ∃ c, 0 < c ∧ ∀ x, c * g x ≤ f x :=
  sorry

/-- Remark 3.2.2 (3): on an arbitrary domain `X`, big-`Θ` in the domain-wide reading
`IsThetaWithin (domainFilter X)` holds exactly when positive `c`, `d` satisfy
`c * g x ≤ f x ≤ d * g x` for every `x` in the domain. -/
theorem remark3_2_2_bigTheta_domain {X : Type u} (f g : X → ℝ) :
    IsThetaWithin (domainFilter X) f g ↔
      ∃ c d, 0 < c ∧ 0 < d ∧ ∀ x, c * g x ≤ f x ∧ f x ≤ d * g x :=
  sorry

end

end Asymptotics
