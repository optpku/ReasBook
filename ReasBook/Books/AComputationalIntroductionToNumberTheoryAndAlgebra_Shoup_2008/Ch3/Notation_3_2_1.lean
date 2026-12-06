/-
Authors: Yankun Wang
-/

module

public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch3.Definition_3_2_2

/-!
# Notation 3.2.1: Landau symbols read as binary relations

Notation 3.2.1: when one writes `f = O(g)`, the expression `-  = O(·)` is a binary relation
between `f` and `g`, not an ordinary equality; analogously for `f = Ω(g)`, `f = Θ(g)`, and
`f = o(g)`. Mathlib's `Asymptotics` API already formalizes every Landau symbol as such a relation,
so this item introduces no new owner: `f =O[l] g` is `Asymptotics.IsBigO l f g`, `f =o[l] g` is
`Asymptotics.IsLittleO l f g`, `f =Θ[l] g` is `Asymptotics.IsTheta l f g`, `f ~[l] g` is
`Asymptotics.IsEquivalent l f g`, and the source's two-sided `Θ` and one-sided `Ω` bounds are the
project owners `Asymptotics.IsThetaWithin l f g` and `Asymptotics.IsBigOmega l f g`.
-/

open Filter Asymptotics

namespace Asymptotics

public section

/- Notation 3.2.1: each symbol denotes a relation between two explicit functions,
instantiated here at `atTop` for `x → ∞`. -/
#check (fun x : ℝ ↦ x) =O[atTop] (fun x : ℝ ↦ x ^ 2)
#check IsBigO atTop (fun x : ℝ ↦ x) (fun x : ℝ ↦ x ^ 2)
#check IsBigOmega atTop (fun x : ℝ ↦ x ^ 2) (fun x : ℝ ↦ x)
#check IsThetaWithin atTop (fun x : ℝ ↦ x ^ 2) (fun x : ℝ ↦ x ^ 2)
#check (fun x : ℝ ↦ x ^ 2) =Θ[atTop] (fun x : ℝ ↦ x ^ 2)
#check (fun x : ℝ ↦ x) =o[atTop] (fun x : ℝ ↦ x ^ 2)
#check IsLittleO atTop (fun x : ℝ ↦ x) (fun x : ℝ ↦ x ^ 2)

end

end Asymptotics
