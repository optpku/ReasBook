/-
Authors: Yankun Wang
-/

module

public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.ReasLib.Algebra.Ring.SurjectiveUnit

/-!
# Example 7.6.10: unitality is redundant for a surjective map

Under Definition 7.6.1 a ring homomorphism satisfies (i) additivity, (ii) multiplicativity, and
(iii) unitality `ρ 1_R = 1_{R'}`. If `ρ : R → R'` satisfies (ii) and is surjective, choose
`a` with `ρ a = 1_{R'}`; then
`ρ 1_R = ρ 1_R · 1_{R'} = ρ 1_R · ρ a = ρ (1_R * a) = ρ a = 1_{R'}`,
so clause (iii) is redundant. The reusable statement lives in
`ReasLib/Algebra/Ring/SurjectiveUnit.lean`.
-/

public section

universe u v

namespace Ch7

/- Example 7.6.10: if `ρ : R → R'` satisfies clauses (ii) of Definition 7.6.1 and is surjective,
then clause (iii) holds: `ρ 1_R = 1_{R'}`. -/
#check (ReasLib.Algebra.Ring.map_one_of_surjective :
  ∀ {R R' : Type} [Ring R] [Ring R'] (f : R → R'),
    (∀ x y, f (x * y) = f x * f y) → Function.Surjective f → f 1 = 1)

end Ch7
