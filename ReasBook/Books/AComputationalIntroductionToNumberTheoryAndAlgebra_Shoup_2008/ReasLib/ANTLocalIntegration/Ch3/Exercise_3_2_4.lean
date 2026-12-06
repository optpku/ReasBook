/-
Authors: Yankun Wang
-/

module

public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch3.Definition_3_2_2
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch3.Definition_3_2_3
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch3.Definition_3_2_4

/-!
# Exercise 3.2.4 (printed Exercise 3.4)

An eventual bound `f(x) ≤ c + d*g(x)` implies a one-sided bound by a positive multiple of g
when `g = Ω(1)`. The absolute-value Big-O conclusion also needs an eventual lower bound,
for example `0 ≤ f(x)`. The printed hypotheses alone permit `f(x) = -x` and `g(x) = 1`.
-/

open Filter Asymptotics

namespace Asymptotics

public section

theorem IsBigO.eventually_bounded_of_eventually_le_const_add_smul [LinearOrder α] [Nonempty α]
    (f g : α → ℝ) {c d : ℝ} (hc : 0 < c) (hd : 0 < d)
    (hgΩ : IsBigOmega atTop g (fun _ : α ↦ (1 : ℝ)))
    (hle : ∀ᶠ x in atTop, f x ≤ c + d * g x) :
    ∃ C, 0 < C ∧ f ≤ᶠ[atTop] fun x ↦ C * g x :=
  sorry

theorem isBigO_of_eventually_le_const_add_smul_of_isBigOmega_one [LinearOrder α] [Nonempty α]
    (f g : α → ℝ) {c d : ℝ} (hc : 0 < c) (hd : 0 < d)
    (hgΩ : IsBigOmega atTop g (fun _ : α ↦ (1 : ℝ)))
    (hf : ∀ᶠ x in atTop, 0 ≤ f x) (hle : ∀ᶠ x in atTop, f x ≤ c + d * g x) :
    f =O[atTop] g :=
  sorry

end

end Asymptotics
