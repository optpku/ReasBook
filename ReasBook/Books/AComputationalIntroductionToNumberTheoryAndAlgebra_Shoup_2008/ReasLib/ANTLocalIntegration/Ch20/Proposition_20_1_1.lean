/-
Authors: Yankun Wang
-/

module

public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch20.Proposition_20_1_2

/-!
# Testing irreducibility by gcd's with `X ^ (q ^ k) - X`

For a monic `f ∈ F[X]` of degree `ℓ > 0` over a finite field `F` with `q = Fintype.card F`,
this item records the mathematics behind Algorithm IPT: `f` is irreducible exactly when
every gcd `EuclideanDomain.gcd (X ^ (q ^ k) - X) f` for `k = 1, …, ⌊ℓ/2⌋` is a unit.
The executable test and its correctness theorem live in `Ch20/Algorithm_20_1_1_Ipt`.
-/

open Polynomial

public section

universe u

namespace Ipt

variable {F : Type u} [Field F] [Fintype F]

/-- The source's gcd criterion for a finite-field polynomial `f`: for every positive integer `k`
up to `⌊f.natDegree / 2⌋`, the canonical gcd of `X ^ (q ^ k) - X` and `f` is a unit. -/
noncomputable def gcdCriterion (f : F[X]) : Prop :=
  ∀ k ∈ Finset.Ioc 0 (f.natDegree / 2),
    IsUnit (EuclideanDomain.gcd (X ^ (Fintype.card F) ^ k - X) f)

/-- Spec lemma for `Ipt.gcdCriterion`, spelling out its defining universal statement. -/
theorem gcdCriterion_iff (f : F[X]) :
    gcdCriterion f ↔
      ∀ k ∈ Finset.Ioc 0 (f.natDegree / 2),
        IsUnit (EuclideanDomain.gcd (X ^ (Fintype.card F) ^ k - X) f) := sorry

/-- Proposition 20.1.1: if `f` is irreducible, then `gcd (X ^ (q ^ k) - X) f` is a unit for all
positive integers `k` up to `⌊ℓ/2⌋`, where `ℓ = f.natDegree` and `q = Fintype.card F`. -/
theorem gcd_criterion_of_irreducible {f : F[X]} (hf : f.Monic)
    (hdeg : 0 < f.natDegree) (h : Irreducible f) : gcdCriterion f := sorry

/-- Proposition 20.1.1 (converse): a monic polynomial of positive degree is irreducible if all
gcd's `gcd (X ^ (q ^ k) - X) f` for `k = 1, …, ⌊ℓ/2⌋` are units. -/
theorem irreducible_of_gcd_criterion {f : F[X]} (hf : f.Monic)
    (hdeg : 0 < f.natDegree) (h : gcdCriterion f) : Irreducible f := sorry

/-- Proposition 20.1.1 as a criterion: for a monic `f` of positive degree over a finite field,
`f` is irreducible exactly when every gcd `gcd (X ^ (q ^ k) - X) f` for `k = 1, …, ⌊ℓ/2⌋`
is a unit. -/
theorem irreducible_iff_gcd_criterion {f : F[X]} (hf : f.Monic)
    (hdeg : 0 < f.natDegree) : Irreducible f ↔ gcdCriterion f := sorry

/-- Bridge between Algorithm IPT and the source's literal gcd criterion: the executable verdict
`Ipt.IsIpt f` is `true` exactly when every gcd `gcd (X ^ (q ^ k) - X) f` for `k = 1, …, ⌊ℓ/2⌋`
is a unit. -/
theorem isIpt_eq_true_iff_gcd_criterion {f : F[X]} (hf : f.Monic)
    (hdeg : 0 < f.natDegree) : IsIpt f = true ↔ gcdCriterion f := sorry

end Ipt

end
