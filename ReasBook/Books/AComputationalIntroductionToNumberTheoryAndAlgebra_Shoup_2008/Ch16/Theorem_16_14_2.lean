/-
Authors: Yankun Wang
-/

module

public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch16.Definition_16_14_1_Laurent
public import Mathlib.RingTheory.HahnSeries.Summable

/-!
# Theorem 16.14.2: unit criterion for formal Laurent series

Source (Shoup, §16.8.2; numbered Theorem 16.29 in the passage). Let `g ∈ R⸨X⸩` be nonzero
with `g = ∑ i from m, aᵢ Xⁱ` and `aₘ ∈ R*`. Then `g` has a multiplicative inverse in `R⸨X⸩`.

Translation. Mathlib's `LaurentSeries R` is `HahnSeries ℤ R`; the concrete series is
`LaurentSeries.ofCoeff a h` for a coefficient function `a` vanishing below an integer. The
canonical unit criterion is `HahnSeries.isUnit_iff`, which identifies the unit condition with
`IsUnit` of the leading coefficient; it is reused directly at `Γ = ℤ`. The source theorem is
stated with the explicit coefficient sequence and the fact that `m` is the lowest index at which
`a` does not vanish.
-/

open scoped LaurentSeries HahnSeries

@[expose] public section

namespace LaurentSeries

universe u

/-- A lower bound for the support of a coefficient function makes it vanish below that index. -/
theorem vanishingBelow_of_lowerBounds {R : Type u} [Zero R] (a : ℤ → R) (m : ℤ)
    (hvan : m ∈ lowerBounds (Function.support a)) : VanishingBelow a :=
  by
    exact ⟨m, hvan⟩

/-- Theorem 16.14.2: if `g = ∑ i from m, aᵢ Xⁱ ∈ R⸨X⸩` has a unit lowest coefficient `a m`
(so `a m ∈ R*`, hence `a m ≠ 0` and in particular `g ≠ 0`) and vanishes below the index `m`,
in the sense that `m ∈ lowerBounds (Function.support a)`, then `g` has a multiplicative
inverse in `R⸨X⸩`, i.e. `g` is a unit of `R⸨X⸩`. -/
theorem isUnit_of_isUnit_coeff_min {R : Type u} [CommRing R]
    (a : ℤ → R) (m : ℤ) (hvan : m ∈ lowerBounds (Function.support a))
    (hunit : IsUnit (a m)) {g : LaurentSeries R}
    (hg : g = ofCoeff a (vanishingBelow_of_lowerBounds a m hvan)) : IsUnit g :=
  by
    have hcoeff (i : ℤ) : g.coeff i = a i := by
      rw [hg]
      rfl
    by_cases hm : a m = 0
    · have hz := isUnit_zero_iff.mp (hm ▸ hunit)
      letI : Subsingleton R := subsingleton_of_zero_eq_one hz
      exact isUnit_of_subsingleton g
    have hgm : g.coeff m ≠ 0 := (hcoeff m).symm ▸ hm
    have hne : g ≠ 0 := by
      intro he
      exact hgm (by simp [he])
    have horder : g.order = m := by
      apply le_antisymm (HahnSeries.order_le_of_coeff_ne_zero hgm)
      apply (HahnSeries.le_order_iff_forall hne).2
      intro i hi
      rw [hcoeff]
      by_contra hc
      exact (not_lt_of_ge (hvan hc)) hi
    refine HahnSeries.isUnit_of_isUnit_leadingCoeff_AddUnitOrder ?_
      ⟨⟨g.order, -g.order, add_neg_cancel _, neg_add_cancel _⟩, rfl⟩
    rwa [HahnSeries.leadingCoeff_eq, horder, hcoeff]

/-- The leading coefficient of `ofCoeff a h` is `a m` when `m` is a lower bound of the support
of `a` and `a m` does not vanish. -/
private theorem leadingCoeff_ofCoeff {R : Type u} [CommRing R]
    {a : ℤ → R} {m : ℤ} (hmin : m ∈ lowerBounds (Function.support a)) (hm : a m ≠ 0) :
    HahnSeries.leadingCoeff (ofCoeff a (vanishingBelow_of_lowerBounds a m hmin)) = a m :=
  by
    let g := ofCoeff a (vanishingBelow_of_lowerBounds a m hmin)
    have hcoeff (i : ℤ) : g.coeff i = a i := rfl
    have hgm : g.coeff m ≠ 0 := (hcoeff m).symm ▸ hm
    have hne : g ≠ 0 := by
      intro he
      exact hgm (by simp [he])
    have horder : g.order = m := by
      apply le_antisymm (HahnSeries.order_le_of_coeff_ne_zero hgm)
      apply (HahnSeries.le_order_iff_forall hne).2
      intro i hi
      rw [hcoeff]
      by_contra hc
      exact (not_lt_of_ge (hmin hc)) hi
    change HahnSeries.leadingCoeff g = _
    rw [HahnSeries.leadingCoeff_eq, horder, hcoeff]

end LaurentSeries

end
