/-
Authors: Yankun Wang
-/

module
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch16.Definition_16_15_3
@[expose] public section
open Polynomial
namespace ANTLocal.Ch16.Reversed
theorem polynomial_quotient_eq_floor {R : Type*} [CommRing R] [Nontrivial R]
    (g h q r : R[X]) (hh : h ≠ 0) (hlc : IsUnit h.leadingCoeff)
    (hdiv : g = h * q + r) (hr : r.degree < h.degree)
    (hinv : Series R) (hinv_spec : polynomialMap R h * hinv = 1) :
    q = floor (polynomialMap R g * hinv) := by
      classical
      have hmap (p : R[X]) (i : ℤ) : (polynomialMap R p).coeff i =
          if i ≤ 0 then p.coeff (-i).toNat else 0 := by
        induction p using Polynomial.induction_on' with
        | add p q hp hq =>
          rw [map_add, HahnSeries.coeff_add, hp, hq, Polynomial.coeff_add]
          split_ifs <;> simp
        | monomial n a =>
          change (Polynomial.eval₂ (HahnSeries.C : R →+* Series R)
            (HahnSeries.single (-1) 1) (Polynomial.monomial n a)).coeff i = _
          rw [Polynomial.eval₂_monomial,
            HahnSeries.C_apply, HahnSeries.single_pow, one_pow,
            HahnSeries.single_mul_single, mul_one, zero_add,
            HahnSeries.coeff_single, Polynomial.coeff_monomial]
          have hn : n • (-1 : ℤ) = -(n : ℤ) := by simp
          rw [hn]
          split_ifs <;>
            first
            | rfl
            | exact False.elim (by omega)
      have hfloor (s : Series R) (n : ℕ) : (floor s).coeff n = s.coeff (-(n : ℤ)) := by
        by_cases hn : n ∈ Finset.range ((-s.order).toNat + 1)
        · simp [floor, Polynomial.finsetSum_coeff, Polynomial.coeff_monomial, hn, coeff]
        · have hlt : -(n : ℤ) < s.order := by
            simp only [Finset.mem_range, not_lt] at hn
            omega
          rw [HahnSeries.coeff_eq_zero_of_lt_order hlt]
          simp [floor, Polynomial.finsetSum_coeff, Polynomial.coeff_monomial, hn, coeff]
      have horder (p : R[X]) (hp : p ≠ 0) : (polynomialMap R p).order = -(p.natDegree : ℤ) := by
        have hcoeff : (polynomialMap R p).coeff (-(p.natDegree : ℤ)) ≠ 0 := by
          rw [hmap, if_pos (by omega)]
          rw [neg_neg, Int.toNat_natCast, Polynomial.coeff_natDegree]
          exact Polynomial.leadingCoeff_ne_zero.mpr hp
        refine le_antisymm (HahnSeries.order_le_of_coeff_ne_zero hcoeff) ?_
        apply (HahnSeries.le_order_iff_forall (HahnSeries.ne_zero_of_coeff_ne_zero hcoeff)).2
        intro j hj
        rw [hmap, if_pos (by omega)]
        exact Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)
      have hlead : IsUnit (polynomialMap R h).leadingCoeff := by
        rw [HahnSeries.leadingCoeff_eq, horder h hh, hmap, if_pos (by omega)]
        rw [neg_neg, Int.toNat_natCast, Polynomial.coeff_natDegree]
        exact hlc
      have hinv_ne : hinv ≠ 0 := by
        intro e
        rw [e, mul_zero] at hinv_spec
        exact zero_ne_one hinv_spec
      have hlead_inv := HahnSeries.leadingCoeff_ne_zero.mpr hinv_ne
      have hprod : (polynomialMap R h).leadingCoeff * hinv.leadingCoeff ≠ 0 := by
        intro e
        apply hlead_inv
        exact hlead.mul_right_injective (by simpa using e)
      have hiorder : hinv.order = (h.natDegree : ℤ) := by
        have he := HahnSeries.order_mul_of_ne_zero hprod
        rw [hinv_spec, HahnSeries.order_one, horder h hh] at he
        omega
      have hv (n : ℕ) : (polynomialMap R r * hinv).coeff (-(n : ℤ)) = 0 := by
        by_cases hzero : r = 0
        · simp [hzero]
        have hrl : r.natDegree < h.natDegree := by
          rw [Polynomial.degree_eq_natDegree hzero, Polynomial.degree_eq_natDegree hh] at hr
          exact WithBot.coe_lt_coe.mp hr
        have hr_ne : polynomialMap R r ≠ 0 := by
          intro e
          have hz : (polynomialMap R r).coeff (-(r.natDegree : ℤ)) = 0 := by simp [e]
          rw [hmap, if_pos (by omega)] at hz
          apply hzero
          apply Polynomial.leadingCoeff_eq_zero.mp
          rwa [neg_neg, Int.toNat_natCast, Polynomial.coeff_natDegree] at hz
        have hle := HahnSeries.orderTop_add_le_mul (x := polynomialMap R r) (y := hinv)
        apply HahnSeries.coeff_eq_zero_of_lt_orderTop
        apply lt_of_lt_of_le _ hle
        rw [← HahnSeries.order_eq_orderTop_of_ne_zero hr_ne,
          ← HahnSeries.order_eq_orderTop_of_ne_zero hinv_ne,
          horder r hzero, hiorder, ← WithTop.coe_add, WithTop.coe_lt_coe]
        omega
      have hsplit : polynomialMap R g * hinv = polynomialMap R q + polynomialMap R r * hinv := by
        rw [hdiv, map_add, map_mul, add_mul, mul_comm (polynomialMap R h), mul_assoc, hinv_spec, mul_one]
      ext n
      rw [hfloor, hsplit, HahnSeries.coeff_add, hv, add_zero, hmap, if_pos (by omega)]
      rw [neg_neg, Int.toNat_natCast]
end ANTLocal.Ch16.Reversed
