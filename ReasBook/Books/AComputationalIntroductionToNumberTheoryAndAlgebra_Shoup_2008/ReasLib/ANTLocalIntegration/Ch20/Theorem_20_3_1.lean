/-
Authors: Yankun Wang
-/

module
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch20.Definition_20_3_2
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch20.Proposition_20_5_2
public import Mathlib.Algebra.Polynomial.Expand

/-! Printed Theorem 20.3, PDF page 545. Expansion multiplies exponents by p.
The pth power also applies Frobenius to the coefficients, which is why (20.2)
uses its inverse on F. -/
@[expose] public section
open Polynomial

namespace ANTLocal.Ch20

/-- Formula (20.2), read directly from the coefficients at exponents p*i. -/
noncomputable def finitePthRoot {F : Type*} [Field F] (p w : ℕ) (f : F[X]) : F[X] :=
  ∑ i ∈ Finset.range (f.natDegree / p + 1),
    monomial i ((f.coeff (p * i)) ^ (p ^ (w - 1)))

theorem zero_derivative_expansion_and_root {F : Type*} [Field F] [Fintype F]
    [DecidableEq F] (p w : ℕ) [CharP F p] (hp : p.Prime) (hw : 0 < w)
    (hq : Fintype.card F = p ^ w) (f : F[X]) (hf : f.Monic)
    (hdeg : 0 < f.natDegree) (hgcd : monicGCD f f.derivative = f) :
    ∃ g : F[X], f = expand F p g ∧
      (∀ i : ℕ, (finitePthRoot p w f).coeff i = (g.coeff i) ^ (p ^ (w - 1))) ∧
      (finitePthRoot p w f) ^ p = f := by
        let d := EuclideanDomain.gcd f f.derivative
        have hd : d ≠ 0 := by
          intro h
          change d * C d.leadingCoeff⁻¹ = f at hgcd
          rw [h, zero_mul] at hgcd
          exact hf.ne_zero hgcd.symm
        have hu : IsUnit (C d.leadingCoeff⁻¹) :=
          isUnit_C.mpr (isUnit_iff_ne_zero.mpr (inv_ne_zero (leadingCoeff_ne_zero.mpr hd)))
        have ha : Associated f d := by
          rw [← hgcd]
          exact associated_mul_unit_left d _ hu
        have hdvd : f ∣ f.derivative := ha.dvd.trans (EuclideanDomain.gcd_dvd_right f f.derivative)
        have hderiv : f.derivative = 0 := by
          by_contra hn
          exact (not_lt_of_ge (natDegree_le_of_dvd hdvd hn)) (natDegree_derivative_lt hdeg.ne')
        have hc (i : ℕ) :
            (finitePthRoot p w f).coeff i = ((contract p f).coeff i) ^ (p ^ (w - 1)) := by
          rw [coeff_contract hp.ne_zero, mul_comm i p, finitePthRoot, finsetSum_coeff]
          simp only [coeff_monomial, Finset.sum_ite_eq', Finset.mem_range]
          split_ifs with hi
          · rfl
          · symm
            have hlt : f.natDegree < p * i := by
              rw [mul_comm p i, ← Nat.div_lt_iff_lt_mul hp.pos]
              exact Nat.lt_of_succ_le (Nat.le_of_not_gt hi)
            rw [coeff_eq_zero_of_natDegree_lt hlt, zero_pow (pow_ne_zero _ hp.ne_zero)]
        letI : Fact p.Prime := ⟨hp⟩
        have hmap : (finitePthRoot p w f).map (frobenius F p) = contract p f := by
          ext i
          rw [coeff_map, frobenius_def, hc, ← pow_mul, ← pow_succ, Nat.sub_add_cancel hw, ← hq]
          exact FiniteField.pow_card _
        refine ⟨contract p f, (expand_contract p hderiv hp.ne_zero).symm, hc, ?_⟩
        rw [← map_frobenius_expand p, map_expand, hmap, expand_contract p hderiv hp.ne_zero]

end ANTLocal.Ch20

namespace EdFComplexity

open ANTLocal.Ch20

/-- The expansion part of Theorem 20.3. -/
theorem gcdDerivative_eq_self_eq_expand {F : Type*} [Field F] [Fintype F]
    [DecidableEq F] (p w : ℕ) [CharP F p] (hp : p.Prime) (hw : 0 < w)
    (hq : Fintype.card F = p ^ w) (f : F[X]) (hf : f.Monic)
    (hdeg : 0 < f.natDegree) (hgcd : monicGCD f f.derivative = f) :
    ∃ g : F[X], f = expand F p g := by
  obtain ⟨g, hg, _⟩ := zero_derivative_expansion_and_root p w hp hw hq f hf hdeg hgcd
  exact ⟨g, hg⟩

/-- The root part of Theorem 20.3. -/
theorem gcdDerivative_eq_self_eq_sfdPthRoot_pow {F : Type*} [Field F] [Fintype F]
    [DecidableEq F] (p w : ℕ) [CharP F p] (hp : p.Prime) (hw : 0 < w)
    (hq : Fintype.card F = p ^ w) (f : F[X]) (hf : f.Monic)
    (hdeg : 0 < f.natDegree) (hgcd : monicGCD f f.derivative = f) :
    (finitePthRoot p w f) ^ p = f := by
  obtain ⟨_, _, _, hroot⟩ := zero_derivative_expansion_and_root p w hp hw hq f hf hdeg hgcd
  exact hroot

end EdFComplexity
