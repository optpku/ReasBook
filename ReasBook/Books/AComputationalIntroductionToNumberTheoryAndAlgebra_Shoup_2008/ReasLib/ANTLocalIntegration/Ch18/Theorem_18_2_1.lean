/-
Authors: Yankun Wang
-/

module
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.ReasLib.ANTLocalIntegration.Ch18.Theorem_18_1_1
import all AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch18.Theorem_18_3_3_AlgorithmMP
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch18.Definition_18_1_1
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch18.Remark_18_1_7
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch18.Theorem_18_2_1_Series
import all AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.ReasLib.LinearAlgebra.LinearlyGenerated
import Mathlib.Algebra.Polynomial.OfFn

@[expose] public section
open Polynomial ReversedLaurentSeries

namespace ANTLocal.Ch18
variable {F : Type*} [Field F]

theorem generatingPolynomial_iff_mul_mem_range (s : ℕ → F) (g : F[X]) :
    generates g s ↔
      polynomialToLaurentSeries g * reversedLaurentSeries s ∈
        Set.range (polynomialToLaurentSeries (F := F)) :=
  by
    classical
    let φ : F[X] →ₐ[F] LaurentSeries F := polynomialToLaurentSeries
    have hmono (d : ℕ) (a : F) : φ (monomial d a) = HahnSeries.single (-(d : ℤ)) a := by
      change Polynomial.aeval (HahnSeries.single (-1 : ℤ) (1 : F)) (monomial d a) = _
      rw [Polynomial.aeval_monomial, HahnSeries.single_pow]
      rw [LaurentSeries.algebraMap_apply, HahnSeries.C_apply, HahnSeries.single_mul_single]
      simp
    have hpositive (p : F[X]) (n : ℕ) : (φ p).coeff ((n : ℤ) + 1) = 0 := by
      induction p using Polynomial.induction_on' with
      | add p q hp hq =>
        rw [map_add, HahnSeries.coeff_add, hp, hq, add_zero]
      | monomial d a =>
        rw [hmono, HahnSeries.coeff_single_of_ne]
        omega
    have hpoly (f : LaurentSeries F) :
        f ∈ Set.range φ ↔ ∀ n : ℕ, f.coeff ((n : ℤ) + 1) = 0 := by
      constructor
      · rintro ⟨p, rfl⟩
        exact hpositive p
      · intro hf
        refine ⟨∑ j ∈ Finset.range (f.order.natAbs + 1), monomial j (f.coeff (-(j : ℤ))), ?_⟩
        apply HahnSeries.ext
        funext n
        rw [map_sum, HahnSeries.coeff_sum]
        simp only [hmono]
        by_cases hn : n ≤ 0
        · let j : ℕ := (-n).toNat
          have hj : -(j : ℤ) = n := by
            dsimp [j]
            omega
          rw [Finset.sum_eq_single j]
          · rw [hj, HahnSeries.coeff_single_same]
          · intro k hk hkj
            apply HahnSeries.coeff_single_of_ne
            omega
          · intro hnj
            have hlt : n < f.order := by
              simp only [Finset.mem_range, not_lt] at hnj
              omega
            rw [hj, HahnSeries.coeff_single_same, HahnSeries.coeff_eq_zero_of_lt_order hlt]
        · have he : n = ((n.toNat - 1 : ℕ) : ℤ) + 1 := by omega
          have hz : f.coeff n = 0 := by rw [he, hf]
          rw [hz]
          exact Finset.sum_eq_zero fun j _ ↦ HahnSeries.coeff_single_of_ne (by omega)
    change generates g s ↔ φ g * reversedLaurentSeries s ∈ Set.range φ
    rw [hpoly]
    unfold generates
    apply forall_congr'
    intro n
    rw [show φ g = polynomialToLaurentSeries g from rfl, reversedLaurentSeries_mul_polynomial_coeff]
    have hs := Polynomial.sum_over_range g (f := fun i c ↦ c * s (i + n)) (fun _ ↦ zero_mul _)
    unfold Polynomial.sum at hs
    rw [hs]
    simp only [smul_eq_mul, Nat.add_comm n]

theorem linearlyGenerated_iff_rational (s : ℕ → F) :
    LinearlyGenerated.IsLinearlyGenerated F s ↔
      ∃ r : RatFunc F, ratFuncToLaurentSeries r = reversedLaurentSeries s :=
  by
    classical
    unfold LinearlyGenerated.IsLinearlyGenerated
    let φ : F[X] →+* LaurentSeries F := polynomialToLaurentSeries.toRingHom
    have hinj : Function.Injective φ := polynomialToLaurentSeries_injective
    have hφ : nonZeroDivisors F[X] ≤ (nonZeroDivisors (LaurentSeries F)).comap φ := by
      intro p hp
      apply mem_nonZeroDivisors_iff_ne_zero.mpr
      exact (map_ne_zero_iff φ hinj).mpr (mem_nonZeroDivisors_iff_ne_zero.mp hp)
    constructor
    · rintro ⟨k, c, hc⟩
      let g : F[X] := X^k - ofFn k c
      have hk : g.coeff k = 1 := by
        dsimp [g]
        rw [coeff_sub, coeff_X_pow, if_pos rfl, ofFn_coeff_eq_zero_of_ge c le_rfl, sub_zero]
      have hg : g ≠ 0 := by
        intro h
        rw [h, coeff_zero] at hk
        exact zero_ne_one hk
      have hdeg : g.natDegree = k := by
        apply natDegree_eq_of_le_of_coeff_ne_zero
        · apply natDegree_le_iff_coeff_eq_zero.mpr
          intro j hj
          dsimp [g]
          rw [coeff_sub, coeff_X_pow, if_neg (by omega), ofFn_coeff_eq_zero_of_ge c (by omega), sub_zero]
        · rw [hk]
          exact one_ne_zero
      have hgen : generates g s := by
        intro i
        rw [hdeg, Finset.sum_range_succ, hk, one_smul]
        have hs : (∑ j ∈ Finset.range k, g.coeff j • s (i+j)) =
            -∑ j : Fin k, c j • s (j+i) := by
          rw [← Fin.sum_univ_eq_sum_range, ← Finset.sum_neg_distrib]
          apply Finset.sum_congr rfl
          intro j _
          have hj : g.coeff j = -(c j) := by
            dsimp [g]
            rw [coeff_sub, coeff_X_pow, if_neg (by omega), ofFn_coeff_eq_val_of_lt c j.isLt, zero_sub]
          rw [hj, neg_smul, Nat.add_comm i]
        rw [hs, ← hc, Nat.add_comm, neg_add_cancel]
      obtain ⟨p, hp⟩ := (generatingPolynomial_iff_mul_mem_range s g).mp hgen
      refine ⟨algebraMap F[X] (RatFunc F) p / algebraMap F[X] (RatFunc F) g, ?_⟩
      change φ _ / φ _ = reversedLaurentSeries s
      rw [← RatFunc.liftRingHom_apply φ hφ, RatFunc.liftRingHom_apply_div]
      apply (div_eq_iff (show φ g ≠ 0 from (map_ne_zero_iff φ hinj).mpr hg)).2
      exact hp.trans (mul_comm _ _)
    · rintro ⟨r, hr⟩
      let g := RatFunc.denom r
      have hlead : g.leadingCoeff ≠ 0 := leadingCoeff_ne_zero.mpr (RatFunc.denom_ne_zero r)
      have hp : polynomialToLaurentSeries g * reversedLaurentSeries s =
          polynomialToLaurentSeries (RatFunc.num r) := by
        rw [← hr]
        unfold ratFuncToLaurentSeries
        rw [mul_comm, div_mul_cancel₀]
        exact (map_ne_zero_iff polynomialToLaurentSeries polynomialToLaurentSeries_injective).mpr
          (RatFunc.denom_ne_zero r)
      have hgen : generates g s := (generatingPolynomial_iff_mul_mem_range s g).mpr ⟨_, hp.symm⟩
      let k := g.natDegree
      refine ⟨k, fun j ↦ -(g.leadingCoeff⁻¹ * g.coeff j), ?_⟩
      intro i
      have he := hgen i
      rw [Finset.sum_range_succ, coeff_natDegree] at he
      simp only [smul_eq_mul] at he
      have hrec : g.leadingCoeff * s (i+k) = -(∑ j ∈ Finset.range k, g.coeff j * s (i+j)) :=
        eq_neg_of_add_eq_zero_right he
      calc
        s (k+i) = g.leadingCoeff⁻¹ * (g.leadingCoeff * s (i+k)) := by
          rw [← mul_assoc, inv_mul_cancel₀ hlead, one_mul, Nat.add_comm]
        _ = g.leadingCoeff⁻¹ * (-(∑ j ∈ Finset.range k, g.coeff j * s (i+j))) := by
          exact congrArg _ hrec
        _ = ∑ j : Fin k, -(g.leadingCoeff⁻¹ * g.coeff j) • s (j+i) := by
          simp only [smul_eq_mul, neg_mul, mul_assoc]
          rw [Finset.sum_neg_distrib, ← Finset.mul_sum, mul_neg]
          rw [Fin.sum_univ_eq_sum_range (fun j : ℕ ↦ g.coeff j * s (j+i)) k]
          simp only [Nat.add_comm i]

/-- Multiplying the reversed series by g clears its denominator exactly when the
reduced denominator divides g. Coprimality is used for the forward implication. -/
theorem generates_iff_reducedDenominator_dvd (s : ℕ → F) (r : RatFunc F)
    (hr : ratFuncToLaurentSeries r = reversedLaurentSeries s) (g : F[X]) :
    generates g s ↔ r.denom ∣ g := by
  let φ : F[X] →ₐ[F] LaurentSeries F := polynomialToLaurentSeries
  have hd : φ r.denom ≠ 0 :=
    (map_ne_zero_iff φ polynomialToLaurentSeries_injective).mpr r.denom_ne_zero
  have reduce : φ r.denom * reversedLaurentSeries s = φ r.num := by
    rw [← hr]
    change φ r.denom * (φ r.num / φ r.denom) = φ r.num
    rw [mul_comm, div_mul_cancel₀ _ hd]
  rw [generatingPolynomial_iff_mul_mem_range]
  change (φ g * reversedLaurentSeries s ∈ Set.range φ) ↔ _
  constructor
  · rintro ⟨h,hh⟩
    apply r.isCoprime_num_denom.symm.dvd_of_dvd_mul_right
    refine ⟨h, polynomialToLaurentSeries_injective ?_⟩
    change φ (g * r.num) = φ (r.denom * h)
    rw [map_mul,map_mul,hh,← reduce]
    ring
  · rintro ⟨h,rfl⟩
    refine ⟨h*r.num,?_⟩
    rw [map_mul,map_mul,← reduce]
    ring

theorem normalized_reduced_denominator_eq_minpoly (s : ℕ → F) (r : RatFunc F)
    (hr : ratFuncToLaurentSeries r = reversedLaurentSeries s) :
    GeneratingPolynomial.checkedSequenceMinpoly (F := F) s =
      r.denom.leadingCoeff⁻¹ • r.denom := by
  let m := GeneratingPolynomial.checkedSequenceMinpoly (F := F) s
  have same (g : F[X]) : m ∣ g ↔ r.denom ∣ g := by
    calc
      m ∣ g ↔ g ∈ GeneratingPolynomial.generatingPolynomials s :=
        (GeneratingPolynomial.mem_generatingPolynomials_iff_dvd_minimalPoly s g).symm
      _ ↔ generates g s :=
        (GeneratingPolynomial.isGeneratingPolynomialOfSequence_iff_mem_generatingPolynomials s g).symm
      _ ↔ _ := generates_iff_reducedDenominator_dvd s r hr g
  have hmd : m ∣ r.denom := (same _).mpr dvd_rfl
  have hdm : r.denom ∣ m := (same _).mp dvd_rfl
  have hm : m.Monic := by
    refine (GeneratingPolynomial.checkedSequenceMinpoly_monic_or_zero (F := F) s).resolve_right ?_
    intro hz
    change m = 0 at hz
    exact r.denom_ne_zero (zero_dvd_iff.mp (hz ▸ hmd))
  change m = _
  rw [r.monic_denom.leadingCoeff, inv_one, one_smul]
  exact Polynomial.eq_of_monic_of_associated hm r.monic_denom (associated_of_dvd_dvd hmd hdm)

theorem denominator_mul_reversedLaurentSeries_eq_num (s : ℕ → F) (r : RatFunc F)
    (hr : ratFuncToLaurentSeries r = reversedLaurentSeries s) :
    polynomialToLaurentSeries (RatFunc.denom r) * reversedLaurentSeries s =
      polynomialToLaurentSeries (RatFunc.num r) :=
  by
    rw [← hr]
    unfold ratFuncToLaurentSeries
    rw [mul_comm, div_mul_cancel₀]
    exact (map_ne_zero_iff polynomialToLaurentSeries polynomialToLaurentSeries_injective).mpr
      (RatFunc.denom_ne_zero r)

end ANTLocal.Ch18
