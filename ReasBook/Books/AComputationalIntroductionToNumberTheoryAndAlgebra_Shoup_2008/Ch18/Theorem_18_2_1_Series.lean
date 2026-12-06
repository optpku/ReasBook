/-
Authors: Yankun Wang
-/

module
public import Mathlib.RingTheory.LaurentSeries
public import Mathlib.FieldTheory.RatFunc.Basic
public import Mathlib.Algebra.Polynomial.AlgebraMap

/-! In the source, T = X⁻¹ is the Laurent-series variable. Its valuation
counts powers of T, so X itself has exponent −1. -/

@[expose] public section
open Polynomial HahnSeries

namespace ReversedLaurentSeries
variable {F : Type*} [Field F]

noncomputable def reversedLaurentSeries (s : ℕ → F) : LaurentSeries F :=
  HahnSeries.ofPowerSeries ℤ F (PowerSeries.mk fun
    | 0 => 0
    | i+1 => s i)

noncomputable def polynomialToLaurentSeries : F[X] →ₐ[F] LaurentSeries F :=
  Polynomial.aeval (HahnSeries.single (-1 : ℤ) (1 : F))

noncomputable def ratFuncToLaurentSeries (r : RatFunc F) : LaurentSeries F :=
  polynomialToLaurentSeries (RatFunc.num r) / polynomialToLaurentSeries (RatFunc.denom r)

theorem reversedLaurentSeries_coeff (s : ℕ → F) (i : ℕ) :
    (reversedLaurentSeries s).coeff ((i : ℤ)+1) = s i :=
  by
    unfold reversedLaurentSeries
    rw [← Int.natCast_succ, HahnSeries.ofPowerSeries_apply_coeff, PowerSeries.coeff_mk]

theorem reversedLaurentSeries_coeff_nonpos (s : ℕ → F) (n : ℤ) (hn : n ≤ 0) :
    (reversedLaurentSeries s).coeff n = 0 :=
  by
    rcases eq_or_lt_of_le hn with rfl | hn
    · unfold reversedLaurentSeries
      exact (HahnSeries.ofPowerSeries_apply_coeff _ 0).trans (PowerSeries.coeff_mk _ _)
    · unfold reversedLaurentSeries
      rw [HahnSeries.ofPowerSeries_apply]
      apply HahnSeries.embDomain_notin_range
      rintro ⟨a, ha⟩
      change (a : ℤ) = n at ha
      omega

theorem ratFuncToLaurentSeries_algebraMap (p : F[X]) :
    ratFuncToLaurentSeries (algebraMap F[X] (RatFunc F) p) = polynomialToLaurentSeries p :=
  by
    simp [ratFuncToLaurentSeries, RatFunc.num_algebraMap, RatFunc.denom_algebraMap]

theorem polynomialToLaurentSeries_injective :
    Function.Injective (polynomialToLaurentSeries (F := F)) :=
  by
    have hmono (d : ℕ) (a : F) : polynomialToLaurentSeries (monomial d a) =
        HahnSeries.single (-(d : ℤ)) a := by
      change Polynomial.aeval (HahnSeries.single (-1 : ℤ) (1 : F)) (monomial d a) = _
      rw [Polynomial.aeval_monomial, HahnSeries.single_pow]
      rw [LaurentSeries.algebraMap_apply, HahnSeries.C_apply, HahnSeries.single_mul_single]
      simp
    have hcoeff (p : F[X]) (i : ℕ) : (polynomialToLaurentSeries p).coeff (-(i:ℤ)) = p.coeff i := by
      induction p using Polynomial.induction_on' with
      | add p q hp hq => rw [map_add, HahnSeries.coeff_add, Polynomial.coeff_add, hp, hq]
      | monomial d a => rw [hmono, HahnSeries.coeff_single, Polynomial.coeff_monomial]
                        simp [eq_comm]
    intro p q hp
    apply Polynomial.ext
    intro i
    exact (hcoeff p i).symm.trans
      ((congrArg (fun x : LaurentSeries F ↦ x.coeff (-(i:ℤ))) hp).trans (hcoeff q i))

theorem ratFuncToLaurentSeries_injective :
    Function.Injective (ratFuncToLaurentSeries (F := F)) :=
  by
    let φ : F[X] →+* LaurentSeries F := polynomialToLaurentSeries.toRingHom
    have hinj : Function.Injective φ := polynomialToLaurentSeries_injective
    have hφ : nonZeroDivisors (F[X]) ≤ (nonZeroDivisors (LaurentSeries F)).comap φ := by
      intro p hp
      apply mem_nonZeroDivisors_iff_ne_zero.mpr
      exact (map_ne_zero_iff φ hinj).mpr (mem_nonZeroDivisors_iff_ne_zero.mp hp)
    have he (r : RatFunc F) : RatFunc.liftRingHom φ hφ r = ratFuncToLaurentSeries r :=
      RatFunc.liftRingHom_apply φ hφ r
    intro x y hxy
    apply (RatFunc.liftRingHom φ hφ).injective
    rw [he, he, hxy]

theorem reversedLaurentSeries_eq_ratFunc_iff (s : ℕ → F) (r : RatFunc F) :
    ratFuncToLaurentSeries r = reversedLaurentSeries s ↔
      (∀ i : ℕ, (ratFuncToLaurentSeries r).coeff ((i : ℤ)+1) = s i) ∧
      (∀ n : ℤ, n ≤ 0 → (ratFuncToLaurentSeries r).coeff n = 0) :=
  by
    constructor
    · intro he
      rw [he]
      exact ⟨reversedLaurentSeries_coeff s, reversedLaurentSeries_coeff_nonpos s⟩
    · rintro ⟨hpos, hnpos⟩
      apply HahnSeries.ext
      funext n
      by_cases hn : n ≤ 0
      · rw [hnpos n hn, reversedLaurentSeries_coeff_nonpos s n hn]
      · have he : n = ((n.toNat-1:ℕ):ℤ)+1 := by omega
        rw [he, hpos, reversedLaurentSeries_coeff]

theorem reversedLaurentSeries_mul_polynomial_coeff (g : F[X]) (s : ℕ → F) (i : ℕ) :
    (polynomialToLaurentSeries g * reversedLaurentSeries s).coeff ((i : ℤ)+1) =
      ∑ j ∈ g.support, g.coeff j * s (j+i) :=
  by
    classical
    let φ : F[X] →ₐ[F] LaurentSeries F := polynomialToLaurentSeries
    have hmono (d : ℕ) (a : F) : φ (monomial d a) = HahnSeries.single (-(d : ℤ)) a := by
      change Polynomial.aeval (HahnSeries.single (-1 : ℤ) (1 : F)) (monomial d a) = _
      rw [Polynomial.aeval_monomial, HahnSeries.single_pow]
      rw [LaurentSeries.algebraMap_apply, HahnSeries.C_apply, HahnSeries.single_mul_single]
      simp
    have he : φ g = ∑ j ∈ g.support, HahnSeries.single (-(j:ℤ)) (g.coeff j) := by
      calc
        φ g = φ (∑ j ∈ g.support, monomial j (g.coeff j)) :=
          congrArg φ (Polynomial.sum_monomial_eq g).symm
        _ = _ := by simp only [map_sum, hmono]
    rw [show polynomialToLaurentSeries g = φ g from rfl, he, Finset.sum_mul, HahnSeries.coeff_sum]
    apply Finset.sum_congr rfl
    intro j _
    rw [HahnSeries.coeff_single_mul]
    have hn : (i:ℤ)+1 - -(j:ℤ) = ((j+i:ℕ):ℤ)+1 := by
      push_cast
      omega
    rw [hn, reversedLaurentSeries_coeff]

end ReversedLaurentSeries
