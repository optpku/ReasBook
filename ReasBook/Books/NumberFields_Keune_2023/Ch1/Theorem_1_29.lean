/-
Copyright (c) 2026 Yankun Wang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yankun Wang
-/
module

public import NumberFields_Keune_2023.Ch1.Definition_1_107_NumberRing
public import NumberFields_Keune_2023.Ch1.Exercise_1_129_QuadraticField
public import NumberFields_Keune_2023.Ch1.Exercise_1_131_FundamentalUnit
public import NumberFields_Keune_2023.Ch1.Notation_1_30
public import Mathlib.Algebra.Algebra.Subalgebra.Lattice
public import NumberFields_Keune_2023.Ch1.Example_1_44
public import Mathlib.RingTheory.Localization.Rat
public import Mathlib.RingTheory.Norm.Transitivity

/-! # Theorem 1.9 · Keune, *Number Fields* -/

@[expose] public section

noncomputable section

open scoped NumberField

namespace NumberField

namespace Quadratic

private theorem int_of_sq_mul_squarefree {m n : ℤ} (hm : Squarefree m) {b : ℚ}
    (h : b ^ 2 * m = n) : ∃ a : ℤ, (a : ℚ) = b := by
  have hden : (b.den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr b.den_ne_zero
  have hnum : (b.num : ℚ)^2 * m = n*(b.den : ℚ)^2 := by
    conv at h => lhs; rw [← b.num_div_den]
    field_simp at h
    linarith
  have hz : b.num^2 * m = n*(b.den : ℤ)^2 := by exact_mod_cast hnum
  have hcop : IsCoprime (b.den : ℤ) b.num := by
    simpa [Int.isCoprime_iff_nat_coprime] using b.reduced.symm
  have hdvd : (b.den : ℤ)^2 ∣ b.num^2 * m := ⟨n, by rw [hz,mul_comm]⟩
  have hd : (b.den : ℤ)^2 ∣ m := (show IsCoprime ((b.den : ℤ)^2) (b.num^2) from hcop.pow).dvd_of_dvd_mul_left hdvd
  have hu : IsUnit (b.den : ℤ) := hm _ (by simpa [pow_two] using hd)
  have h1 : b.den = 1 := by simpa using Int.natAbs_of_isUnit hu
  exact ⟨b.num, by simpa [h1] using b.num_div_den⟩

private theorem square_mod_four_eq_mod_two (a : ℤ) : a^2%4 = a%2 := by
  rw [pow_two,Int.mul_emod]
  have h : a%4 = 0 ∨ a%4 = 1 ∨ a%4 = 2 ∨ a%4 = 3 := by omega
  rcases h with h|h|h|h <;> rw [h] <;> omega
private theorem four_dvd_quadratic_iff (a b m : ℤ) :
    4 ∣ a^2-m*b^2 ↔ a%2=((m%4)*(b%2))%4 := by
  rw [← Int.modEq_iff_dvd]
  change (m*b^2)%4 = a^2%4 ↔ _
  rw [Int.mul_emod, square_mod_four_eq_mod_two, square_mod_four_eq_mod_two]
  exact eq_comm
private theorem even_coeffs_of_four_dvd {a b m : ℤ} (hm : Squarefree m) (hm1 : m % 4 ≠ 1)
    (h : 4 ∣ a ^ 2 - m * b ^ 2) : a%2 = 0 ∧ b%2 = 0 := by
  have hm0 : m%4 ≠ 0 := by
    intro h0
    have hd := Int.dvd_of_emod_eq_zero h0
    have hu := hm 2 (show 2*2 ∣ m from hd)
    norm_num [Int.isUnit_iff] at hu
  have he := (four_dvd_quadratic_iff a b m).mp h
  have hb : b%2 = 0 ∨ b%2 = 1 := by omega
  rcases hb with hb|hb <;> simp [hb] at he <;> omega

private theorem integral_coefficients {m : ℤ} [Fact (Squarefree m)] [Fact (m ≠ 1)]
    {x : QuadraticField m} (hx : IsIntegral ℤ x) :
    ∃ a b : ℤ, 4 ∣ a^2-m*b^2 ∧
      x = ((a : QuadraticField m) + b*QuadraticField.sqrt m)/2 := by
  let K := QuadraticField m
  obtain ⟨r,s,hxrs⟩ := QuadraticField.exists_rat_add_mul_sqrt m x
  have htr := Algebra.isIntegral_trace (L := ℚ) hx
  have hno := Algebra.isIntegral_norm (K := ℚ) hx
  rw [hxrs, QuadraticField.trace_eq_two_mul_algebraMap_add_mul_sqrt] at htr
  rw [hxrs, QuadraticField.norm_algebraMap_add_mul_sqrt] at hno
  obtain ⟨a,ha⟩ := IsIntegrallyClosed.isIntegral_iff.mp htr
  obtain ⟨n,hn⟩ := IsIntegrallyClosed.isIntegral_iff.mp hno
  change (a : ℚ) = 2*r at ha
  change (n : ℚ) = r^2-s^2*m at hn
  have hrat : (2*s)^2*m = ((a^2 - 4*n : ℤ) : ℚ) := by push_cast; rw [ha,hn]; ring
  obtain ⟨b,hb⟩ := int_of_sq_mul_squarefree (Fact.out : Squarefree m) hrat
  refine ⟨a,b,⟨n,?_⟩,?_⟩
  · exact_mod_cast (show (a : ℚ)^2-m*(b : ℚ)^2 = 4*n by rw [ha,hb,hn]; ring)
  · rw [hxrs]
    have hA := congrArg (algebraMap ℚ K) ha
    have hB := congrArg (algebraMap ℚ K) hb
    simp only [map_mul,map_intCast,map_ofNat] at hA hB
    change algebraMap ℚ K r + algebraMap ℚ K s * QuadraticField.sqrt m =
      ((a : K)+b*QuadraticField.sqrt m)/2
    rw [hA,hB]; ring

private theorem integral_half_of_four_dvd {m : ℤ} [Fact (Squarefree m)] [Fact (m ≠ 1)]
    (a b : ℤ) (h : 4 ∣ a ^ 2 - m * b ^ 2) :
    IsIntegral ℤ (((a : QuadraticField m) + b*QuadraticField.sqrt m)/2) := by
  let K := QuadraticField m
  obtain ⟨n,hn⟩ := h
  let P : Polynomial ℤ := Polynomial.X^2 - Polynomial.C a*Polynomial.X + Polynomial.C n
  refine ⟨P, ?_, ?_⟩
  · dsimp [P]; monicity!
  · rw [← Polynomial.aeval_def]
    simp only [P,map_add,map_sub,map_pow,Polynomial.aeval_X, map_mul, map_intCast,
      eq_intCast]
    have hN : (a : K)^2 - m*(b : K)^2 = 4*n := by
      simpa only [map_sub, map_pow, map_mul, map_ofNat, Int.coe_castRingHom] using
        congrArg (Int.castRingHom K) hn
    have hs := QuadraticField.sqrt_sq m
    linear_combination (b : K)^2 / 4 * hs - (1 / 4 : K) * hN

theorem integralClosure_mem_iff_exists_add_sqrt (m : ℤ) [Fact (Squarefree m)] [Fact (m ≠ 1)]
    (h : m % 4 ≠ 1) (x : QuadraticField m) :
    x ∈ integralClosure ℤ (QuadraticField m) ↔
      ∃ a b : ℤ,
        x = algebraMap ℤ (QuadraticField m) a +
          algebraMap ℤ (QuadraticField m) b * QuadraticField.sqrt m  := by
  constructor
  · intro hx
    obtain ⟨a,b,hd,he⟩ := integral_coefficients (m := m) (x := x) hx
    obtain ⟨ha,hb⟩ := even_coeffs_of_four_dvd (Fact.out : Squarefree m) h hd
    have ha' : a = 2*(a/2) := by omega
    have hb' : b = 2*(b/2) := by omega
    refine ⟨a/2,b/2,?_⟩
    rw [he]
    conv_lhs => rw [ha',hb']
    push_cast
    simp only [eq_intCast]
    ring
  · rintro ⟨a,b,rfl⟩
    have hs : IsIntegral ℤ (QuadraticField.sqrt m) := by
      refine ⟨Polynomial.X^2-Polynomial.C m, Polynomial.monic_X_pow_sub_C _ (by decide : 2 ≠ 0), ?_⟩
      rw [← Polynomial.aeval_def]
      simp only [map_sub,map_pow,Polynomial.aeval_X, map_intCast,eq_intCast,
        QuadraticField.sqrt_sq,sub_self]
    exact (isIntegral_algebraMap (x := a)).add ((isIntegral_algebraMap (x := b)).mul hs)

theorem integralClosure_mem_iff_exists_half_add_sqrt (m : ℤ) [Fact (Squarefree m)] [Fact (m ≠ 1)]
    (h : m % 4 = 1) (x : QuadraticField m) :
    x ∈ integralClosure ℤ (QuadraticField m) ↔
      ∃ a b : ℤ,
        a % 2 = b % 2 ∧
          x = (algebraMap ℤ (QuadraticField m) a +
              algebraMap ℤ (QuadraticField m) b * QuadraticField.sqrt m) / 2  := by
  constructor
  · intro hx
    obtain ⟨a,b,hd,he⟩ := integral_coefficients (m := m) (x := x) hx
    refine ⟨a,b,?_,he⟩
    have heq := (four_dvd_quadratic_iff a b m).mp hd
    rw [h,one_mul] at heq
    omega
  · rintro ⟨a,b,hab,rfl⟩
    apply integral_half_of_four_dvd
    rw [four_dvd_quadratic_iff,h,one_mul,hab]
    omega

end Quadratic

end NumberField
