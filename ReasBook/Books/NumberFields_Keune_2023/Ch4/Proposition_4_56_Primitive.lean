/-
Copyright (c) 2026 Yankun Wang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yankun Wang
-/
module

public import NumberFields_Keune_2023.Ch4.Theorem_4_37
public import Mathlib.Tactic

@[expose] public noncomputable section
namespace NumberField.Quadratic

open Polynomial

variable {K : Type*} [Field K] [NumberField K]
  [Algebra.IsQuadraticExtension ℚ K]

set_option maxHeartbeats 1800000 in
lemma nf_deg (ι : K →+* ℂ) (x : K) (h : 0 < (ι x).im) :
    (minpoly ℚ (ι x)).natDegree = 2 := by
  classical
  let f : K →ₐ[ℚ] ℂ :=
    { ι with
      commutes' := fun q => by simp }
  let g : K →ₐ[ℚ] ℂ :=
    { (starRingEnd ℂ).comp ι with
      commutes' := fun q => by simp }
  have hne : f x ≠ g x := by
    intro he
    have hi := congrArg Complex.im he
    change (ι x).im = ((starRingEnd ℂ) (ι x)).im at hi
    simp only [Complex.conj_im] at hi
    linarith
  have hmin : minpoly ℚ (ι x) = minpoly ℚ x := by
    change minpoly ℚ (f x) = minpoly ℚ x
    exact minpoly.algHom_eq f f.injective x
  rw [hmin]
  have hint : IsIntegral ℚ x := Algebra.IsIntegral.isIntegral x
  have hub : (minpoly ℚ x).natDegree ≤ 2 := by
    calc
      (minpoly ℚ x).natDegree ≤ Module.finrank ℚ K := by
        apply minpoly.natDegree_le
      _ = 2 := Algebra.IsQuadraticExtension.finrank_eq_two ℚ K
  let p : ℂ[X] := (minpoly ℚ x).map (algebraMap ℚ ℂ)
  have hp : p ≠ 0 := by
    exact ((minpoly.monic hint).map (algebraMap ℚ ℂ)).ne_zero
  have hroot (j : K →ₐ[ℚ] ℂ) : j x ∈ p.roots := by
    rw [Polynomial.mem_roots hp]
    change ((minpoly ℚ x).map (algebraMap ℚ ℂ)).eval (j x) = 0
    rw [← Polynomial.eval₂_eq_eval_map, ← Polynomial.aeval_def,
      Polynomial.aeval_algHom_apply, minpoly.aeval, map_zero]
  have hsub : ({f x, g x} : Finset ℂ) ⊆ p.roots.toFinset := by
    intro z hz
    simp only [Finset.mem_insert, Finset.mem_singleton] at hz
    rw [Multiset.mem_toFinset]
    rcases hz with rfl | rfl
    · exact hroot f
    · exact hroot g
  have hlb : 2 ≤ (minpoly ℚ x).natDegree := by
    calc
      2 = ({f x, g x} : Finset ℂ).card := by simp [hne]
      _ ≤ p.roots.toFinset.card := Finset.card_le_card hsub
      _ ≤ p.roots.card := Multiset.toFinset_card_le _
      _ ≤ p.natDegree := Polynomial.card_roots' p
      _ = (minpoly ℚ x).natDegree := by simp [p]
  exact Nat.le_antisymm hub hlb

set_option maxHeartbeats 1800000 in
lemma nf_primitive (ι : K →+* ℂ) (γ : K) (h : 0 < (ι γ).im)
    (a b c : ℤ) (ha : 0 < a)
    (hd : b ^ 2 - 4 * a * c = NumberField.discr K)
    (hz : (a : ℂ) * (ι γ) ^ 2 + (b : ℂ) * ι γ + (c : ℂ) = 0) :
    a.natAbs.gcd (b.natAbs.gcd c.natAbs) = 1 := by
  classical
  -- Scaling a root of A*T^2 + B*T + C by A gives an integral element.
  have hscale (A B C : ℤ)
      (he : (A : ℂ) * (ι γ)^2 + (B : ℂ) * ι γ + (C : ℂ) = 0) :
      IsIntegral ℤ ((A : K) * γ) := by
    apply int_of_quadratic ((A : K) * γ) A B C
    apply ι.injective
    simp only [map_mul, map_intCast, map_neg, map_sub]
    linear_combination (A : ℂ) * he
  let x : K := (a : K) * γ
  have hxint : IsIntegral ℤ x := hscale a b c hz
  have hxim : 0 < (ι x).im := by
    have ha' : 0 < (a : ℝ) := by exact_mod_cast ha
    simpa [x, Complex.mul_im] using mul_pos ha' h
  have hxdeg : (minpoly ℚ (ι x)).natDegree = 2 :=
    nf_deg ι x hxim
  have hxquad : (ι x)^2 + (b : ℂ) * ι x + ((a*c : ℤ) : ℂ) = 0 := by
    simp only [x, map_mul, map_intCast, Int.cast_mul]
    linear_combination (a : ℂ) * hz
  -- Obtain the nonidentity automorphism of the quadratic extension.
  have hcard : Fintype.card (K ≃ₐ[ℚ] K) = 2 := by
    rw [← Nat.card_eq_fintype_card, IsGalois.card_aut_eq_finrank,
      Algebra.IsQuadraticExtension.finrank_eq_two]
  letI : Nontrivial (K ≃ₐ[ℚ] K) :=
    Fintype.one_lt_card_iff_nontrivial.mp (by omega)
  obtain ⟨σ, hσ⟩ := exists_ne (1 : K ≃ₐ[ℚ] K)
  have hxdisc : Algebra.discr ℚ ![(1 : K), x] =
      (NumberField.discr K : ℚ) := by
    rw [(quadtrace ι σ hσ x b (a*c) hxdeg hxquad).2.2]
    rw [← hd]
    push_cast
    ring
  have hspan : Submodule.span ℤ ({1, x} : Set K) =
      (integralClosure ℤ K).toSubmodule :=
    (orderdisc ι x hxint hxdeg).mpr hxdisc
  -- Extract the three integer quotients by the common gcd.
  let d : ℕ := a.natAbs.gcd (b.natAbs.gcd c.natAbs)
  have hda : d ∣ a.natAbs := Nat.gcd_dvd_left _ _
  have hdbc : d ∣ b.natAbs.gcd c.natAbs := Nat.gcd_dvd_right _ _
  have hdb : d ∣ b.natAbs := dvd_trans hdbc (Nat.gcd_dvd_left _ _)
  have hdc : d ∣ c.natAbs := dvd_trans hdbc (Nat.gcd_dvd_right _ _)
  have hda' : (d : ℤ) ∣ a := by
    apply Int.natAbs_dvd_natAbs.mp
    simpa using hda
  have hdb' : (d : ℤ) ∣ b := by
    apply Int.natAbs_dvd_natAbs.mp
    simpa using hdb
  have hdc' : (d : ℤ) ∣ c := by
    apply Int.natAbs_dvd_natAbs.mp
    simpa using hdc
  obtain ⟨A, hA⟩ := hda'
  obtain ⟨B, hB⟩ := hdb'
  obtain ⟨C, hC⟩ := hdc'
  have hdne : d ≠ 0 := by
    intro he
    rw [he] at hA
    simp at hA
    omega
  have hdC : (d : ℂ) ≠ 0 := by exact_mod_cast hdne
  -- Divide the original quadratic equation by d.
  have hz' : (A : ℂ) * (ι γ)^2 + (B : ℂ) * ι γ + (C : ℂ) = 0 := by
    apply mul_left_cancel₀ hdC
    rw [hA, hB, hC] at hz
    push_cast at hz
    linear_combination hz
  let y : K := (A : K) * γ
  have hyint : IsIntegral ℤ y := hscale A B C hz'
  have hxy : x = (d : K) * y := by
    dsimp [x, y]
    rw [hA]
    push_cast
    ring
  -- Since {1,x} spans the ring of integers, y = m + n*x.
  have hymem : y ∈ Submodule.span ℤ ({1, x} : Set K) := by
    rw [hspan]
    change IsIntegral ℤ y
    exact hyint
  obtain ⟨m, n, hmn⟩ := Submodule.mem_span_pair.mp hymem
  have hrep : (m : K) + (n : K) * x = y := by
    simpa only [zsmul_eq_mul, mul_one] using hmn
  -- The imaginary part of y is nonzero because x = d*y.
  have hyim : (ι y).im ≠ 0 := by
    intro he
    rw [hxy] at hxim
    simp [Complex.mul_im, he] at hxim
  -- Comparing imaginary parts gives n*d = 1.
  have hre : (n : ℝ) * (d : ℝ) = 1 := by
    apply mul_right_cancel₀ hyim
    rw [hxy] at hrep
    have hi := congrArg Complex.im (congrArg ι hrep)
    simpa [Complex.mul_im, mul_assoc] using hi
  have hnd : n * (d : ℤ) = 1 := by exact_mod_cast hre
  have hdvd : (d : ℤ) ∣ 1 := by
    exact ⟨n, by rw [mul_comm]; exact hnd.symm⟩
  have hdvd' : d ∣ 1 := by
    simpa using Int.natAbs_dvd_natAbs.mpr hdvd
  change d = 1
  exact Nat.eq_one_of_dvd_one hdvd'

end NumberField.Quadratic
