/-
Copyright (c) 2026 Yankun Wang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yankun Wang
-/
module

public import NumberFields_Keune_2023.Ch11.Theorem_11_38
public import Mathlib.NumberTheory.Padics.RingHoms
public import Mathlib.Algebra.CharP.Algebra
public import Mathlib.RingTheory.Ideal.Quotient.Index
public import Mathlib.RingTheory.AdicCompletion.Functoriality
public import Mathlib.LinearAlgebra.Dimension.Free

@[expose] public noncomputable section
namespace NFUnits
open IsLocalRing WithZero
open scoped WithZero
set_option backward.isDefEq.respectTransparency false
variable {p : ℕ} [hp : Fact p.Prime] {F : Type*} [Field F]

lemma p_mem (A : Type*) [CommRing A] [IsLocalRing A] [CharP (ResidueField A) p] :
    (p:A) ∈ maximalIdeal A := by
  rw [← residue_eq_zero_iff,map_natCast,CharP.cast_eq_zero _ p]

set_option maxHeartbeats 1200000 in
lemma bounded (v : Valuation F ℤᵐ⁰) [CharP (ResidueField v.valuationSubring) p]
    (f : ℤ_[p] →+* F) (hf : Function.Injective f) (x : ℤ_[p]) : v (f x) ≤ 1 := by
  have hlt : v (p:F) < 1 := by
    have h := (v.mem_maximalIdeal_iff).mp (p_mem (p := p) v.valuationSubring)
    simpa using h
  have hp0 : v (p:F) ≠ 0 := by
    rw [← map_natCast f,ne_eq,map_eq_zero,← f.map_zero,hf.eq_iff]
    exact Nat.cast_ne_zero.mpr hp.out.ne_zero
  have he : log (v (p:F)) < 0 := (log_lt_iff_lt_exp hp0).mpr (by simpa)
  let e := (-log (v (p:F))).toNat
  have heq : log (v (p:F)) = -(e:ℤ) := by unfold e;omega
  let n := p*e+1
  have hne : (e:ℤ) < n := by
    have h := Nat.le_mul_of_pos_left e hp.out.pos
    unfold n;omega
  have hnp : ¬ p ∣ n := by
    intro h
    exact hp.out.not_dvd_one ((Nat.dvd_add_right (dvd_mul_right p e)).mp h)
  haveI : CharP (ℤ_[p] ⧸ maximalIdeal ℤ_[p]) p :=
    charP_of_injective_ringHom (PadicInt.residueField (p := p)).symm.toRingHom.injective p
  obtain ⟨y,hy⟩ := DVRRoot.tame_root (p := p) (R := ℤ_[p])
    (by rw [PadicInt.maximalIdeal_eq_span_p];exact Ideal.mem_span_singleton_self _) hnp (x^n)
  have h := congrArg f hy
  rw [map_pow,map_add,map_one,map_mul,map_natCast,map_pow] at h
  by_contra! hgt
  have hx := (zero_lt_one.trans hgt).ne'
  have hx' : 0 < log (v (f x)) := (lt_log_iff_exp_lt hx).mpr (by simpa)
  have hb : 1 < v ((p:F)*f x^n) := by
    rw [map_mul,map_pow,← exp_log hp0,← exp_log hx,← exp_nsmul,← exp_add,
      ← exp_zero,exp_lt_exp,Int.nsmul_eq_mul]
    nlinarith
  have hv := congrArg v h
  rw [map_pow,v.map_add_eq_of_lt_right (by simpa using hb),map_mul,map_pow] at hv
  have hl := congrArg WithZero.log hv
  rw [log_pow,log_mul hp0 (pow_ne_zero n hx),log_pow,Int.nsmul_eq_mul,Int.nsmul_eq_mul] at hl
  have hd : (n:ℤ) ∣ log (v (p:F)) := ⟨log (v (f y))-log (v (f x)),by linarith⟩
  rw [heq,dvd_neg] at hd
  exact hne.not_ge (Int.le_of_dvd (by omega) hd)
end NFUnits
