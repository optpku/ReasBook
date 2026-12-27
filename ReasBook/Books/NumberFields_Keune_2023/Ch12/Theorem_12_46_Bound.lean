/-
Copyright (c) 2026 Yankun Wang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yankun Wang
-/
module

public import NumberFields_Keune_2023.Ch11.Theorem_11_38
public import NumberFields_Keune_2023.Ch11.Theorem_11_19_Containment
public import NumberFields_Keune_2023.Ch12.Remark_12_45_Main
public import Mathlib.RingTheory.Valuation.Integral

@[expose] public noncomputable section
universe u v w
namespace NFLocal
set_option backward.isDefEq.respectTransparency false

open scoped Pointwise ValuativeRel WithZero
open ValuativeRel
variable {E : Type u} [Field E] {G : Type} [CommGroup G] [Fintype G] [MulSemiringAction G E]

open IsLocalRing WithZero

set_option maxHeartbeats 1200000 in
lemma shallow (F : Type v) [Field F] [Algebra F E] [FiniteDimensional F E]
    (v : Valuation E ℤᵐ⁰) (hv : Function.Surjective v) :
    ∃ a : F, v (algebraMap F E a) ≠ 0 ∧ v (algebraMap F E a) < 1 := by
  have hex : ∃ a : F, 1 < v (algebraMap F E a) := by
    by_contra! h
    let f : F →+* v.valuationSubring := (algebraMap F E).codRestrict _ h
    letI := f.toAlgebra
    haveI : IsScalarTower F v.valuationSubring E := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
    obtain ⟨x,hx⟩ := hv (exp 1)
    have hl := ((Valuation.valuationSubring.integers v).isIntegral_iff_v_le_one).mp
      ((IsIntegral.of_finite F x).tower_top (A := v.valuationSubring))
    rw [hx,← exp_zero,exp_le_exp] at hl
    omega
  obtain ⟨a,ha⟩ := hex
  refine ⟨a⁻¹,?_⟩
  rw [map_inv₀,map_inv₀]
  exact ⟨inv_ne_zero (zero_lt_one.trans ha).ne',inv_lt_one_of_one_lt₀ ha⟩

set_option maxHeartbeats 1200000 in
lemma no_escape [ValuativeRel E] [TopologicalSpace E] [IsNonarchimedeanLocalField E]
    (v : Valuation E ℤᵐ⁰) [v.Compatible] (t : E) (hp0 : v t ≠ 0) (ht : v t < 1)
    (f : E →+* E) (hft : f t = t) (x : E) (hxv : v x ≤ 1) : v (f x) ≤ 1 := by
  letI := NFLift.complete v
  haveI : Finite (ResidueField v.valuationSubring) := by
    rw [(Valuation.isEquiv_iff_valuationSubring _ _).mp
      (ValuativeRel.isEquiv v (ValuativeRel.valuation E))]
    exact inferInstanceAs (Finite (ResidueField (ValuativeRel.valuation E).integer))
  let p := ringChar (ResidueField v.valuationSubring)
  have hp : Fact p.Prime := ⟨CharP.char_is_prime (ResidueField v.valuationSubring) p⟩
  haveI : CharP (v.valuationSubring ⧸ maximalIdeal v.valuationSubring) p :=
    inferInstanceAs (CharP (ResidueField v.valuationSubring) p)
  have he : log (v t) < 0 := (log_lt_iff_lt_exp hp0).mpr (by simpa)
  let e := (-log (v t)).toNat
  have heq : log (v t) = -(e:ℤ) := by unfold e;omega
  let n := p*e+1
  have hne : (e:ℤ) < n := by
    have h := Nat.le_mul_of_pos_left e hp.out.pos
    unfold n;omega
  have hnp : ¬ p ∣ n := by
    intro h
    exact hp.out.not_dvd_one ((Nat.dvd_add_right (dvd_mul_right p e)).mp h)

  let t' : v.valuationSubring := ⟨t,ht.le⟩
  obtain ⟨y,hy⟩ := DVRRoot.principal_root t' (v.mem_maximalIdeal_iff.mpr ht) hnp
    ((⟨x,hxv⟩ : v.valuationSubring)^n)
  have hy' : (y:E)^n = 1 + t*x^n := congrArg (fun z : v.valuationSubring => (z:E)) hy
  have h := congrArg f hy'
  rw [map_pow,map_add,map_one,map_mul,hft,map_pow] at h
  by_contra! hgt
  have hx := (zero_lt_one.trans hgt).ne'
  have hx' : 0 < log (v (f x)) := (lt_log_iff_exp_lt hx).mpr (by simpa)
  have hb : 1 < v (t*f x^n) := by
    rw [map_mul,map_pow,← exp_log hp0,← exp_log hx,← exp_nsmul,← exp_add,
      ← exp_zero,exp_lt_exp,Int.nsmul_eq_mul]
    nlinarith
  have hv := congrArg v h
  rw [map_pow,v.map_add_eq_of_lt_right (by simpa using hb),map_mul,map_pow] at hv
  have hl := congrArg WithZero.log hv
  rw [log_pow,log_mul hp0 (pow_ne_zero n hx),log_pow,Int.nsmul_eq_mul,Int.nsmul_eq_mul] at hl
  have hd : (n:ℤ) ∣ log (v t) := ⟨log (v (f (y:E)))-log (v (f x)),by linarith⟩
  rw [heq,dvd_neg] at hd
  exact hne.not_ge (Int.le_of_dvd (by omega) hd)

end NFLocal
