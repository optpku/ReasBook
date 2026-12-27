/-
Copyright (c) 2026 Yankun Wang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yankun Wang
-/
module

public import NumberFields_Keune_2023.Ch16.Proposition_16_8_ExtendLocal
public import Mathlib.RingTheory.Henselian
public import Mathlib.FieldTheory.Finite.Basic

@[expose] public noncomputable section
universe u v w
open scoped nonZeroDivisors WithZero
open IntermediateField Topology Filter Module IsLocalRing
namespace LocalField.NFArtin
set_option backward.isDefEq.respectTransparency false
local notation "v₀" => ValuativeRel.valuation
variable {F : Type u} {E : Type v} [Field F] [Field E] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] [vE : ValuativeRel E] [tE : TopologicalSpace E]
    [hE : IsNonarchimedeanLocalField E]

open Polynomial ValuativeRel

set_option maxHeartbeats 2000000 in
/-- High roots of a principal unit with degrees tending to infinity
through numbers congruent to one modulo the residue cardinality. -/
lemma principal_root {x : F} (hx : v₀ F x < 1) (t : ℕ) :
    ∃ (n : ℕ) (a : F), t < n ∧ a ^ n = 1 + x := by
  letI := IsTopologicalAddGroup.rightUniformSpace F
  letI := isUniformAddGroup_of_addCommGroup (G := F)
  let R := (v₀ F).integer
  letI : Fintype (ResidueField R) := Fintype.ofFinite _
  let q := Fintype.card (ResidueField R)
  let n := q * t + 1
  have hn : t < n := Nat.lt_succ_of_le (Nat.le_mul_of_pos_left _ Fintype.card_pos)
  let y : R := ⟨x,hx.le⟩
  have hy : y ∈ maximalIdeal R := by
    rw [mem_maximalIdeal,mem_nonunits_iff]
    exact (Valuation.Integer.not_isUnit_iff_valuation_lt_one (v := v₀ F)).mpr hx
  let f : R[X] := X^n - C (1 + y)
  have h0 : f.eval 1 ∈ maximalIdeal R := by
    simpa [f] using (maximalIdeal R).neg_mem hy
  have hd : IsUnit (residue R (f.derivative.eval 1)) := by
    have hq : (q : ResidueField R) = 0 := FiniteField.cast_card_eq_zero (ResidueField R)
    rw [show f.derivative.eval 1 = (n : R) by simp [f,derivative_X_pow],map_natCast]
    rw [show n = q*t+1 from rfl,Nat.cast_add,Nat.cast_mul,hq,zero_mul,zero_add,Nat.cast_one]
    exact isUnit_one
  obtain ⟨a,ha,_⟩ := HenselianRing.is_henselian (I := maximalIdeal R) f
    (monic_X_pow_sub_C _ (Nat.zero_lt_of_lt hn).ne') 1 h0 hd
  have he : a^n = 1 + y := by simpa [IsRoot,f,sub_eq_zero] using ha
  refine ⟨n,a,hn,?_⟩
  exact congrArg (fun z : R => (z : F)) he

set_option maxHeartbeats 2000000 in
lemma bounded_roots {y : E} (h : ∀ t : ℕ, ∃ (n : ℕ) (b : E), t < n ∧ b ^ n = y) :
    v₀ E y ≤ 1 := by
  let e := IsNonarchimedeanLocalField.valueGroupWithZeroIsoInt E
  by_contra! hu
  have hpos : 1 < e (v₀ E y) := by simpa using e.strictMono hu
  obtain ⟨n,b,hn,hb⟩ := h (WithZero.log (e (v₀ E y))).toNat
  have he : e (v₀ E y) = e (v₀ E b) ^ n := by rw [← hb,map_pow,map_pow]
  rw [he] at hpos hn
  have hb' : 1 < e (v₀ E b) := by
    by_contra! hl
    exact hpos.not_ge (pow_le_one₀ bot_le hl)
  have hlog : (0 : ℤ) < WithZero.log (e (v₀ E b)) :=
    WithZero.lt_log_of_exp_lt (by simpa using hb')
  rw [WithZero.log_pow, nsmul_eq_mul] at hn
  have := Int.mul_le_mul_of_nonneg_left (show 1 ≤ WithZero.log (e (v₀ E b)) by omega)
      (Int.natCast_nonneg n)
  omega

lemma small_image (f : F →+* E) {x : F} (hx : v₀ F x < 1) :
    v₀ E (f x) ≤ 1 := by
  have h : v₀ E (1 + f x) ≤ 1 := by
    apply bounded_roots
    intro t
    obtain ⟨n,a,hn,ha⟩ := principal_root hx t
    exact ⟨n,f a,hn,by rw [← map_pow,ha,map_add,map_one]⟩
  by_contra! hu
  rw [(v₀ E).map_add_eq_of_lt_right (by simpa)] at h
  exact hu.not_ge h

set_option maxHeartbeats 2000000 in
lemma bounded_image (f : F →+* E) {x : F} (hx : v₀ F x ≤ 1) :
    v₀ E (f x) ≤ 1 := by
  by_contra! hu
  obtain ⟨γ,hγ,hγ'⟩ := IsNontrivial.exists_lt_one (R := F)
  obtain ⟨a,rfl⟩ := ValuativeRel.valuation_surjective γ
  have ha : a ≠ 0 := by intro h; simp [h] at hγ
  have hf : 0 < v₀ E (f a) := (zero_lt_iff).mpr (by simp [ha])
  letI := ValuativeRel.isRankLeOne_iff_mulArchimedean.mp (inferInstance : ValuativeRel.IsRankLeOne E)
  obtain ⟨n,hn⟩ := MulArchimedean.arch ((v₀ E (f a))⁻¹ * v₀ E (f x)) hu
  have hgt := (lt_mul_of_one_lt_right (inv_pos.mpr hf) hu).trans_le hn
  have hl : v₀ F (a*x^n) < 1 := by
    rw [map_mul,map_pow]
    exact (mul_le_of_le_one_right hγ.le (pow_le_one₀ bot_le hx)).trans_lt hγ'
  have hb := small_image f hl
  rw [map_mul,map_pow,map_mul,map_pow] at hb
  exact ((inv_lt_iff_one_lt_mul₀ hf).mp hgt).not_ge (by first | exact hb | rwa [mul_comm])

set_option maxHeartbeats 2000000 in
lemma automatic [Algebra F E] [FiniteDimensional F E] : (v₀ F).HasExtension (v₀ E) := by
  constructor
  rw [Valuation.isEquiv_iff_val_le_one]
  intro x
  refine ⟨fun h => bounded_image (algebraMap F E) h,fun h => ?_⟩
  obtain ⟨u,t,hw,he⟩ := extend F E
  let w := @ValuativeRel.valuation E _ u
  have hs : w (algebraMap F E x) ≤ 1 :=
    @bounded_image E E _ _ vE tE hE u t hw (RingHom.id E) (algebraMap F E x) h
  exact (Valuation.isEquiv_iff_val_le_one.mp he.val_isEquiv_comap (x := x)).mpr hs

end LocalField.NFArtin
