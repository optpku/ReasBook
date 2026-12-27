/-
Copyright (c) 2026 Yankun Wang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yankun Wang
-/
module

public import Mathlib.Analysis.Complex.Polynomial.Basic
public import Mathlib.LinearAlgebra.Eigenspace.Charpoly
public import Mathlib.Data.Multiset.Fintype
public import Mathlib.RingTheory.DedekindDomain.Ideal.Basic
public import Mathlib.NumberTheory.NumberField.Basic
public import Mathlib.RingTheory.Ideal.Norm.AbsNorm
public import Mathlib.Analysis.SpecialFunctions.Pow.Complex
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.LinearAlgebra.Determinant

@[expose] public noncomputable section

open scoped BigOperators

namespace NumberField

/-- The determinant local factor of an Artin Euler product. The argument
F is the Frobenius endomorphism on the inertia-fixed space. -/
def artinDetLocalFactor {W : Type*} [AddCommGroup W] [Module ℂ W]
    (F : Module.End ℂ W) (N : ℕ) (s : ℂ) : ℂ :=
  (LinearMap.det (1 - ((N : ℂ) ^ s)⁻¹ • F))⁻¹

end NumberField
open scoped NumberField
open Module IsDedekindDomain
namespace NumberField.ArtinEuler
universe u v
set_option backward.isDefEq.respectTransparency false

variable {W : Type*} [AddCommGroup W] [Module ℂ W] [FiniteDimensional ℂ W]

set_option maxHeartbeats 660000 in
lemma eigen_products (F : Module.End ℂ W) (m : ℕ) (hF : F ^ m = 1) :
    ∃ ε : Fin (finrank ℂ W) → ℂ, (∀ i, ε i ^ m = 1) ∧
      ∀ z : ℂ, z ≠ 0 → (LinearMap.det (1 - z⁻¹ • F))⁻¹ = ∏ i, (1 - ε i / z)⁻¹ := by
  let S := F.charpoly.roots
  have hs := IsAlgClosed.splits F.charpoly
  have hc : Fintype.card S = finrank ℂ W := by
    rw [Multiset.card_coe,← hs.natDegree_eq_card_roots,F.charpoly_natDegree]
  let e := (Fintype.equivFinOfCardEq hc).symm
  let ε (i : Fin (finrank ℂ W)) : ℂ := (e i).1
  refine ⟨ε,fun i => ?_,fun z hz => ?_⟩
  · have he : F.HasEigenvalue (ε i) :=
      (Module.End.hasEigenvalue_iff_isRoot_charpoly F _).mpr
        ((Polynomial.mem_roots F.charpoly_monic.ne_zero).mp (Multiset.count_pos.mp (Nat.zero_le _ |>.trans_lt (e i).2.isLt)))
    have h := he.pow m
    rw [hF] at h
    obtain ⟨v,hv⟩ := h.exists_hasEigenvector
    apply smul_left_injective ℂ hv.2
    change ε i ^ m • v = (1:ℂ) • v
    rw [← hv.apply_eq_smul,one_smul]
    rfl
  · have he : F.charpoly.eval z = ∏ i, (z - ε i) := by
      rw [hs.eval_eq_prod_roots,F.charpoly_monic.leadingCoeff,one_mul,
        ← Multiset.map_univ]
      exact (Fintype.prod_equiv e _ (fun x : S => z - x.1) (fun i => rfl)).symm
    have ht : 1 - z⁻¹ • F = z⁻¹ • (algebraMap ℂ (Module.End ℂ W) z - F) := by
      rw [smul_sub,Algebra.algebraMap_eq_smul_one,inv_smul_smul₀ hz]
    rw [ht,LinearMap.det_smul,← F.eval_charpoly,he,Finset.prod_inv_distrib]
    congr 1
    rw [show (z⁻¹) ^ finrank ℂ W = ∏ _i : Fin (finrank ℂ W), z⁻¹ by simp,
      ← Finset.prod_mul_distrib]
    exact Finset.prod_congr rfl fun i _ => by rw [mul_sub,inv_mul_cancel₀ hz,div_eq_mul_inv,mul_comm]

set_option maxHeartbeats 660000 in
lemma single_error {z w : ℂ} {m : ℕ} (hm : 0 < m) (hw : w ^ m = 1)
    {B : ℝ} (hb : 2 ≤ B) (hz : B ≤ ‖z‖) : ‖(1-w/z)⁻¹ - 1‖ ≤ 2 / B := by
  have hw' : ‖w‖ = 1 := (pow_left_inj₀ (norm_nonneg _) zero_le_one hm.ne').mp
    (by rw [← norm_pow,hw,norm_one,one_pow])
  have he := norm_sub_norm_le z w
  rw [hw'] at he
  have ht : 0 < ‖z - w‖ := by linarith
  have h0 : z ≠ 0 := norm_pos_iff.mp (by linarith)
  have h1 : z-w ≠ 0 := norm_pos_iff.mp ht
  rw [show (1-w/z)⁻¹ - 1 = w/(z-w) by
    rw [← div_self h0,← sub_div,inv_div]
    field_simp
    ring,norm_div,hw',div_le_div_iff₀ ht (by linarith)]
  linarith

set_option maxHeartbeats 660000 in
open scoped Classical in
lemma prod_error {ι : Type*} (S : Finset ι) (f : ι → ℂ) {x : ℝ} (hx : 0 ≤ x)
    (hf : ∀ i, ‖f i - 1‖ ≤ x) :
    ‖(∏ i ∈ S, f i) - 1‖ ≤ (1+x) ^ S.card - 1 := by
  induction S using Finset.induction_on with
  | empty => simp
  | @insert i S hi ih =>
    rw [Finset.prod_insert hi,Finset.card_insert_of_notMem hi,pow_succ]
    have hfi : ‖f i‖ ≤ 1+x := by
      have h := norm_sub_norm_le (f i) 1
      rw [norm_one] at h
      linarith [hf i]
    rw [show f i * (∏ j ∈ S, f j) - 1 =
        f i * ((∏ j ∈ S, f j) - 1) + (f i - 1) by ring]
    refine (norm_add_le _ _).trans ?_
    rw [norm_mul]
    exact (add_le_add (mul_le_mul hfi ih (norm_nonneg _) (by linarith)) (hf i)).trans
      (by apply le_of_eq; ring)

set_option maxHeartbeats 660000 in
lemma power_error (x : ℝ) (hx : 0 ≤ x) (h1 : x ≤ 1) (n : ℕ) :
    (1+x) ^ n - 1 ≤ (2^n - 1) * x := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ,pow_succ]
    have h := mul_le_mul_of_nonneg_right h1 (show 0 ≤ (2:ℝ)^n-1 by
      exact sub_nonneg.mpr (one_le_pow₀ (by norm_num)))
    nlinarith [mul_le_mul_of_nonneg_right ih hx,mul_le_mul_of_nonneg_right h hx]

set_option maxHeartbeats 660000 in
lemma factor_bound (F : Module.End ℂ W) (m : ℕ) (hm : 0 < m) (hF : F ^ m = 1)
    (N n : ℕ) (hN : 2 ≤ N) (hW : finrank ℂ W ≤ n)
    (s : ℂ) (t : ℝ) (ht : 1 < t) (hs : t ≤ s.re) :
    ∃ ε : Fin (finrank ℂ W) → ℂ, (∀ i, ε i ^ m = 1) ∧
      ‖artinDetLocalFactor F N s‖ = ∏ i, ‖1 - ε i / ((N : ℂ) ^ s)‖⁻¹ ∧
      ‖artinDetLocalFactor F N s - 1‖ ≤ (1 + 2 / (N : ℝ) ^ t) ^ n - 1 := by
  obtain ⟨ε,he,hd⟩ := eigen_products F m hF
  have h2 : (2:ℝ) ≤ N := by exact_mod_cast hN
  have h1 : (1:ℝ) ≤ N := by linarith
  have hb : 2 ≤ (N:ℝ)^t :=
    h2.trans ((Real.rpow_one _).symm.le.trans (Real.rpow_le_rpow_of_exponent_le h1 ht.le))
  have hz : (N:ℝ)^t ≤ ‖(N:ℂ)^s‖ := by
    rw [Complex.norm_natCast_cpow_of_pos (by omega : 0 < N)]
    exact Real.rpow_le_rpow_of_exponent_le h1 hs
  have h0 : (N:ℂ)^s ≠ 0 := norm_pos_iff.mp (by linarith)
  refine ⟨ε,he,?_,?_⟩
  · rw [artinDetLocalFactor,hd _ h0,norm_prod]
    simp only [norm_inv]
  · rw [artinDetLocalFactor,hd _ h0]
    refine (prod_error _ _ (by positivity : 0 ≤ 2 / (N:ℝ)^t)
      (fun i => single_error hm (he i) hb hz)).trans ?_
    rw [Finset.card_univ,Fintype.card_fin]
    exact sub_le_sub_right (pow_le_pow_right₀ (le_add_of_nonneg_right (by positivity)) hW) _

lemma norm_two {K : Type*} [Field K] [NumberField K] (p : HeightOneSpectrum (𝓞 K)) :
    2 ≤ Ideal.absNorm p.asIdeal := by
  have h0 := Ideal.absNorm_eq_zero_iff.not.mpr p.ne_bot
  have h1 := Ideal.absNorm_eq_one_iff.not.mpr p.isMaximal.ne_top
  omega
end NumberField.ArtinEuler

namespace NumberField
open ArtinEuler

set_option maxHeartbeats 660000 in
theorem artinDetLocalFactor_eigenvalues_and_bound
    {W : Type*} [AddCommGroup W] [Module ℂ W] [FiniteDimensional ℂ W]
    (F : Module.End ℂ W) (m : ℕ) (hm : 0 < m) (hF : F ^ m = 1)
    (N n : ℕ) (hN : 2 ≤ N) (hW : Module.finrank ℂ W ≤ n)
    (s : ℂ) (t : ℝ) (ht : 1 < t) (hs : t ≤ s.re) :
    ∃ ε : Fin (Module.finrank ℂ W) → ℂ,
      (∀ i, ε i ^ m = 1) ∧
      ‖artinDetLocalFactor F N s‖ = ∏ i, ‖1 - ε i / ((N : ℂ) ^ s)‖⁻¹ ∧
      ‖artinDetLocalFactor F N s‖ ≤ (1 + 2 / (N : ℝ) ^ t) ^ n := by
  obtain ⟨ε,he,hd,hb⟩ := ArtinEuler.factor_bound F m hm hF N n hN hW s t ht hs
  refine ⟨ε,he,hd,?_⟩
  have h := norm_sub_norm_le (artinDetLocalFactor F N s) 1
  rw [norm_one] at h
  exact (sub_le_sub_iff_right 1).mp (h.trans hb)

end NumberField
