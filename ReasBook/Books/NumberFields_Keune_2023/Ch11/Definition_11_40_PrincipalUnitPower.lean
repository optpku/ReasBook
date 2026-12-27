/-
Copyright (c) 2026 Yankun Wang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yankun Wang
-/
module

public import NumberFields_Keune_2023.Ch11.Lemma_11_41_PrincipalUnits
public import Mathlib.Analysis.Normed.Module.Basic
public import Mathlib.NumberTheory.LocalField.Basic
public import Mathlib.Analysis.SpecificLimits.Basic
public import Mathlib.NumberTheory.Padics.RingHoms
public import Mathlib.Topology.MetricSpace.Pseudo.Lemmas
import Mathlib.Algebra.Ring.GeomSum

@[expose] public section

noncomputable section

open Filter Topology
open scoped WithZero

universe u

open IsLocalRing MonoidWithZeroHom.ValueGroup₀

section Arithmetic

variable {F : Type*} [Field F] (v : Valuation F ℤᵐ⁰)

private theorem valuation_pow_sub_one_le (x : F) (hx : v x ≤ 1) (n : ℕ) :
    v (x ^ n - 1) ≤ v (x - 1) := by
  rw [← geom_sum_mul]
  have hsum : v (∑ i ∈ Finset.range n, x ^ i) ≤ 1 := by
    change (∑ i ∈ Finset.range n, x ^ i) ∈ v.valuationSubring
    exact v.valuationSubring.toSubring.sum_mem (fun i _ =>
      v.valuationSubring.toSubring.pow_mem hx i)
  rw [map_mul]
  simpa only [one_mul] using mul_le_mul_left hsum (v (x - 1))

/-- Integer powers of valuation-one elements preserve the valuation bound on the difference from one. -/
theorem valuation_zpow_sub_one_le (x : F) (hx : v x = 1) (n : ℤ) :
    v (x ^ n - 1) ≤ v (x - 1) := by
  cases n with
  | ofNat n =>
    simpa only [Int.ofNat_eq_natCast, zpow_natCast] using valuation_pow_sub_one_le v x hx.le n
  | negSucc n =>
    rw [zpow_negSucc]
    let y := x ^ (n + 1)
    have hy : v y = 1 := by simp [y, hx]
    have hy0 : y ≠ 0 := fun h => by simp [h] at hy
    change v (y⁻¹ - 1) ≤ v (x - 1)
    have hdiv : y⁻¹ - 1 = -(y - 1) * y⁻¹ := by
      field_simp [hy0]
      ring
    rw [hdiv, map_mul, v.map_neg, map_inv₀, hy, inv_one, mul_one]
    exact valuation_pow_sub_one_le v x hx.le (n + 1)

private theorem valuation_pow_prime_sub_one_le {p : ℕ}
    [CharP (ResidueField v.valuationSubring) p]
    (x : F) (hx : v (x - 1) < 1) :
    v (x ^ p - 1) ≤ WithZero.exp (-1 : ℤ) * v (x - 1) := by
  have hxval : v x = 1 := by
    have h := v.map_one_add_of_lt hx
    rwa [add_comm (1 : F), sub_add_cancel] at h
  let y : v.valuationSubring := ⟨x, hxval.le⟩
  -- The geometric factor of `x ^ p - 1` reduces to `p = 0` in the residue field.
  let g : v.valuationSubring := ∑ i ∈ Finset.range p, y ^ i
  have hy : residue v.valuationSubring y = 1 := by
    apply sub_eq_zero.mp
    rw [← map_one (residue v.valuationSubring), ← map_sub, residue_eq_zero_iff]
    exact (v.mem_maximalIdeal_iff).mpr (show v (x - 1) < 1 from hx)
  have hg : residue v.valuationSubring g = 0 := by
    simp [g, hy, CharP.cast_eq_zero]
  have hgv : v (g : F) < 1 :=
    (v.mem_maximalIdeal_iff).mp ((residue_eq_zero_iff g).mp hg)
  have hgle : v (g : F) ≤ WithZero.exp (-1 : ℤ) := by
    by_cases h0 : v (g : F) = 0
    · simp [h0]
    apply (WithZero.log_le_iff_le_exp h0).mp
    have h : WithZero.log (v (g : F)) < 0 := (WithZero.log_lt_iff_lt_exp h0).mpr (by simpa using hgv)
    omega
  rw [← geom_sum_mul, map_mul]
  have hgv' : v (∑ i ∈ Finset.range p, x ^ i) ≤ WithZero.exp (-1 : ℤ) := by
    simpa [g, y] using hgle
  exact mul_le_mul_left hgv' (v (x - 1))

private theorem valuation_zpow_sub_one_of_dvd {p : ℕ}
    [CharP (ResidueField v.valuationSubring) p]
    (x : F) (hx : v (x - 1) < 1) (n : ℕ) {z : ℤ} (hz : (p : ℤ) ^ n ∣ z) :
    v (x ^ z - 1) ≤ WithZero.exp (-(n : ℤ)) := by
  have hxval : v x = 1 := by
    have h := v.map_one_add_of_lt hx
    rwa [add_comm (1 : F), sub_add_cancel] at h
  have hpow (m : ℕ) : v (x ^ (p ^ m) - 1) ≤ WithZero.exp (-(m : ℤ)) := by
    induction m with
    | zero => simpa using hx.le
    | succ m ih =>
      have hxm := (valuation_pow_sub_one_le v x hxval.le (p ^ m)).trans_lt hx
      rw [pow_succ p, pow_mul]
      refine (valuation_pow_prime_sub_one_le v _ hxm).trans ?_
      rw [Nat.cast_succ, neg_add_rev, WithZero.exp_add]
      exact mul_le_mul_right ih (WithZero.exp (-1 : ℤ))
  obtain ⟨k, rfl⟩ := hz
  rw [← Nat.cast_pow, zpow_mul, zpow_natCast]
  have hy : v (x ^ (p ^ n)) = 1 := by simp [hxval]
  exact (valuation_zpow_sub_one_le v _ hy k).trans (hpow n)

end Arithmetic

open Filter Topology MonoidWithZeroHom.ValueGroup₀

section Convergence

variable {F : Type*} [Field F] [ValuativeRel F] [UniformSpace F] [IsUniformAddGroup F]
    [IsNonarchimedeanLocalField F]
variable (v : Valuation F ℤᵐ⁰) [v.Compatible] {p : ℕ} [Fact p.Prime]
    [CharP (ResidueField v.valuationSubring) p]

private theorem eventually_dvd_of_padicInt_tendsto_zero {ι : Type*} {l : Filter ι}
    {a : ι → ℤ} (ha : Tendsto (fun i => (a i : ℤ_[p])) l (𝓝 0)) (n : ℕ) :
    ∀ᶠ i in l, (p : ℤ) ^ n ∣ a i := by
  have hr : 0 < (p : ℝ) ^ (-n : ℤ) := zpow_pos (by exact_mod_cast (Fact.out : p.Prime).pos) _
  filter_upwards [ha.eventually (Metric.ball_mem_nhds (0 : ℤ_[p]) hr)] with i hi
  apply (Padic.norm_int_le_pow_iff_dvd (a i) n).mp
  simpa only [Metric.mem_ball, dist_zero_right, PadicInt.norm_def, PadicInt.coe_intCast] using (Metric.mem_ball.mp hi).le

private theorem tendsto_principal_zpow_sub_zero {ι : Type*} {l : Filter ι} {a b : ι → ℤ}
    {x : F} (hx : v (x - 1) < 1) {z : ℤ_[p]}
    (ha : Tendsto (fun i => (a i : ℤ_[p])) l (𝓝 z))
    (hb : Tendsto (fun i => (b i : ℤ_[p])) l (𝓝 z)) :
    Tendsto (fun i => x ^ (a i) - x ^ (b i)) l (𝓝 0) := by
  have hab : Tendsto (fun i => ((a i - b i : ℤ) : ℤ_[p])) l (𝓝 0) := by
    simpa only [Int.cast_sub, sub_self] using ha.sub hb
  have hxval : v x = 1 := by
    have h := v.map_one_add_of_lt hx
    rwa [add_comm (1 : F), sub_add_cancel] at h
  have hx0 : x ≠ 0 := fun h => by simp [h] at hxval
  refine (v.hasBasis_nhds_zero).tendsto_right_iff.mpr ?_
  intro γ _
  have hγ : embedding γ.val ≠ (0 : ℤᵐ⁰) := (map_ne_zero embedding).mpr γ.ne_zero
  obtain ⟨n, hn⟩ := WithZero.exists_exp_neg_natCast_lt hγ
  filter_upwards [eventually_dvd_of_padicInt_tendsto_zero hab n] with i hi
  change v.restrict (x ^ a i - x ^ b i) < γ.val
  rw [v.restrict_lt_iff_lt_embedding]
  have heq : x ^ a i - x ^ b i = (x ^ (a i - b i) - 1) * x ^ b i := by
    rw [sub_mul, one_mul, ← zpow_add₀ hx0, sub_add_cancel]
  rw [heq, map_mul, map_zpow₀, hxval, one_zpow, mul_one]
  exact (valuation_zpow_sub_one_of_dvd v x hx n hi).trans_lt hn

end Convergence

namespace ValuationSubring

variable {F : Type u} [Field F] [ValuativeRel F] [UniformSpace F] [IsUniformAddGroup F]
  [IsNonarchimedeanLocalField F]

theorem continuous_coe_units : Continuous (fun x : Fˣ ↦ (x : F)) :=
  Units.continuous_val

/-- For every `n` the canonical integer approximation `z.appr n` is congruent to `z` modulo
`p ^ n`. -/
theorem appr_null {p : ℕ} [Fact p.Prime] (z : ℤ_[p]) (n : ℕ) :
    z - ((z.appr n : ℤ) : ℤ_[p]) ∈ Ideal.span {((p : ℕ) : ℤ_[p]) ^ n} := by
  simpa only [Int.cast_natCast] using z.appr_spec n

/-- The real numbers `p ^ (-n)` tend to `0`; this is the bound along which the approximation
errors of `z.appr n` vanish. -/
theorem tendsto_pow_p_neg (p : ℕ) [Fact p.Prime] :
    Tendsto (fun n : ℕ ↦ (p : ℝ) ^ (-n : ℤ)) atTop (𝓝 0) := by
  have hp : 1 < (p : ℝ) := by exact_mod_cast (Fact.out : p.Prime).one_lt
  simpa only [zpow_neg, zpow_natCast, inv_pow] using
    tendsto_pow_atTop_nhds_zero_of_lt_one (inv_nonneg.mpr (by positivity : 0 ≤ (p : ℝ)))
      (inv_lt_one_of_one_lt₀ hp)

theorem tendsto_appr {p : ℕ} [Fact p.Prime] (z : ℤ_[p]) :
    Tendsto (fun n : ℕ ↦ ((z.appr n : ℤ) : ℤ_[p])) atTop (𝓝 z) := by
  apply tendsto_iff_norm_sub_tendsto_zero.mpr
  apply squeeze_zero (fun _ => norm_nonneg _) _ (tendsto_pow_p_neg p)
  intro n
  rw [norm_sub_rev]
  exact (PadicInt.norm_le_pow_iff_mem_span_pow _ n).mpr (appr_null z n)

/-- The differences `z.appr (n+1) - z.appr n` of consecutive canonical approximations tend to `0`
in `ℤ_p`; this is the `p`-adic convergence of the exponent sequence `zₙ = z.appr n`. -/
theorem appr_diff_tendsto_zero {p : ℕ} [Fact p.Prime] (z : ℤ_[p]) :
    Tendsto (fun n : ℕ ↦ (((z.appr (n + 1) : ℤ) - (z.appr n : ℤ)) : ℤ_[p]))
      atTop (𝓝 0) := by
  simpa only [Int.cast_sub, sub_self, Function.comp_def] using
    ((tendsto_appr z).comp (tendsto_add_atTop_nat 1)).sub (tendsto_appr z)

namespace principalUnitGroup

noncomputable def zpow (v : Valuation F ℤᵐ⁰) [v.Compatible] {p : ℕ} [Fact p.Prime]
    [CharP (IsLocalRing.ResidueField v.valuationSubring) p]
    (z : ℤ_[p]) (α : v.valuationSubring.principalUnitGroup) :
    v.valuationSubring.principalUnitGroup :=
  Filter.lim (Filter.map (fun n : ℕ ↦ α ^ (z.appr n : ℤ)) atTop)

/-- Any sequence of integer exponents converging to `z` gives the defining limit of the
principal-unit power. -/
theorem zpow_tendsto_of_approx (v : Valuation F ℤᵐ⁰) [v.Compatible] {p : ℕ}
    [Fact p.Prime] [CharP (IsLocalRing.ResidueField v.valuationSubring) p]
    (α : v.valuationSubring.principalUnitGroup)
    {f : ℕ → ℤ} {z : ℤ_[p]} (hz : Tendsto (fun n => (f n : ℤ_[p])) atTop (𝓝 z)) :
    Tendsto (fun n => α ^ (f n)) atTop (𝓝 (zpow v z α)) := by
  let A := v.valuationSubring.principalUnitGroup
  let x : F := (α : Fˣ)
  have hx : v (x - 1) < 1 :=
    v.isEquiv_valuation_valuationSubring.lt_one_iff_lt_one.mpr α.property
  let a : ℕ → ℤ := fun n => z.appr n
  have ha : Tendsto (fun n => (a n : ℤ_[p])) atTop (𝓝 z) := tendsto_appr z
  have hc : CauchySeq (fun n => x ^ (a n)) := by
    apply (IsUniformAddGroup.cauchy_map_iff_tendsto atTop _).mpr
    exact ⟨inferInstance, tendsto_principal_zpow_sub_zero v hx
      (ha.comp tendsto_fst) (ha.comp tendsto_snd)⟩
  obtain ⟨y, hy⟩ := cauchySeq_tendsto_of_complete hc
  have hcoerce (n : ℤ) : (((α ^ n : A) : Fˣ) : F) = x ^ n := by
    simp only [Subgroup.coe_zpow, Units.val_zpow_eq_zpow_val, x]
  have hball : IsClosed {y : F | v (y - 1) < 1} := by
    have hcont : Continuous (fun y : F => y - 1) := by fun_prop
    simpa only [Set.preimage_setOf_eq, Valuation.restrict_lt_one_iff] using
      (v.isClosed_ball 1).preimage hcont
  have hyval : v (y - 1) < 1 := hball.mem_of_tendsto hy (Eventually.of_forall fun n => by
    change v (x ^ (a n) - 1) < 1
    have hmem := (v.valuationSubring.mem_principalUnitGroup_iff ((α ^ a n : A) : Fˣ)).mp
      (α ^ a n : A).property
    exact v.isEquiv_valuation_valuationSubring.lt_one_iff_lt_one.mpr
      (by simpa only [hcoerce] using hmem))
  have hy0 : y ≠ 0 := by
    intro h
    simp [h, v.map_neg] at hyval
  let yA : A := ⟨Units.mk0 y hy0, v.isEquiv_valuation_valuationSubring.lt_one_iff_lt_one.mp hyval⟩
  have hyA : ((yA : Fˣ) : F) = y := rfl
  have hEmb : IsEmbedding (fun a : A => ((a : Fˣ) : F)) :=
    (Units.isEmbedding_val₀ : IsEmbedding (Units.val : Fˣ → F)).comp .subtypeVal
  have hcanon : Tendsto (fun n => α ^ a n) atTop (𝓝 yA) := by
    apply hEmb.tendsto_nhds_iff.mpr
    simpa only [Function.comp_def, hcoerce, hyA] using hy
  have heq : zpow v z α = yA := hcanon.limUnder_eq
  rw [heq]
  apply hEmb.tendsto_nhds_iff.mpr
  have hdiff := tendsto_principal_zpow_sub_zero v hx hz ha
  have ht : Tendsto (fun n => x ^ f n) atTop (𝓝 y) := by
    simpa only [sub_add_cancel, zero_add] using hdiff.add hy
  simpa only [Function.comp_def, hcoerce, hyA] using ht

/-- Defining limit in the group of principal units: the powers
`α ^ (z.appr n)` converge to `α ^ z` in `1 + 𝔭_F`. -/
theorem zpow_spec (v : Valuation F ℤᵐ⁰) [v.Compatible] {p : ℕ} [Fact p.Prime]
    [CharP (IsLocalRing.ResidueField v.valuationSubring) p]
    (z : ℤ_[p]) (α : v.valuationSubring.principalUnitGroup) :
    Tendsto (fun n : ℕ ↦ ((α : Fˣ) ^ (z.appr n : ℤ))) atTop (𝓝 (zpow v z α : Fˣ)) := by
  simpa only [Function.comp_def, Subgroup.coe_zpow] using
    continuous_subtype_val.continuousAt.tendsto.comp
      (zpow_tendsto_of_approx v α (tendsto_appr z))

/-- Bridge from the subgroup limit to the local field: the powers
`α ^ (z.appr n)` converge to `α ^ z` in `F`, as a consequence of `zpow_spec` transported along
the unit embedding `Fˣ → F`. -/
theorem zpow_spec_tendsto (v : Valuation F ℤᵐ⁰) [v.Compatible] {p : ℕ} [Fact p.Prime]
    [CharP (IsLocalRing.ResidueField v.valuationSubring) p]
    (z : ℤ_[p]) (α : v.valuationSubring.principalUnitGroup) :
    Tendsto (fun n : ℕ ↦ ((α : Fˣ) : F) ^ (z.appr n : ℤ)) atTop
      (𝓝 (((zpow v z α : v.valuationSubring.principalUnitGroup) : Fˣ) : F)) := by
  simpa only [Function.comp_def, Units.val_zpow_eq_zpow_val] using
    continuous_coe_units.continuousAt.tendsto.comp (zpow_spec v z α)

/-- The selected power `α ^ z` is the principal-unit limit of `α ^ (z.appr n)`: any principal
unit which is such a limit equals `α ^ z`.  This makes the definition well posed as a function
of `z`. -/
theorem zpow_unique (v : Valuation F ℤᵐ⁰) [v.Compatible] {p : ℕ} [Fact p.Prime]
    [CharP (IsLocalRing.ResidueField v.valuationSubring) p]
    (z : ℤ_[p]) (α : v.valuationSubring.principalUnitGroup)
    {X : v.valuationSubring.principalUnitGroup}
    (hX : Tendsto (fun n : ℕ ↦ ((α : Fˣ) ^ (z.appr n : ℤ))) atTop (𝓝 (X : Fˣ))) :
    zpow v z α = X :=
  Subtype.ext (tendsto_nhds_unique (zpow_spec v z α) hX)

end principalUnitGroup

end ValuationSubring
