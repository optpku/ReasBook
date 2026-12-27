/-
Copyright (c) 2026 Yankun Wang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yankun Wang
-/
module

public import NumberFields_Keune_2023.Ch13.Proposition_13_97
public import NumberFields_Keune_2023.Ch13.Proposition_13_99_PrimeValue
public import NumberFields_Keune_2023.Ch8.Remark_8_89_DirichletDensity
public import NumberFields_Keune_2023.Ch8.Corollary_8_90

@[expose] public noncomputable section
universe u
open IsDedekindDomain
open scoped NumberField nonZeroDivisors WithZero
namespace NumberField.Modulus.NFDensity
open Filter Topology
set_option backward.isDefEq.respectTransparency false
variable {K : Type u} [Field K] [NumberField K] (M : Modulus K)

section

variable (χ : DirichletChar K M)

set_option maxHeartbeats 1300000 in
open scoped Classical in
lemma coprime_mul (a b : (Ideal (𝓞 K))⁰) :
    FractionalIdeal.mk0 K (a*b) ∈ M.coprimeSubgroup ↔
      FractionalIdeal.mk0 K a ∈ M.coprimeSubgroup ∧ FractionalIdeal.mk0 K b ∈ M.coprimeSubgroup := by
  rw [map_mul]
  refine ⟨fun h => ?_,fun h => M.coprimeSubgroup.mul_mem h.1 h.2⟩
  have hh (p : HeightOneSpectrum (𝓞 K)) (hp : 0 < M.finiteExponent p) :
      FractionalIdeal.count K p (a.val : FractionalIdeal (𝓞 K)⁰ K) = 0 ∧
      FractionalIdeal.count K p (b.val : FractionalIdeal (𝓞 K)⁰ K) = 0 := by
    have he := h p hp
    rw [_root_.Units.val_mul,FractionalIdeal.count_mul K p (_root_.Units.ne_zero _) (_root_.Units.ne_zero _),
      FractionalIdeal.coe_mk0,FractionalIdeal.coe_mk0] at he
    have ha := FractionalIdeal.count_coe_nonneg K p a.val
    have hb := FractionalIdeal.count_coe_nonneg K p b.val
    omega
  exact ⟨fun p hp => (hh p hp).1, fun p hp => (hh p hp).2⟩

set_option maxHeartbeats 1300000 in
open scoped Classical in
lemma ideal_char : IsIdealCharacter (dirichletCharCoeff M χ) := by
  constructor
  · intro a b
    unfold dirichletCharCoeff
    split
    · rename_i h
      obtain ⟨ha,hb⟩ := (coprime_mul M a b).mp h
      have he : idealClass M (a*b) h = idealClass M a ha * idealClass M b hb := by
        unfold idealClass
        rw [← map_mul]
        exact congrArg _ (Subtype.ext (map_mul (FractionalIdeal.mk0 K) a b))
      rw [dif_pos ha,dif_pos hb,he,map_mul,_root_.Units.val_mul]
    · rename_i h
      rw [coprime_mul] at h
      by_cases ha : FractionalIdeal.mk0 K a ∈ M.coprimeSubgroup
      · rw [dif_neg (show FractionalIdeal.mk0 K b ∉ M.coprimeSubgroup from fun hb => h ⟨ha,hb⟩),mul_zero]
      · rw [dif_neg ha,zero_mul]
  · intro a
    unfold dirichletCharCoeff
    split
    · exact Or.inl (NFRay.norm_char M χ _)
    · exact Or.inr rfl

open scoped Classical in
lemma at_one : dirichletCharCoeff M χ 1 = 1 := by
  have hc : FractionalIdeal.mk0 K 1 ∈ M.coprimeSubgroup := by rw [map_one];exact M.coprimeSubgroup.one_mem
  have h : idealClass M 1 hc = 1 := by
    unfold idealClass
    rw [show (⟨FractionalIdeal.mk0 K 1,hc⟩ : M.coprimeSubgroup) = 1 from Subtype.ext (map_one _),map_one]
  unfold dirichletCharCoeff
  rw [dif_pos hc,h,map_one,_root_.Units.val_one]

def primes (s : ℝ) : ℂ :=
  ∑' p, Ideal.characterPrimeTerm (dirichletCharCoeff M χ) (s : ℂ) p

lemma exponential {s : ℝ} (hs : 1 < s) :
    Complex.exp (Ideal.idealCharacterEulerLog (dirichletCharCoeff M χ) (s:ℂ)) =
      dirichletCharLSeries M χ s :=
  Ideal.exp_idealCharacterEulerLog _ (ideal_char M χ) (at_one M χ) _ hs

set_option maxHeartbeats 1300000 in
lemma log_diff :
    ∃ C : ℝ, ∀ᶠ s : ℝ in 𝓝[>] 1,
      |Real.log ‖dirichletCharLSeries M χ s‖ - (primes M χ s).re| ≤ C := by
  have hb := Ideal.idealCharacter_log_boundedDifference _ (ideal_char M χ) (at_one M χ)
  unfold Asymptotics.IsBoundedDifferenceNear at hb
  obtain ⟨C,hC⟩ := hb.bound
  have ht : Tendsto (fun s : ℝ => (s : ℂ)) (𝓝[>] 1) (𝓝[{z : ℂ | 1 < z.re}] (1 : ℂ)) := by
    apply tendsto_nhdsWithin_iff.mpr
    constructor
    · simpa using (Complex.continuous_ofReal.tendsto (1 : ℝ)).mono_left
        (nhdsWithin_le_nhds : 𝓝[>] (1 : ℝ) ≤ 𝓝 (1 : ℝ))
    · exact self_mem_nhdsWithin
  refine ⟨C,?_⟩
  filter_upwards [ht.eventually hC,self_mem_nhdsWithin] with s h hs
  have hd : ‖Ideal.idealCharacterEulerLog (dirichletCharCoeff M χ) (s:ℂ) - primes M χ s‖ ≤ C := by
    simpa only [primes,Pi.sub_apply,norm_one,mul_one] using h
  rw [← exponential M χ hs,Complex.norm_exp,Real.log_exp,← Complex.sub_re]
  exact (Complex.abs_re_le_norm _).trans hd

end

section

def D (s : ℝ) := -Real.log (s-1)

lemma real_one : Tendsto (fun s : ℝ => (s:ℂ)) (𝓝[>] 1) (𝓝 1) := by
  simpa using (Complex.continuous_ofReal.tendsto (1 : ℝ)).mono_left
    (nhdsWithin_le_nhds : 𝓝[>] (1 : ℝ) ≤ 𝓝 (1 : ℝ))

set_option maxHeartbeats 1300000 in
lemma normalize (a : ℝ) (G E : ℝ → ℝ) (l : ℝ)
    (he : Tendsto E (𝓝[>] 1) (𝓝 l))
    (hb : ∃ C : ℝ, ∀ᶠ s : ℝ in 𝓝[>] 1, |E s + a * D s - G s| ≤ C) :
    Tendsto (fun s => G s / D s) (𝓝[>] 1) (𝓝 a) := by
  have hd : Tendsto D (𝓝[>] 1) atTop := tendsto_neg_log_sub_one_nhdsGT_one_atTop
  obtain ⟨C,hC⟩ := hb
  have hh : Tendsto (fun s => G s / D s - a) (𝓝[>] 1) (𝓝 0) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le'
      ((he.sub_const C).div_atTop hd) ((he.add_const C).div_atTop hd) ?_ ?_
    all_goals
      filter_upwards [hC,hd.eventually (eventually_gt_atTop (0:ℝ))] with s h hs
      obtain ⟨h₁,h₂⟩ := abs_le.mp h
      rw [show G s / D s - a = (G s - a*D s) / D s by field_simp]
      apply div_le_div_of_nonneg_right _ hs.le
      linarith
  simpa using hh.add_const a

variable (χ : DirichletChar K M)

lemma nonvanish {s : ℝ} (hs : 1 < s) : dirichletCharLSeries M χ s ≠ 0 := by
  rw [← exponential M χ hs]
  exact Complex.exp_ne_zero _

set_option maxHeartbeats 1300000 in
lemma analytic_limit (F : ℂ → ℂ) (hf : AnalyticAt ℂ F 1)
    (he : ∀ s : ℝ, 1 < s → F s = dirichletCharLSeries M χ s) :
    ∃ a : ℝ, a ≤ 0 ∧ Tendsto (fun s => (primes M χ s).re / D s) (𝓝[>] 1) (𝓝 a) := by
  have hn : ¬∀ᶠ z in 𝓝 (1:ℂ), F z = 0 := by
    intro h
    obtain ⟨s,hz,hs⟩ := ((real_one.eventually h).and self_mem_nhdsWithin).exists
    exact nonvanish M χ hs ((he s hs).symm.trans hz)
  obtain ⟨n,g,hg,hg0,hfac⟩ := hf.exists_eventuallyEq_pow_smul_nonzero_iff.mpr hn
  refine ⟨-(n:ℝ),by simp,normalize _ _ (fun s => Real.log ‖g (s:ℂ)‖) _
    ((hg.continuousAt.tendsto.comp real_one).norm.log (norm_ne_zero_iff.mpr hg0)) ?_⟩
  obtain ⟨C,hC⟩ := log_diff M χ
  refine ⟨C,?_⟩
  filter_upwards [hC,real_one.eventually hfac,self_mem_nhdsWithin,
    (hg.continuousAt.tendsto.comp real_one).eventually (eventually_ne_nhds hg0)] with s h heq hs hg'
  change 1 < s at hs
  change g (s:ℂ) ≠ 0 at hg'
  have hp := sub_pos.mpr hs
  rw [← he s hs,heq,smul_eq_mul,norm_mul,norm_pow,← Complex.ofReal_one,
    ← Complex.ofReal_sub,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hp,
    Real.log_mul (pow_ne_zero _ hp.ne') (norm_ne_zero_iff.mpr hg'),Real.log_pow] at h
  unfold D
  convert h using 3
  ring

set_option maxHeartbeats 1300000 in
lemma pole_limit (c : ℂ) (hc : c ≠ 0)
    (he : Tendsto (fun s : ℝ => ((s:ℂ)-1)*dirichletCharLSeries M χ s) (𝓝[>] 1) (𝓝 c)) :
    Tendsto (fun s => (primes M χ s).re / D s) (𝓝[>] 1) (𝓝 1) := by
  refine normalize _ _ _ _ (he.norm.log (norm_ne_zero_iff.mpr hc)) ?_
  obtain ⟨C,hC⟩ := log_diff M χ
  refine ⟨C,?_⟩
  filter_upwards [hC,self_mem_nhdsWithin] with s h hs
  have hp : 0 < s-1 := sub_pos.mpr hs
  dsimp only [D]
  rw [norm_mul,← Complex.ofReal_one,← Complex.ofReal_sub,Complex.norm_real,Real.norm_eq_abs,
    abs_of_pos hp,Real.log_mul hp.ne' (norm_ne_zero_iff.mpr (nonvanish M χ hs)),one_mul]
  convert h using 3
  ring

end

end NumberField.Modulus.NFDensity
