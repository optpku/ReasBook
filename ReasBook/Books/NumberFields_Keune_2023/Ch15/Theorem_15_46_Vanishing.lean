/-
Copyright (c) 2026 Yankun Wang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yankun Wang
-/
module

public import NumberFields_Keune_2023.Ch13.Theorem_13_101_Level

@[expose] public noncomputable section
universe u
open scoped NumberField nonZeroDivisors
open IsDedekindDomain Filter Topology
namespace NumberField.Modulus.NFDensity
set_option backward.isDefEq.respectTransparency false
variable {K : Type u} [Field K] [NumberField K] (M : Modulus K)

set_option maxHeartbeats 1700000 in
lemma zero_limit (χ : DirichletChar K M) (F : ℂ → ℂ) (hf : AnalyticAt ℂ F 1)
    (he : ∀ s : ℝ, 1 < s → F s = dirichletCharLSeries M χ s) (hz : F 1 = 0) :
    ∃ a : ℝ, a ≤ -1 ∧ Tendsto (fun s => (primes M χ s).re / D s) (𝓝[>] 1) (𝓝 a) := by
  have hn : ¬∀ᶠ z in 𝓝 (1:ℂ), F z = 0 := by
    intro h
    obtain ⟨s,hz,hs⟩ := ((real_one.eventually h).and self_mem_nhdsWithin).exists
    exact nonvanish M χ hs ((he s hs).symm.trans hz)
  obtain ⟨n,g,hg,hg0,hfac⟩ := hf.exists_eventuallyEq_pow_smul_nonzero_iff.mpr hn
  have hpos : 1 ≤ n := Nat.one_le_iff_ne_zero.mpr (by
    rintro rfl
    have hh := mem_of_mem_nhds hfac
    change F 1 = (1 - 1 : ℂ) ^ (0 : ℕ) • g 1 at hh
    simp only [hz,pow_zero,one_smul] at hh
    exact hg0 hh.symm)
  refine ⟨-(n:ℝ),neg_le_neg (by exact_mod_cast hpos),normalize _ _ (fun s => Real.log ‖g (s:ℂ)‖) _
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

set_option maxHeartbeats 1700000 in
open scoped Classical in
lemma nonzero_of_positive (X : Subgroup (DirichletChar K M)) [Finite X]
    {δ : ℝ} (hδ : HasDirichletDensity K (trivialPrimes X) δ) (hp : 0 < δ)
    (χ : DirichletChar K M) (hx : χ ∈ X) (hn : χ ≠ 1)
    (F : ℂ → ℂ) (hf : AnalyticAt ℂ F 1)
    (he : ∀ s : ℝ, 1 < s → F s = dirichletCharLSeries M χ s) : F 1 ≠ 0 := by
  intro hz
  letI : Fintype X := Fintype.ofFinite X
  let c : X := ⟨χ,hx⟩
  have hc : c ≠ 1 := fun h => hn (congrArg Subtype.val h)
  choose a ha ht using fun ψ : X => limit_one M ψ.val
  obtain ⟨b,hb,hb'⟩ := zero_limit M χ F hf he hz
  have hb'' : a c ≤ -1 := (tendsto_nhds_unique (ht c) hb').trans_le hb
  have hs : ∑ ψ : X, a ψ ≤ 0 := by
    calc
      _ ≤ ∑ ψ : X, ((if ψ = 1 then (1:ℝ) else 0) - if ψ = c then (1:ℝ) else 0) := by
        apply Finset.sum_le_sum
        intro ψ _
        by_cases h : ψ = c
        · subst ψ
          simpa [hc] using hb''
        by_cases h1 : ψ = 1
        · simpa [h,h1,Ne.symm hc] using ha ψ
        have hv : ψ.val ≠ 1 := fun e => h1 (Subtype.ext e)
        simpa [h,h1,hv] using ha ψ
      _ = _ := by simp [Finset.sum_sub_distrib]
  have hu : Tendsto (fun s => ∑ ψ : X,(primes M ψ.val s).re / D s)
      (𝓝[>] (1:ℝ)) (𝓝 (∑ ψ : X,a ψ)) :=
    tendsto_finsetSum _ fun ψ _ => ht ψ
  have hv := (NFBound.normalized hδ).const_mul (Nat.card X : ℝ)
  have eq : ∑ ψ : X, a ψ = (Nat.card X : ℝ) * δ := by
    refine tendsto_nhds_unique hu (hv.congr' ?_)
    filter_upwards [self_mem_nhdsWithin] with s hs
    rw [← Finset.sum_div,sum_primes M X s hs,mul_div_assoc]
    rfl
  exact (not_lt_of_ge hs) (eq.symm ▸ mul_pos (Nat.cast_pos.mpr Nat.card_pos) hp)

set_option maxHeartbeats 1700000 in
lemma positive_at_norm (L : Type u) [Field L] [NumberField L] [Algebra K L]
    [FiniteDimensional K L] : ∃ δ : ℝ, HasDirichletDensity K (trivialPrimes (NFBound.subgroup M L)) δ ∧
      0 < δ := by
  letI := NFBound.finite_level M L
  obtain ⟨δ,hd⟩ := exists_hasDirichletDensity_trivialPrimes (NFBound.subgroup M L)
  let B := {q : Ideal (𝓞 L) | q.IsMaximal ∧ q ∣ (M.induce L).finitePart}
  have hb : B.Finite := by
    apply ((Ideal.finite_factors (M.induce L).finitePart_ne_bot).image
      HeightOneSpectrum.asIdeal).subset
    intro q h
    letI := h.1
    exact ⟨⟨q,h.1.isPrime,NeZero.ne q⟩,h.2,rfl⟩
  have hl := NFBound.lower _ hd B hb (fun _ h => h.1)
    (fun q hq hf hn => NFBound.contract M q hq hf (fun h => hn ⟨hq,h⟩))
  exact ⟨δ,hd,pos_of_mul_pos_right (zero_lt_one.trans_le hl) (Nat.cast_nonneg _)⟩

end NumberField.Modulus.NFDensity
