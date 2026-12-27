/-
Copyright (c) 2026 Yankun Wang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yankun Wang
-/
module

public import NumberFields_Keune_2023.ReasLib.NumberTheory.NumberField.Ideal.CountingGrid
public import Mathlib.NumberTheory.NumberField.CanonicalEmbedding.NormLeOne
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.Analysis.SpecialFunctions.Complex.Arg

@[expose] public section

open Module NumberField NumberField.InfinitePlace NumberField.mixedEmbedding
  NumberField.Units dirichletUnitTheorem

namespace NumberField.mixedEmbedding.fundamentalCone

noncomputable section

open scoped NNReal

variable (K : Type*) [Field K] [NumberField K]

abbrev ChartIndex := InfinitePlace K ⊕ {w : InfinitePlace K // IsComplex w}

abbrev Signs := {w : InfinitePlace K // IsReal w} → Bool

open scoped Classical in
def radial (p : ChartIndex K → ℝ) (w : InfinitePlace K) : ℝ :=
  p (.inl w₀) * expMapBasis (K := K)
    (fun i ↦ if i = w₀ then 0 else p (.inl i)) w

def chart (σ : Signs K) (p : ChartIndex K → ℝ) : mixedSpace K :=
  (fun w ↦ if σ w then radial K p w.val else -radial K p w.val,
   fun w ↦ (radial K p w.val : ℂ) *
     Complex.exp (((2 * Real.pi * p (.inr w) - Real.pi : ℝ) : ℂ) * Complex.I))

set_option maxHeartbeats 1600000 in
lemma contDiff_expMapBasis_coord (w : InfinitePlace K) :
    ContDiff ℝ 1 (fun x : realSpace K ↦ expMapBasis (K := K) x w) := by
  let B : realSpace K ≃L[ℝ] realSpace K :=
    (completeBasis K).equivFun.symm.toContinuousLinearEquiv
  have hB : ContDiff ℝ 1 (fun x : realSpace K ↦ B x w) := by
    fun_prop
  simp only [expMapBasis_apply, expMap_apply]
  change ContDiff ℝ 1 (fun x : realSpace K ↦
    Real.exp ((w.mult : ℝ)⁻¹ * B x w))
  fun_prop

set_option maxHeartbeats 1600000 in
open scoped Classical in
lemma contDiff_radial (w : InfinitePlace K) :
    ContDiff ℝ 1 (fun p : ChartIndex K → ℝ ↦ radial K p w) := by
  let g : (ChartIndex K → ℝ) → realSpace K :=
    fun p i ↦ if i = w₀ then 0 else p (.inl i)
  have hg : ContDiff ℝ 1 g := by
    apply contDiff_pi.mpr
    intro i
    by_cases hi : i = w₀
    · simp only [g, if_pos hi]
      fun_prop
    · simp only [g, if_neg hi]
      fun_prop
  have he : ContDiff ℝ 1 (fun p : ChartIndex K → ℝ ↦
      expMapBasis (K := K) (g p) w) :=
    (contDiff_expMapBasis_coord K w).comp hg
  change ContDiff ℝ 1 (fun p : ChartIndex K → ℝ ↦
    p (.inl w₀) * expMapBasis (K := K) (g p) w)
  exact ContDiff.mul (by fun_prop) he

set_option maxHeartbeats 1600000 in
open scoped Classical in
lemma contDiff_chart (σ : Signs K) :
    ContDiff ℝ 1 (chart K σ) := by
  unfold chart
  apply ContDiff.prodMk
  · apply contDiff_pi.mpr
    intro w
    by_cases hw : σ w = true
    · simp only [if_pos hw]
      exact contDiff_radial K w.val
    · simp only [if_neg hw]
      exact (contDiff_radial K w.val).neg
  · apply contDiff_pi.mpr
    intro w
    have hr := contDiff_radial K w.val
    have hc : ContDiff ℝ 1 (fun p : ChartIndex K → ℝ ↦
        (radial K p w.val : ℂ)) := by
      exact Complex.ofRealCLM.contDiff.comp hr
    have ha : ContDiff ℝ 1 (fun p : ChartIndex K → ℝ ↦
        Complex.exp (((2 * Real.pi * p (.inr w) - Real.pi : ℝ) : ℂ) *
          Complex.I)) := by
      have ht : ContDiff ℝ 1 (fun p : ChartIndex K → ℝ ↦
          2 * Real.pi * p (.inr w) - Real.pi) := by fun_prop
      exact ((Complex.ofRealCLM.contDiff.comp ht).mul
        (contDiff_const (c := Complex.I))).cexp
    exact hc.mul ha

open scoped Classical in
lemma chart_lipschitz (σ : Signs K) :
    ∃ L : ℝ≥0, LipschitzOnWith L (chart K σ) (Set.Icc 0 1) := by
  have hf : ContDiffOn ℝ 1 (chart K σ) (Set.Icc 0 1) :=
    (contDiff_chart K σ).contDiffOn
  exact hf.exists_lipschitzOnWith (by simp) (convex_Icc _ _) isCompact_Icc

set_option maxHeartbeats 1600000 in
open scoped Classical in
lemma card_chartIndex :
    Fintype.card (ChartIndex K) = finrank ℚ K := by
  unfold ChartIndex
  rw [Fintype.card_sum, card_eq_nrRealPlaces_add_nrComplexPlaces]
  change nrRealPlaces K + nrComplexPlaces K + nrComplexPlaces K =
    finrank ℚ K
  rw [← card_add_two_mul_card_eq_rank]
  ring

end

end NumberField.mixedEmbedding.fundamentalCone

open Module NumberField NumberField.InfinitePlace NumberField.mixedEmbedding NumberField.Units dirichletUnitTheorem

namespace NumberField.mixedEmbedding.fundamentalCone

noncomputable section

open scoped NNReal

variable (K : Type*) [Field K] [NumberField K]

set_option maxHeartbeats 1600000 in
private lemma chart_eq_of_radial
    (x : mixedSpace K) (p : ChartIndex K → ℝ)
    (hr : ∀ w : InfinitePlace K, radial K p w = normAtAllPlaces x w)
    (ha : ∀ w : {w : InfinitePlace K // IsComplex w},
      x.2 w = 0 ∨
      2 * Real.pi * p (.inr w) - Real.pi = Complex.arg (x.2 w)) :
    ∃ σ : Signs K, chart K σ p = x := by
  let σ : Signs K := fun w ↦ decide (0 ≤ x.1 w)
  refine ⟨σ, ?_⟩
  apply Prod.ext
  · funext w
    change (if σ w then radial K p w.val else -radial K p w.val) = x.1 w
    have hw := hr w.val
    rw [normAtAllPlaces_apply, normAtPlace_apply_of_isReal w.property,
      Real.norm_eq_abs] at hw
    by_cases hn : 0 ≤ x.1 w
    · simp [σ, hn, hw, abs_of_nonneg hn]
    · simp [σ, hn, hw, abs_of_neg (lt_of_not_ge hn)]
  · funext w
    change (radial K p w.val : ℂ) *
      Complex.exp (((2 * Real.pi * p (.inr w) - Real.pi : ℝ) : ℂ) * Complex.I) =
        x.2 w
    have hw := hr w.val
    rw [normAtAllPlaces_apply, normAtPlace_apply_of_isComplex w.property] at hw
    rw [hw]
    rcases ha w with hz | harg
    · simp [hz]
    · rw [harg]
      exact Complex.norm_mul_exp_arg_mul_I (x.2 w)

private lemma arg_parameter_mem (z : ℂ) :
    (Complex.arg z + Real.pi) / (2 * Real.pi) ∈ Set.Icc (0 : ℝ) 1 := by
  have hπ : 0 < 2 * Real.pi := by positivity
  constructor
  · exact div_nonneg (by linarith [Complex.neg_pi_lt_arg z]) hπ.le
  · apply (div_le_iff₀ hπ).2
    linarith [Complex.arg_le_pi z]

private lemma arg_parameter_cancel (z : ℂ) :
    2 * Real.pi * ((Complex.arg z + Real.pi) / (2 * Real.pi)) - Real.pi =
      Complex.arg z := by
  have hπ : Real.pi ≠ 0 := Real.pi_pos.ne'
  field_simp
  ring

set_option maxHeartbeats 1600000 in
open scoped Classical in
lemma frontier_chart {x : mixedSpace K} (hx : x ∈ frontier (normLeOne K)) :
    ∃ (σ : Signs K) (p : ChartIndex K → ℝ) (i : ChartIndex K),
      p ∈ Set.Icc 0 1 ∧ (p i = 0 ∨ p i = 1) ∧ chart K σ p = x := by
  have hcompact := closure_normLeOne_subset K hx.1
  change normAtAllPlaces x ∈ compactSet K at hcompact
  rw [compactSet_eq_union K] at hcompact
  rcases hcompact with ⟨y, hyc, hy⟩ | hz
  · have hy_not : y ∉ interior (paramSet K) := by
      intro hyi
      exact hx.2 (subset_interior_normLeOne K ⟨y, hyi, hy⟩)
    rw [closure_paramSet K] at hyc
    let p : ChartIndex K → ℝ := Sum.elim
      (fun w : InfinitePlace K ↦ if w = w₀ then Real.exp (y w₀) else y w)
      (fun w : {w : InfinitePlace K // IsComplex w} ↦
        (Complex.arg (x.2 w) + Real.pi) / (2 * Real.pi))
    have hp₀ : p (.inl w₀) = Real.exp (y w₀) := by
      simp [p]
    have hp_other (w : InfinitePlace K) (hw : w ≠ w₀) :
        p (.inl w) = y w := by
      simp [p, hw]
    have hp_arg (w : {w : InfinitePlace K // IsComplex w}) :
        p (.inr w) = (Complex.arg (x.2 w) + Real.pi) / (2 * Real.pi) := rfl
    have hy₀ : y w₀ ≤ 0 := by
      have h := hyc w₀ (Set.mem_univ _)
      simpa using h
    have hy_other (w : InfinitePlace K) (hw : w ≠ w₀) :
        y w ∈ Set.Icc (0 : ℝ) 1 := by
      have h := hyc w (Set.mem_univ _)
      simpa [hw] using h
    have hp_mem (i : ChartIndex K) : p i ∈ Set.Icc (0 : ℝ) 1 := by
      rcases i with w | w
      · by_cases hw : w = w₀
        · subst w
          rw [hp₀]
          refine ⟨(Real.exp_pos _).le, ?_⟩
          simpa only [Real.exp_zero] using Real.exp_le_exp.mpr hy₀
        · rw [hp_other w hw]
          exact hy_other w hw
      · rw [hp_arg]
        exact arg_parameter_mem (x.2 w)
    have hp : p ∈ Set.Icc 0 1 := by
      exact ⟨fun i ↦ (hp_mem i).1, fun i ↦ (hp_mem i).2⟩
    have hface : ∃ i : ChartIndex K, p i = 0 ∨ p i = 1 := by
      by_contra hnone
      have hstrict (i : ChartIndex K) : 0 < p i ∧ p i < 1 := by
        have hne₀ : p i ≠ 0 := fun h ↦ hnone ⟨i, Or.inl h⟩
        have hne₁ : p i ≠ 1 := fun h ↦ hnone ⟨i, Or.inr h⟩
        exact ⟨lt_of_le_of_ne (hp_mem i).1 (Ne.symm hne₀),
          lt_of_le_of_ne (hp_mem i).2 hne₁⟩
      apply hy_not
      rw [interior_paramSet K]
      intro w _
      by_cases hw : w = w₀
      · subst w
        simp only [ite_true, Set.mem_Iio]
        change y w₀ < 0
        have h := (hstrict (.inl w₀)).2
        rw [hp₀] at h
        apply Real.exp_lt_exp.mp
        simpa only [Real.exp_zero] using h
      · simp only [if_neg hw]
        have h := hstrict (.inl w)
        rw [hp_other w hw] at h
        exact h
    have hr (w : InfinitePlace K) : radial K p w = normAtAllPlaces x w := by
      have hfun :
          (fun i : InfinitePlace K ↦ if i = w₀ then 0 else p (.inl i)) =
          (fun i : InfinitePlace K ↦ if i = w₀ then 0 else y i) := by
        funext i
        by_cases hi : i = w₀
        · simp [hi]
        · simp [hi, hp_other i hi]
      unfold radial
      rw [hp₀, hfun]
      have h := congrFun ((expMapBasis_apply'' y).symm.trans hy) w
      exact h
    have ha (w : {w : InfinitePlace K // IsComplex w}) :
        x.2 w = 0 ∨
        2 * Real.pi * p (.inr w) - Real.pi = Complex.arg (x.2 w) := by
      right
      rw [hp_arg]
      exact arg_parameter_cancel (x.2 w)
    obtain ⟨σ, hσ⟩ := chart_eq_of_radial K x p hr ha
    obtain ⟨i, hi⟩ := hface
    exact ⟨σ, p, i, hp, hi, hσ⟩
  · have hz' : normAtAllPlaces x = 0 := hz
    have hr (w : InfinitePlace K) :
        radial K 0 w = normAtAllPlaces x w := by
      rw [hz']
      simp [radial]
    have ha (w : {w : InfinitePlace K // IsComplex w}) :
        x.2 w = 0 ∨
        2 * Real.pi * (0 : ChartIndex K → ℝ) (.inr w) - Real.pi =
          Complex.arg (x.2 w) := by
      left
      have h := congrFun hz' w.val
      rw [normAtAllPlaces_apply, normAtPlace_apply_of_isComplex w.property] at h
      exact norm_eq_zero.mp h
    obtain ⟨σ, hσ⟩ := chart_eq_of_radial K x 0 hr ha
    refine ⟨σ, 0, .inl w₀, ?_, Or.inl rfl, hσ⟩
    exact ⟨le_rfl, fun _ ↦ zero_le_one⟩

end

end NumberField.mixedEmbedding.fundamentalCone

namespace NumberField.mixedEmbedding.fundamentalCone
open NumberField.LatticeEstimate
set_option maxHeartbeats 1600000 in
open scoped Classical in
lemma thin_frontier_normLeOne (K : Type*) [Field K] [NumberField K] :
    Thin (frontier (normLeOne K)) (Module.finrank ℚ K - 1) := by
  rw [← card_chartIndex K]
  let T (σ : Signs K) (i : ChartIndex K) (c : ℝ) :=
    chart K σ '' {p : ChartIndex K → ℝ | p ∈ Set.Icc 0 1 ∧ p i = c}
  have ht : Thin (⋃ σ, ⋃ i, T σ i 0 ∪ T σ i 1) (Fintype.card (ChartIndex K) - 1) := by
    apply thin_iUnion
    intro σ
    obtain ⟨L, hL⟩ := chart_lipschitz K σ
    apply thin_iUnion
    intro i
    exact (thin_face i 0 _ hL).union (thin_face i 1 _ hL)
  apply ht.mono
  intro x hx
  obtain ⟨σ, p, i, hp, hi, rfl⟩ := frontier_chart K hx
  apply Set.mem_iUnion.mpr
  refine ⟨σ, Set.mem_iUnion.mpr ⟨i, ?_⟩⟩
  rcases hi with h | h
  · exact Or.inl ⟨p, ⟨hp, h⟩, rfl⟩
  · exact Or.inr ⟨p, ⟨hp, h⟩, rfl⟩
end NumberField.mixedEmbedding.fundamentalCone
