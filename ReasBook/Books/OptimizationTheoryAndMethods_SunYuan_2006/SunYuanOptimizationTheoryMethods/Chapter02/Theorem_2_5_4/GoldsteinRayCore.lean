/-
Authors: Chenyi Li, Wanli Ma, Zichen Wang
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: optpku/ReasBook@f9674e6420188b5921fdbff7917aaf0e10cfa8a0:ReasBook/Books/OptimizationTheoryAndMethods_SunYuan_2006/README.md (Contributors).
-/

import SunYuanOptimizationTheoryMethods.Chapter02.Theorem_2_5_4.RayAnalyticCore
import SunYuanOptimizationTheoryMethods.Chapter02.Theorem_2_5_4.ObjectiveDropCore
import SunYuanOptimizationTheoryMethods.Chapter02.Theorem_2_5_4.AngleCurvatureCore

open Filter Convex

section Theorem254

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable {f : E → ℝ}
variable {g : E → E}

/-- Helper for Chapter02 Theorem 2.5.4: once the fixed-rule iterate sequence stays in the
initial sublevel set, each normalized search ray has a positive initial prefix that already
remains inside that same set. -/
lemma goldsteinNormalizedRayHasInitialGoodPrefix
    (A : InexactLineSearchMethod f g)
    (αbar : ℝ)
    (hε : A.ε = 0)
    (hRule : InexactLineSearchMethod.FixedAcceptanceRule A)
    (h_hasGradient :
      ∀ y ∈ initialSublevelSet f A.x0, HasGradientVectorAt f (g y) y)
    (hgrad_ne : ∀ k : ℕ, g (A k) ≠ 0)
    (hαbar_pos : 0 < αbar) :
    ∀ k : ℕ,
      ∃ δ > 0, δ ≤ αbar ∧
        ∀ s ∈ Set.Icc (0 : ℝ) δ,
          A k + s • ((‖A.d k‖)⁻¹ • A.d k) ∈ initialSublevelSet f A.x0 := by
  intro k
  let u : E := (‖A.d k‖)⁻¹ • A.d k
  have hmem : ∀ n : ℕ, A n ∈ initialSublevelSet f A.x0 :=
    inexactLineSearchIterates_mem_initialSublevelSet A hε hRule hgrad_ne
  have hcontinue : A.ε < ‖g (A k)‖ := by
    rw [hε]
    exact norm_pos_iff.mpr (hgrad_ne k)
  have hdesc : inner ℝ (g (A k)) (A.d k) < 0 :=
    A.descentDirection k hcontinue
  have hdk_ne : A.d k ≠ 0 := by
    intro hdk
    exact (lt_irrefl (0 : ℝ)) <| by simpa [hdk] using hdesc
  have hu_desc : inner ℝ (g (A k)) u < 0 := by
    -- Positive rescaling preserves the sign of the directional derivative.
    dsimp [u]
    rw [inner_smul_right]
    exact mul_neg_of_pos_of_neg (inv_pos.mpr (norm_pos_iff.mpr hdk_ne)) hdesc
  have hGradAt : HasGradientVectorAt f (g (A k)) (A k) :=
    h_hasGradient (A k) (hmem k)
  rcases gradientVectorNeg_inner_existsLocalDecrease_lineSearchObjective hGradAt hu_desc with
    ⟨ρ, hρ_pos, hρ_drop⟩
  refine ⟨min (ρ / 2) αbar, by positivity, min_le_right _ _, ?_⟩
  intro s hs
  rcases eq_or_lt_of_le hs.1 with rfl | hs_pos
  · simpa [u] using hmem k
  · have hs_lt_ρ : s < ρ := by
      calc
        s ≤ min (ρ / 2) αbar := hs.2
        _ ≤ ρ / 2 := min_le_left _ _
        _ < ρ := by linarith
    have hs_drop :
        LineSearch.profile f (A k) u s <
          LineSearch.profile f (A k) u 0 :=
      hρ_drop s hs_pos hs_lt_ρ
    -- Strict decrease from the current iterate keeps the whole seeded prefix below `f A.x0`.
    rw [mem_initialSublevelSet]
    have hk_mem : f (A k) ≤ f A.x0 := by
      simpa [mem_initialSublevelSet] using hmem k
    have hk_mem0 : LineSearch.profile f (A k) u 0 ≤ f A.x0 := by
      simpa [LineSearch.profile_zero] using hk_mem
    simpa [u, LineSearch.profile_apply, LineSearch.profile_zero] using
      le_of_lt (lt_of_lt_of_le hs_drop hk_mem0)

/-- Helper for Chapter02 Theorem 2.5.4: on any already-good normalized Goldstein ray point, the
scalar ray derivative stays uniformly below the source half-gap `-((ε * sin μ) / 2)`. -/
lemma goldsteinNormalizedRayDerivLeNegHalfGap
    (A : InexactLineSearchMethod f g)
    (μ αbar ε : ℝ)
    (hε : A.ε = 0)
    (hRule : InexactLineSearchMethod.FixedAcceptanceRule A)
    (h_hasGradient :
      ∀ y ∈ initialSublevelSet f A.x0, HasGradientVectorAt f (g y) y)
    (hμ : 0 < μ)
    (h_angle :
      ∀ k : ℕ, g (A k) ≠ 0 →
        InnerProductGeometry.angle (A.d k) (-(g (A k))) ≤ Real.pi / 2 - μ)
    (hgrad_ne : ∀ k : ℕ, g (A k) ≠ 0)
    (hαbar_spec :
      ∀ ⦃y z : E⦄,
        y ∈ initialSublevelSet f A.x0 →
        z ∈ initialSublevelSet f A.x0 →
        dist y z ≤ αbar →
        ‖g y - g z‖ ≤ (ε * Real.sin μ) / 2)
    {k : ℕ}
    (hkε : ε ≤ ‖g (A k)‖)
    {t : ℝ}
    (ht : t ∈ Set.Icc (0 : ℝ) αbar)
    (hy : A k + t • ((‖A.d k‖)⁻¹ • A.d k) ∈ initialSublevelSet f A.x0) :
    deriv (LineSearch.profile f (A k) ((‖A.d k‖)⁻¹ • A.d k)) t ≤
      -((ε * Real.sin μ) / 2) := by
  let u : E := (‖A.d k‖)⁻¹ • A.d k
  let y : E := A k + t • u
  have hcontinue : A.ε < ‖g (A k)‖ := by
    rw [hε]
    exact norm_pos_iff.mpr (hgrad_ne k)
  have hdesc : inner ℝ (g (A k)) (A.d k) < 0 :=
    A.descentDirection k hcontinue
  have hdk_ne : A.d k ≠ 0 := by
    intro hdk
    exact (lt_irrefl (0 : ℝ)) <| by simpa [hdk] using hdesc
  have hmu_le_pi_div_two : μ ≤ Real.pi / 2 := by
    have hang_nonneg : 0 ≤ InnerProductGeometry.angle (A.d 0) (-(g (A 0))) :=
      InnerProductGeometry.angle_nonneg _ _
    have hang_le : InnerProductGeometry.angle (A.d 0) (-(g (A 0))) ≤ Real.pi / 2 - μ :=
      h_angle 0 (hgrad_ne 0)
    linarith
  have hmu_lt_pi : μ < Real.pi := by
    linarith [Real.pi_pos, hmu_le_pi_div_two]
  have hsin_pos : 0 < Real.sin μ :=
    Real.sin_pos_of_pos_of_lt_pi hμ hmu_lt_pi
  have hu_norm : ‖u‖ = 1 := by
    dsimp [u]
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr (norm_pos_iff.mpr hdk_ne))]
    field_simp [norm_ne_zero_iff.mpr hdk_ne]
  have hmem : ∀ n : ℕ, A n ∈ initialSublevelSet f A.x0 :=
    inexactLineSearchIterates_mem_initialSublevelSet A hε hRule hgrad_ne
  have hdist_le : dist (A k) y ≤ αbar := by
    calc
      dist (A k) y = ‖t • u‖ := by
        simp [y, dist_eq_norm, sub_eq_add_neg, u, add_comm]
      _ = |t| * ‖u‖ := norm_smul t u
      _ = t := by
        rw [hu_norm, abs_of_nonneg ht.1]
        simp
      _ ≤ αbar := ht.2
  have h_grad_close :
      ‖g y - g (A k)‖ ≤ (ε * Real.sin μ) / 2 :=
    hαbar_spec hy (hmem k) (by simpa [y, dist_comm] using hdist_le)
  have hbase_u :
      inner ℝ (g (A k)) u ≤ -(ε * Real.sin μ) := by
    have hbase_dir :
        ε * Real.sin μ ≤ -(inner ℝ (g (A k)) (A.d k) / ‖A.d k‖) := by
      exact le_neg_inner_div_norm_of_angle_le
        hkε
        hdk_ne
        hμ
        (h_angle k (hgrad_ne k))
    have hrewrite :
        inner ℝ (g (A k)) u = inner ℝ (g (A k)) (A.d k) / ‖A.d k‖ := by
      dsimp [u]
      rw [inner_smul_right, div_eq_mul_inv, mul_comm]
    have hbase_u' : ε * Real.sin μ ≤ -inner ℝ (g (A k)) u := by
      simpa [hrewrite] using hbase_dir
    linarith
  have hGradAt : HasGradientVectorAt f (g y) y := h_hasGradient y hy
  have hderiv :
      deriv (LineSearch.profile f (A k) u) t = inner ℝ (g y) u := by
    simpa [y] using
      (hGradAt.deriv_lineSearchObjective_apply :
        deriv (LineSearch.profile f (A k) u) t = inner ℝ (g y) u)
  have hdiff_inner :
      inner ℝ (g y - g (A k)) u ≤ (ε * Real.sin μ) / 2 := by
    have hnorm_bound :
        inner ℝ (g y - g (A k)) u ≤ ‖g y - g (A k)‖ * ‖u‖ :=
      real_inner_le_norm _ _
    rw [hu_norm, mul_one] at hnorm_bound
    exact le_trans hnorm_bound h_grad_close
  have hsum :
      inner ℝ (g y) u =
        inner ℝ (g y - g (A k)) u + inner ℝ (g (A k)) u := by
    rw [inner_sub_left]
    ring
  -- Split the current slope into the base-point slope plus the gradient-difference error.
  rw [hderiv, hsum]
  linarith

/-- Helper for Chapter02 Theorem 2.5.4: on every already-good normalized ray prefix, the scalar
ray derivative norm is controlled by the base gradient norm plus the uniform gradient modulus. -/
lemma rayObjectiveDerivNormBoundOnGoodPrefix
    (A : InexactLineSearchMethod f g)
    (μ αbar ε β : ℝ)
    (hε : A.ε = 0)
    (hRule : InexactLineSearchMethod.FixedAcceptanceRule A)
    (h_hasGradient :
      ∀ y ∈ initialSublevelSet f A.x0, HasGradientVectorAt f (g y) y)
    (hgrad_ne : ∀ k : ℕ, g (A k) ≠ 0)
    (hαbar_spec :
      ∀ ⦃y z : E⦄,
        y ∈ initialSublevelSet f A.x0 →
        z ∈ initialSublevelSet f A.x0 →
        dist y z ≤ αbar →
        ‖g y - g z‖ ≤ (ε * Real.sin μ) / 2)
    {k : ℕ}
    (hβ_le : β ≤ αbar)
    (hprefix :
      ∀ s ∈ Set.Icc (0 : ℝ) β,
        A k + s • ((‖A.d k‖)⁻¹ • A.d k) ∈ initialSublevelSet f A.x0) :
    ∀ t ∈ Set.Icc (0 : ℝ) β,
      ‖deriv (LineSearch.profile f (A k) ((‖A.d k‖)⁻¹ • A.d k)) t‖ ≤
        ‖g (A k)‖ + (ε * Real.sin μ) / 2 := by
  intro t ht
  let u : E := (‖A.d k‖)⁻¹ • A.d k
  let y : E := A k + t • u
  have hcontinue : A.ε < ‖g (A k)‖ := by
    rw [hε]
    exact norm_pos_iff.mpr (hgrad_ne k)
  have hdesc : inner ℝ (g (A k)) (A.d k) < 0 :=
    A.descentDirection k hcontinue
  have hdk_ne : A.d k ≠ 0 := by
    intro hdk
    exact (lt_irrefl (0 : ℝ)) <| by simpa [hdk] using hdesc
  have hu_norm : ‖u‖ = 1 := by
    dsimp [u]
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr (norm_pos_iff.mpr hdk_ne))]
    field_simp [norm_ne_zero_iff.mpr hdk_ne]
  have hmem : ∀ n : ℕ, A n ∈ initialSublevelSet f A.x0 :=
    inexactLineSearchIterates_mem_initialSublevelSet A hε hRule hgrad_ne
  have hy : y ∈ initialSublevelSet f A.x0 := by
    simpa [y, u] using hprefix t ht
  have hdist_le : dist (A k) y ≤ αbar := by
    calc
      dist (A k) y = ‖t • u‖ := by
        simp [y, dist_eq_norm, sub_eq_add_neg, u, add_comm]
      _ = |t| * ‖u‖ := norm_smul t u
      _ = t := by
        rw [hu_norm, abs_of_nonneg ht.1]
        simp
      _ ≤ β := ht.2
      _ ≤ αbar := hβ_le
  have hGradAt : HasGradientVectorAt f (g y) y := h_hasGradient y hy
  have hderiv :
      deriv (LineSearch.profile f (A k) u) t = inner ℝ (g y) u := by
    simpa [y] using
      (hGradAt.deriv_lineSearchObjective_apply :
        deriv (LineSearch.profile f (A k) u) t = inner ℝ (g y) u)
  have hGradClose :
      ‖g y - g (A k)‖ ≤ (ε * Real.sin μ) / 2 :=
    hαbar_spec hy (hmem k) (by simpa [y, dist_comm] using hdist_le)
  -- Split the current gradient into the base-point value plus a controlled perturbation.
  calc
    ‖deriv (LineSearch.profile f (A k) ((‖A.d k‖)⁻¹ • A.d k)) t‖
        = ‖inner ℝ (g y) u‖ := by simpa [u] using congrArg norm hderiv
    _ ≤ ‖g y‖ * ‖u‖ := norm_inner_le_norm _ _
    _ = ‖g y‖ := by rw [hu_norm, mul_one]
    _ = ‖(g y - g (A k)) + g (A k)‖ := by
      congr 1
      abel_nf
    _ ≤ ‖g y - g (A k)‖ + ‖g (A k)‖ := norm_add_le _ _
    _ ≤ ‖g (A k)‖ + (ε * Real.sin μ) / 2 := by
      linarith

/-- Helper for Chapter02 Theorem 2.5.4: the explicit sequence approaching the `sSup` boundary
from the left has a convergent objective profile whose limit still lies below the initial
objective value. -/
lemma rayObjectiveLeftLimitOfCsSupGoodPrefix
    (A : InexactLineSearchMethod f g)
    (μ αbar ε : ℝ)
    (hε : A.ε = 0)
    (hRule : InexactLineSearchMethod.FixedAcceptanceRule A)
    (h_hasGradient :
      ∀ y ∈ initialSublevelSet f A.x0, HasGradientVectorAt f (g y) y)
    (hgrad_ne : ∀ k : ℕ, g (A k) ≠ 0)
    (hαbar_spec :
      ∀ ⦃y z : E⦄,
        y ∈ initialSublevelSet f A.x0 →
        z ∈ initialSublevelSet f A.x0 →
        dist y z ≤ αbar →
        ‖g y - g z‖ ≤ (ε * Real.sin μ) / 2)
    {k : ℕ}
    {τ : ℝ}
    (hτ_pos : 0 < τ)
    (hτ_le : τ ≤ αbar)
    (hleft :
      ∀ s ∈ Set.Icc (0 : ℝ) τ, s < τ →
        A k + s • ((‖A.d k‖)⁻¹ • A.d k) ∈ initialSublevelSet f A.x0) :
    ∃ ℓ ≤ f A.x0, Tendsto
      (fun n : ℕ ↦ f (A k + (τ - (τ / 2) * ((n + 1 : ℝ)⁻¹)) • ((‖A.d k‖)⁻¹ • A.d k)))
      atTop (nhds ℓ) := by
  let u : E := (‖A.d k‖)⁻¹ • A.d k
  let ray : ℝ → E := fun s ↦ A k + s • u
  let φ : ℝ → ℝ := fun s ↦ f (A k + s • u)
  let seq : ℕ → ℝ := fun n ↦ τ - (τ / 2) * ((n + 1 : ℝ)⁻¹)
  let C : ℝ := ‖g (A k)‖ + (ε * Real.sin μ) / 2
  have hmem : ∀ n : ℕ, A n ∈ initialSublevelSet f A.x0 :=
    inexactLineSearchIterates_mem_initialSublevelSet A hε hRule hgrad_ne
  have hαbar_nonneg : 0 ≤ αbar := by
    linarith
  have hhalf_nonneg : 0 ≤ (ε * Real.sin μ) / 2 := by
    have hzero := hαbar_spec (hmem k) (hmem k) (by simpa using hαbar_nonneg)
    simpa using hzero
  have hC_nonneg : 0 ≤ C := by
    dsimp [C]
    linarith [norm_nonneg (g (A k)), hhalf_nonneg]
  have hseq_mem : ∀ n : ℕ, seq n ∈ Set.Icc (0 : ℝ) τ := by
    intro n
    have hden_ge : (1 : ℝ) ≤ (n + 1 : ℝ) := by
      exact_mod_cast Nat.succ_le_succ (Nat.zero_le n)
    have hdiv_le_one : ((n + 1 : ℝ)⁻¹) ≤ 1 := by
      exact inv_le_one_of_one_le₀ hden_ge
    constructor
    · -- The sampled times stay above `τ / 2`.
      dsimp [seq]
      nlinarith
    · -- They approach `τ` strictly from the left.
      dsimp [seq]
      have hterm_nonneg : 0 ≤ (τ / 2) * ((n + 1 : ℝ)⁻¹) := by positivity
      exact sub_le_self _ hterm_nonneg
  have hseq_lt : ∀ n : ℕ, seq n < τ := by
    intro n
    have hterm_pos : 0 < (τ / 2) * ((n + 1 : ℝ)⁻¹) := by positivity
    dsimp [seq]
    linarith
  have hseq_mono : Monotone seq := by
    intro n m hnm
    have hinv :
        ((m + 1 : ℝ)⁻¹) ≤ ((n + 1 : ℝ)⁻¹) := by
      have hnm' : (n + 1 : ℝ) ≤ (m + 1 : ℝ) := by
        exact_mod_cast Nat.succ_le_succ hnm
      simpa [one_div] using one_div_le_one_div_of_le (by positivity) hnm'
    dsimp [seq]
    nlinarith [hinv, hτ_pos]
  have hseq_tendsto : Tendsto seq atTop (nhds τ) := by
    have hInv_shift :
        Tendsto (fun n : ℕ ↦ ((n + 1 : ℝ)⁻¹)) atTop (nhds 0) := by
      simpa [one_div] using
        (tendsto_one_div_add_atTop_nhds_zero_nat :
          Tendsto (fun n : ℕ ↦ (1 : ℝ) / (n + 1)) atTop (nhds 0))
    have hterm_tendsto :
        Tendsto (fun n : ℕ ↦ (τ / 2) * ((n + 1 : ℝ)⁻¹)) atTop (nhds 0) := by
      simpa using (tendsto_const_nhds.mul hInv_shift)
    -- The explicit left-approach sequence converges to the candidate endpoint time `τ`.
    dsimp [seq]
    simpa using tendsto_const_nhds.sub hterm_tendsto
  have hpair :
      ∀ n m : ℕ, n ≤ m →
        dist (φ (seq n)) (φ (seq m)) ≤ C * dist (seq n) τ := by
    intro n m hnm
    let β : ℝ := seq m
    have hβ_mem : β ∈ Set.Icc (0 : ℝ) τ := hseq_mem m
    have hβ_lt : β < τ := hseq_lt m
    have hprefixβ :
        ∀ s ∈ Set.Icc (0 : ℝ) β, ray s ∈ initialSublevelSet f A.x0 := by
      intro s hs
      exact hleft s ⟨hs.1, le_trans hs.2 hβ_mem.2⟩ (lt_of_le_of_lt hs.2 hβ_lt)
    have hφ_diff :
        ∀ s ∈ Set.Icc (0 : ℝ) β, DifferentiableAt ℝ φ s := by
      intro s hs
      have hGradAt : HasGradientVectorAt f (g (ray s)) (ray s) :=
        h_hasGradient (ray s) (hprefixβ s hs)
      have hRayDiff : DifferentiableAt ℝ (fun t : ℝ ↦ A k + t • u) s := by
        exact (((hasDerivAt_id' s).smul_const u).const_add (A k)).differentiableAt
      -- Every point of the chosen left prefix is differentiable along the scalar ray.
      change DifferentiableAt ℝ (LineSearch.profile f (A k) u) s
      have hfdiff : DifferentiableAt ℝ f (ray s) := hGradAt.hasFDerivAt.differentiableAt
      exact hfdiff.comp s hRayDiff
    have hderiv_bound :
        ∀ s ∈ Set.Icc (0 : ℝ) β, ‖deriv φ s‖ ≤ C := by
      intro s hs
      change ‖deriv (LineSearch.profile f (A k) u) s‖ ≤ C
      have hbound :=
        rayObjectiveDerivNormBoundOnGoodPrefix
          A μ αbar ε β hε hRule h_hasGradient hgrad_ne hαbar_spec
          (le_trans hβ_mem.2 hτ_le)
          (by simpa [ray, u] using hprefixβ)
          s hs
      simpa [C, u] using hbound
    have hdist_image :
        dist (φ (seq n)) (φ (seq m)) ≤ C * dist (seq n) (seq m) := by
      have hn_mem : seq n ∈ Set.Icc (0 : ℝ) β := by
        exact ⟨(hseq_mem n).1, by simpa [β] using hseq_mono hnm⟩
      have hm_mem : seq m ∈ Set.Icc (0 : ℝ) β := by
        exact ⟨hβ_mem.1, le_rfl⟩
      -- The derivative-norm bound turns the scalar prefix into a Lipschitz interval.
      simpa [Real.dist_eq, abs_sub_comm, dist_comm, φ] using
        norm_image_sub_le_of_norm_deriv_le
          hφ_diff hderiv_bound (convex_Icc _ _)
          hn_mem hm_mem
    have hdist_seq :
        dist (seq n) (seq m) ≤ dist (seq n) τ := by
      have hnm' : seq n ≤ seq m := hseq_mono hnm
      have hnτ : seq n ≤ τ := (hseq_mem n).2
      rw [Real.dist_eq, Real.dist_eq,
        abs_of_nonpos (sub_nonpos.mpr hnm'),
        abs_of_nonpos (sub_nonpos.mpr hnτ)]
      linarith
    exact le_trans hdist_image (mul_le_mul_of_nonneg_left hdist_seq hC_nonneg)
  have hCtendsto :
      Tendsto (fun n : ℕ ↦ C * dist (seq n) τ) atTop (nhds 0) := by
    have hdist_tendsto : Tendsto (fun n : ℕ ↦ dist (seq n) τ) atTop (nhds 0) := by
      have hconstτ : Tendsto (fun _ : ℕ ↦ τ) atTop (nhds τ) := tendsto_const_nhds
      have hsub : Tendsto (fun n : ℕ ↦ seq n - τ) atTop (nhds 0) := by
        simpa using hseq_tendsto.sub hconstτ
      simpa [Real.dist_eq] using hsub.norm
    simpa [C] using tendsto_const_nhds.mul hdist_tendsto
  have himage_cauchy : CauchySeq (fun n : ℕ ↦ φ (seq n)) :=
    cauchySeq_of_le_tendsto_0' (fun n : ℕ ↦ C * dist (seq n) τ) hpair hCtendsto
  obtain ⟨ℓ, hℓ_tendsto⟩ := cauchySeq_tendsto_of_complete himage_cauchy
  have himage_mem :
      ∀ n : ℕ, φ (seq n) ∈ Set.Iic (f A.x0) := by
    intro n
    exact mem_initialSublevelSet.mp (hleft (seq n) (hseq_mem n) (hseq_lt n))
  have hℓ_mem : ℓ ∈ Set.Iic (f A.x0) :=
    isClosed_Iic.mem_of_tendsto hℓ_tendsto (Filter.Eventually.of_forall himage_mem)
  refine ⟨ℓ, hℓ_mem, ?_⟩
  -- The sampled objective sequence is exactly the normalized ray profile evaluated along `seq`.
  simpa [φ, u, seq] using hℓ_tendsto

/-- Helper for Chapter02 Theorem 2.5.4: once a scalar ray profile is continuous from the left at
the candidate first-exit time, the endpoint itself still lies in the initial sublevel set. -/
lemma rayEndpointMemOfLeftContinuousPrefix
    {x0 : E}
    (ray : ℝ → E)
    {τ : ℝ}
    (hτ_pos : 0 < τ)
    (hcont : ContinuousWithinAt (fun s : ℝ ↦ f (ray s)) (Set.Iic τ) τ)
    (hleft :
      ∀ s ∈ Set.Icc (0 : ℝ) τ, s < τ → ray s ∈ initialSublevelSet f x0) :
    ray τ ∈ initialSublevelSet f x0 := by
  let seq : ℕ → ℝ := fun n ↦ τ - (τ / 2) * ((n + 1 : ℝ)⁻¹)
  have hseq_mem : ∀ n : ℕ, seq n ∈ Set.Icc (0 : ℝ) τ := by
    intro n
    have hden_ge : (1 : ℝ) ≤ (n + 1 : ℝ) := by
      exact_mod_cast Nat.succ_le_succ (Nat.zero_le n)
    have hdiv_le_one : ((n + 1 : ℝ)⁻¹) ≤ 1 := by
      exact inv_le_one_of_one_le₀ hden_ge
    constructor
    · -- The sampled times stay nonnegative because they remain above `τ / 2`.
      dsimp [seq]
      nlinarith
    · -- They stay below `τ`, so the sequence approaches `τ` from the left.
      dsimp [seq]
      have hterm_nonneg : 0 ≤ (τ / 2) * ((n + 1 : ℝ)⁻¹) := by positivity
      exact sub_le_self _ hterm_nonneg
  have hseq_lt : ∀ n : ℕ, seq n < τ := by
    intro n
    have hterm_pos : 0 < (τ / 2) * ((n + 1 : ℝ)⁻¹) := by positivity
    dsimp [seq]
    linarith
  have hseq_tendsto : Tendsto seq atTop (nhds τ) := by
    have hInv_shift :
        Tendsto (fun n : ℕ ↦ ((n + 1 : ℝ)⁻¹)) atTop (nhds 0) := by
      simpa [one_div] using
        (tendsto_one_div_add_atTop_nhds_zero_nat :
          Tendsto (fun n : ℕ ↦ (1 : ℝ) / (n + 1)) atTop (nhds 0))
    have hterm_tendsto :
        Tendsto (fun n : ℕ ↦ (τ / 2) * ((n + 1 : ℝ)⁻¹)) atTop (nhds 0) := by
      simpa using (tendsto_const_nhds.mul hInv_shift)
    -- The left-approximating scalar sequence converges to the endpoint `τ`.
    dsimp [seq]
    simpa using tendsto_const_nhds.sub hterm_tendsto
  have hseq_tendstoWithin : Tendsto seq atTop (nhdsWithin τ (Set.Iic τ)) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨hseq_tendsto, ?_⟩
    exact Filter.Eventually.of_forall fun n ↦ (hseq_mem n).2
  have himage_tendsto :
      Tendsto (fun n : ℕ ↦ f (ray (seq n))) atTop (nhds (f (ray τ))) :=
    hcont.tendsto.comp hseq_tendstoWithin
  have himage_mem :
      ∀ n : ℕ, f (ray (seq n)) ∈ Set.Iic (f x0) := by
    intro n
    exact mem_initialSublevelSet.mp (hleft (seq n) (hseq_mem n) (hseq_lt n))
  -- Closedness of `Set.Iic (f x0)` passes the left-limit inequality to the endpoint value.
  exact isClosed_Iic.mem_of_tendsto himage_tendsto (Filter.Eventually.of_forall himage_mem)

end Theorem254
