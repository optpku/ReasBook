/-
Authors: Yifan Bai, Zichen Wang, Zaiwen Wen
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: optpku/ReasBook@27b1884b425e21534fa998f6ea571f578671cc34:ReasBook/Books/ConvexAnalysisMonotoneOperators_BauschkeCombettes_2017/README.md (Contributors).
-/

import ConvexAnalysisMonotoneOperators_BauschkeCombettes_2017.Chap01.Definition_1_4
import ConvexAnalysisMonotoneOperators_BauschkeCombettes_2017.Chap01.Lemma_1_24
import ConvexAnalysisMonotoneOperators_BauschkeCombettes_2017.Chap03.Definition_3_8
import ConvexAnalysisMonotoneOperators_BauschkeCombettes_2017.Chap03.Theorem_3_16_2
import ConvexAnalysisMonotoneOperators_BauschkeCombettes_2017.Chap09.Definition_9_12
import ConvexAnalysisMonotoneOperators_BauschkeCombettes_2017.Chap12.ScaledProximityOperator
import ConvexAnalysisMonotoneOperators_BauschkeCombettes_2017.Chap16.Proposition_16_44

open scoped InnerProductSpace

universe u

namespace ERealFunction

variable {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

/-- Helper for Proposition 29.37: a nonempty lower level set of `f ∈ Γ₀(H)` is Chebyshev. -/
private lemma isChebyshev_lowerLevelSet {f : H → Set.Ioi (⊥ : EReal)} (hf : f ∈ Γ₀(H)) {ζ : ℝ}
    (hne : (lowerLevelSet f.asEReal ζ).Nonempty) : IsChebyshev (lowerLevelSet f.asEReal ζ) :=
  isChebyshev_of_nonempty_isClosed_convex hne
    ((lowerSemicontinuous_iff_isClosed_lowerLevelSet _).1 hf.1 ζ)
    (convex_lowerLevelSet_asEReal_of_mem_gammaZero hf ζ)

omit [CompleteSpace H] in
/-- Helper for Proposition 29.37: if the linear functional `⟪· - p, v⟫` is nonpositive on the
lower level set of height `ζ`, then its values above and below that level balance. -/
private lemma cross_inequality {f : H → Set.Ioi (⊥ : EReal)} (hf : f ∈ Γ₀(H)) {p v : H} {ζ : ℝ}
    (hvar : ∀ y ∈ lowerLevelSet f.asEReal ζ, ⟪y - p, v⟫_ℝ ≤ 0) {y₁ y₂ : H}
    (h₁ : y₁ ∈ effectiveDomain f) (h₂ : y₂ ∈ effectiveDomain f)
    (hy₁ : ζ < (f y₁ : EReal).toReal) (hy₂ : (f y₂ : EReal).toReal < ζ) :
    (ζ - (f y₂ : EReal).toReal) * ⟪y₁ - p, v⟫_ℝ +
      ((f y₁ : EReal).toReal - ζ) * ⟪y₂ - p, v⟫_ℝ ≤ 0 := by
  have hconv := hf.2.toReal_convexOn_effectiveDomain
  set r₁ := (f y₁ : EReal).toReal
  set r₂ := (f y₂ : EReal).toReal
  have hs : 0 < r₁ - r₂ := by linarith
  have ha : 0 ≤ (ζ - r₂) / (r₁ - r₂) := div_nonneg (by linarith) hs.le
  have hb : 0 ≤ (r₁ - ζ) / (r₁ - r₂) := div_nonneg (by linarith) hs.le
  have hab : (ζ - r₂) / (r₁ - r₂) + (r₁ - ζ) / (r₁ - r₂) = 1 := by
    field_simp
    ring
  -- The convex combination at which the convexity bound equals `ζ`.
  set a := (ζ - r₂) / (r₁ - r₂) with ha_def
  set b := (r₁ - ζ) / (r₁ - r₂) with hb_def
  have hmem : a • y₁ + b • y₂ ∈ effectiveDomain f := hconv.1 h₁ h₂ ha hb hab
  have hval : (f (a • y₁ + b • y₂) : EReal).toReal ≤ ζ := by
    have h := hconv.2 h₁ h₂ ha hb hab
    have hζ : a • r₁ + b • r₂ = ζ := by
      rw [smul_eq_mul, smul_eq_mul, ha_def, hb_def]
      field_simp
      ring
    exact h.trans hζ.le
  have hlevel : a • y₁ + b • y₂ ∈ lowerLevelSet f.asEReal ζ := by
    rw [mem_lowerLevelSet_iff]
    change (f (a • y₁ + b • y₂) : EReal) ≤ ζ
    rw [← EReal.coe_toReal (ne_of_lt hmem) (ne_of_gt (f (a • y₁ + b • y₂)).2)]
    exact EReal.coe_le_coe_iff.2 hval
  have h := hvar _ hlevel
  have hsplit : a • y₁ + b • y₂ - p = a • (y₁ - p) + b • (y₂ - p) := by
    rw [smul_sub, smul_sub, sub_add_sub_comm, ← add_smul, hab, one_smul]
  rw [hsplit, inner_add_left, real_inner_smul_left, real_inner_smul_left] at h
  have hmul := mul_nonpos_of_nonneg_of_nonpos hs.le h
  have ha' : (r₁ - r₂) * a = ζ - r₂ := mul_div_cancel₀ _ hs.ne'
  have hb' : (r₁ - r₂) * b = r₁ - ζ := mul_div_cancel₀ _ hs.ne'
  calc (ζ - r₂) * ⟪y₁ - p, v⟫_ℝ + (r₁ - ζ) * ⟪y₂ - p, v⟫_ℝ
      = (r₁ - r₂) * (a * ⟪y₁ - p, v⟫_ℝ + b * ⟪y₂ - p, v⟫_ℝ) := by rw [← ha', ← hb']; ring
    _ ≤ 0 := hmul

/-- Proposition 29.37 (1): let `f ∈ Γ₀(H)` and `z ∈ H`. If
`(ζ : EReal) ∈ Set.Ioo (sInf (Set.range f.asEReal)) (f.asEReal z)` and the lower level set
`lowerLevelSet f.asEReal ζ` is contained in `interior (effectiveDomain f)`, then the equation
`f (Prox[ν, f, hf] z) = ζ` has at least one solution `ν ∈ ℝ₊₊`, written here as a `PosReal`
parameter with value identity on the canonical `EReal` surface. -/
theorem exists_posReal_prox_eq_level_of_lowerLevelSet_subset_interior_effectiveDomain
    {f : H → Set.Ioi (⊥ : EReal)} (hf : f ∈ Γ₀(H)) {z : H} {ζ : ℝ}
    (hζ : (ζ : EReal) ∈ Set.Ioo (sInf (Set.range f.asEReal)) (f.asEReal z))
    (hC_subset : lowerLevelSet f.asEReal ζ ⊆ interior (effectiveDomain f)) :
    ∃ ν : PosReal, f.asEReal (Prox[ν, f, hf] z) = (ζ : EReal) := by
  have hcoe : ∀ y ∈ effectiveDomain f, (((f y : EReal).toReal : ℝ) : EReal) = f y :=
    fun y hy ↦ EReal.coe_toReal (ne_of_lt hy) (ne_of_gt (f y).2)
  -- A point strictly below the level, and the projection `p` of `z` onto the level set.
  obtain ⟨_, ⟨y₀, rfl⟩, hy₀⟩ := sInf_lt_iff.1 hζ.1
  change (f y₀ : EReal) < ζ at hy₀
  have hy₀dom : y₀ ∈ effectiveDomain f := hy₀.trans (EReal.coe_lt_top ζ)
  have hy₀real : (f y₀ : EReal).toReal < ζ := by
    rwa [← hcoe y₀ hy₀dom, EReal.coe_lt_coe_iff] at hy₀
  have hC := isChebyshev_lowerLevelSet hf ⟨y₀, hy₀.le⟩
  obtain ⟨p, hp⟩ : ∃ p, p = projectionPoint (lowerLevelSet f.asEReal ζ) hC z := ⟨_, rfl⟩
  obtain ⟨hpC, hvar⟩ := (eq_projectionPoint_iff_mem_and_inner_sub_right_nonpos hC
    (convex_lowerLevelSet_asEReal_of_mem_gammaZero hf ζ)).1 hp
  have hzp : 0 < ⟪z - p, z - p⟫_ℝ := by
    refine real_inner_self_pos.2 (sub_ne_zero.2 fun h ↦ ?_)
    exact absurd hζ.2 (not_lt.2 (h ▸ hpC))
  have hpint : p ∈ interior (effectiveDomain f) := hC_subset hpC
  have hpdom : p ∈ effectiveDomain f := interior_subset hpint
  -- Moving a little from `p` towards `z` stays in the domain and goes above the level.
  obtain ⟨t, ht, htdom⟩ : ∃ t : ℝ, 0 < t ∧ p + t • (z - p) ∈ effectiveDomain f := by
    have hcont : Filter.Tendsto (fun t : ℝ ↦ p + t • (z - p)) (nhdsWithin 0 (Set.Ioi 0))
        (nhds p) := by
      have h : Continuous fun t : ℝ ↦ p + t • (z - p) := by fun_prop
      simpa using (h.tendsto 0).mono_left nhdsWithin_le_nhds
    obtain ⟨t, ht, htpos⟩ := ((hcont.eventually (mem_interior_iff_mem_nhds.1 hpint)).and
      self_mem_nhdsWithin).exists
    exact ⟨t, htpos, ht⟩
  have hinner : ⟪p + t • (z - p) - p, z - p⟫_ℝ = t * ⟪z - p, z - p⟫_ℝ := by
    rw [add_sub_cancel_left, real_inner_smul_left]
  have habove : ζ < (f (p + t • (z - p)) : EReal).toReal := by
    by_contra! hle
    have hlevel : p + t • (z - p) ∈ lowerLevelSet f.asEReal ζ := by
      change (f (p + t • (z - p)) : EReal) ≤ ζ
      rw [← hcoe _ htdom]
      exact EReal.coe_le_coe_iff.2 hle
    have h := hvar _ hlevel
    rw [hinner] at h
    exact absurd h (not_le.2 (mul_pos ht hzp))
  -- The multiplier: the largest slope of `⟪· - p, z - p⟫` against `f - ζ` above the level.
  set Q : Set ℝ := {q | ∃ y ∈ effectiveDomain f, ζ < (f y : EReal).toReal ∧
    q = ⟪y - p, z - p⟫_ℝ / ((f y : EReal).toReal - ζ)} with hQ
  have hQ_le : ∀ y₂ ∈ effectiveDomain f, (f y₂ : EReal).toReal < ζ →
      ∀ q ∈ Q, q ≤ -⟪y₂ - p, z - p⟫_ℝ / (ζ - (f y₂ : EReal).toReal) := by
    rintro y₂ h₂ hy₂ _ ⟨y₁, h₁, hy₁, rfl⟩
    have h := cross_inequality hf hvar h₁ h₂ hy₁ hy₂
    rw [div_le_div_iff₀ (sub_pos.2 hy₁) (sub_pos.2 hy₂)]
    linarith
  have hQ_mem : ⟪p + t • (z - p) - p, z - p⟫_ℝ / ((f (p + t • (z - p)) : EReal).toReal - ζ) ∈ Q :=
    ⟨_, htdom, habove, rfl⟩
  have hQ_bdd : BddAbove Q := ⟨_, hQ_le y₀ hy₀dom hy₀real⟩
  have hν : 0 < sSup Q := by
    refine lt_of_lt_of_le ?_ (le_csSup hQ_bdd hQ_mem)
    rw [hinner]
    exact div_pos (mul_pos ht hzp) (sub_pos.2 habove)
  have hmult : ∀ y ∈ effectiveDomain f,
      ⟪y - p, z - p⟫_ℝ ≤ sSup Q * ((f y : EReal).toReal - ζ) := by
    intro y hy
    rcases lt_trichotomy ζ (f y : EReal).toReal with hlt | heq | hgt
    · rw [← div_le_iff₀ (sub_pos.2 hlt)]
      exact le_csSup hQ_bdd ⟨y, hy, hlt, rfl⟩
    · rw [← heq, sub_self, mul_zero]
      refine hvar y ?_
      change (f y : EReal) ≤ ζ
      rw [← hcoe y hy, ← heq]
    · have h := csSup_le ⟨_, hQ_mem⟩ (hQ_le y hy hgt)
      rw [le_div_iff₀ (sub_pos.2 hgt)] at h
      linarith
  -- The projection lies exactly on the level `ζ`.
  have hfp : (f p : EReal) = ζ := by
    refine le_antisymm hpC ?_
    have h := hmult p hpdom
    rw [sub_self, inner_zero_left] at h
    rw [← hcoe p hpdom]
    exact EReal.coe_le_coe_iff.2 (sub_nonneg.1 (nonneg_of_mul_nonneg_right h hν))
  -- The multiplier inequality says that `p` is the proximal point with parameter `sSup Q`.
  refine ⟨⟨sSup Q, hν⟩, ?_⟩
  have hprox : p = Prox[⟨sSup Q, hν⟩, f, hf] z := by
    refine (eq_proximityOperator_iff_sub_mem_subdifferential
      (smul_mem_gammaZero f hf ⟨sSup Q, hν⟩) z p).2 ?_
    rw [mem_subdifferential_iff]
    intro y
    change (⟪y - p, z - p⟫_ℝ : EReal) + ((sSup Q : ℝ) : EReal) * f p ≤ ((sSup Q : ℝ) : EReal) * f y
    rw [hfp]
    by_cases hy : y ∈ effectiveDomain f
    · rw [← hcoe y hy]
      have h := hmult y hy
      have hreal : ⟪y - p, z - p⟫_ℝ + sSup Q * ζ ≤ sSup Q * (f y : EReal).toReal := by
        linarith
      exact_mod_cast hreal
    · have htop : (f y : EReal) = ⊤ := not_lt_top_iff.1 hy
      rw [htop, EReal.coe_mul_top_of_pos hν]
      exact le_top
  rw [← hprox]
  exact hfp

/-- Proposition 29.37 (2): under the same assumptions, if `νbar ∈ ℝ₊₊` satisfies
`f (Prox[νbar, f, hf] z) = ζ`, then the metric projection of `z` onto
`C = lowerLevelSet f.asEReal ζ` is exactly that proximal point, expressed on the canonical
set-valued projector surface as `P[C] z = {Prox[νbar, f, hf] z}`. -/
theorem setValuedProjector_lowerLevelSet_eq_singleton_prox_of_prox_eq_level
    {f : H → Set.Ioi (⊥ : EReal)} (hf : f ∈ Γ₀(H)) {z : H} {ζ : ℝ}
    (hζ : (ζ : EReal) ∈ Set.Ioo (sInf (Set.range f.asEReal)) (f.asEReal z))
    (hC_subset : lowerLevelSet f.asEReal ζ ⊆ interior (effectiveDomain f))
    {νbar : PosReal} (hνbar : f.asEReal (Prox[νbar, f, hf] z) = (ζ : EReal)) :
    P[lowerLevelSet f.asEReal ζ] z = ({Prox[νbar, f, hf] z} : Set H) := by
  obtain ⟨p, hp⟩ : ∃ p, p = Prox[νbar, f, hf] z := ⟨_, rfl⟩
  rw [← hp] at hνbar ⊢
  change (f p : EReal) = ζ at hνbar
  have hpC : p ∈ lowerLevelSet f.asEReal ζ := hνbar.le
  have hsub := (eq_proximityOperator_iff_sub_mem_subdifferential
    (smul_mem_gammaZero f hf νbar) z p).1 hp
  -- On the level set, the subgradient inequality of `νbar • f` is the variational inequality.
  have hvar : ∀ y ∈ lowerLevelSet f.asEReal ζ, ⟪y - p, z - p⟫_ℝ ≤ 0 := by
    intro y hy
    have h : (⟪y - p, z - p⟫_ℝ : EReal) + ((νbar : ℝ) : EReal) * f p ≤
        ((νbar : ℝ) : EReal) * f y := (mem_subdifferential_iff _ _ _).1 hsub y
    rw [hνbar] at h
    have hle : ((νbar : ℝ) : EReal) * f y ≤ ((νbar : ℝ) : EReal) * ζ :=
      mul_le_mul_of_nonneg_left hy (EReal.coe_nonneg.2 νbar.2.le)
    have hreal : ⟪y - p, z - p⟫_ℝ + (νbar : ℝ) * ζ ≤ (νbar : ℝ) * ζ := by
      exact_mod_cast h.trans hle
    linarith
  have hC := isChebyshev_lowerLevelSet hf ⟨p, hpC⟩
  rw [setValuedProjector_eq_singleton_projectionPoint _ hC z,
    ← (eq_projectionPoint_iff_mem_and_inner_sub_right_nonpos hC
      (convex_lowerLevelSet_asEReal_of_mem_gammaZero hf ζ)).2 ⟨hpC, hvar⟩]

/-- Under Proposition 29.37's hypotheses, the proximal point at level `ζ` belongs to the
set-valued projector of the lower level set at `z`. -/
theorem prox_mem_setValuedProjector_lowerLevelSet_of_prox_eq_level
    {f : H → Set.Ioi (⊥ : EReal)} (hf : f ∈ Γ₀(H)) {z : H} {ζ : ℝ}
    (hζ : (ζ : EReal) ∈ Set.Ioo (sInf (Set.range f.asEReal)) (f.asEReal z))
    (hC_subset : lowerLevelSet f.asEReal ζ ⊆ interior (effectiveDomain f))
    {νbar : PosReal} (hνbar : f.asEReal (Prox[νbar, f, hf] z) = (ζ : EReal)) :
    Prox[νbar, f, hf] z ∈ P[lowerLevelSet f.asEReal ζ] z := by
  rw [setValuedProjector_lowerLevelSet_eq_singleton_prox_of_prox_eq_level
    hf hζ hC_subset hνbar]
  simp

/-- Under Proposition 29.37's hypotheses, any point of the set-valued projector of the lower level
set at `z` is the proximal point realizing the level `ζ`. -/
theorem eq_prox_of_mem_setValuedProjector_lowerLevelSet_of_prox_eq_level
    {f : H → Set.Ioi (⊥ : EReal)} (hf : f ∈ Γ₀(H)) {z : H} {ζ : ℝ}
    (hζ : (ζ : EReal) ∈ Set.Ioo (sInf (Set.range f.asEReal)) (f.asEReal z))
    (hC_subset : lowerLevelSet f.asEReal ζ ⊆ interior (effectiveDomain f))
    {νbar : PosReal} (hνbar : f.asEReal (Prox[νbar, f, hf] z) = (ζ : EReal)) {p : H}
    (hp : p ∈ P[lowerLevelSet f.asEReal ζ] z) :
    p = Prox[νbar, f, hf] z := by
  rw [setValuedProjector_lowerLevelSet_eq_singleton_prox_of_prox_eq_level
    hf hζ hC_subset hνbar] at hp
  simpa using hp

/-- Under Proposition 29.37's hypotheses, any Chebyshev projection point of the lower level set at
`z` is the proximal point realizing the level `ζ`. -/
theorem projectionPoint_lowerLevelSet_eq_prox_of_prox_eq_level
    {f : H → Set.Ioi (⊥ : EReal)} (hf : f ∈ Γ₀(H)) {z : H} {ζ : ℝ}
    (hζ : (ζ : EReal) ∈ Set.Ioo (sInf (Set.range f.asEReal)) (f.asEReal z))
    (hC_subset : lowerLevelSet f.asEReal ζ ⊆ interior (effectiveDomain f))
    {νbar : PosReal} (hνbar : f.asEReal (Prox[νbar, f, hf] z) = (ζ : EReal))
    (hC : IsChebyshev (lowerLevelSet f.asEReal ζ)) :
    P[lowerLevelSet f.asEReal ζ, hC] z = Prox[νbar, f, hf] z :=
  eq_prox_of_mem_setValuedProjector_lowerLevelSet_of_prox_eq_level
    hf hζ hC_subset hνbar (projectionPoint_mem_setValuedProjector _ hC z)

end ERealFunction
