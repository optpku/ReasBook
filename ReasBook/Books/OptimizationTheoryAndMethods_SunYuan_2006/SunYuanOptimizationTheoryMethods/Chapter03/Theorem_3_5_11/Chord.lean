/-
Authors: Chenyi Li, Wanli Ma, Zichen Wang
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: optpku/ReasBook@f9674e6420188b5921fdbff7917aaf0e10cfa8a0:ReasBook/Books/OptimizationTheoryAndMethods_SunYuan_2006/README.md (Contributors).
-/

import SunYuanOptimizationTheoryMethods.Chapter03.Theorem_3_5_11.Unit

/-!
# Positive limiting step sizes force chords between stationary points

An unrestricted sequence of unit curvature directions has a bounded
sequence of step sizes on a compact initial sublevel. The positive
subsequential limits of those step sizes have a geometric description.
-/

noncomputable section

open Filter Topology Module.End

section

variable {n : ℕ}

local notation "V" => EuclideanSpace ℝ (Fin n)

variable {D : Set (EuclideanSpace ℝ (Fin n))} {f : EuclideanSpace ℝ (Fin n) → ℝ}
  {x s d : ℕ → EuclideanSpace ℝ (Fin n)} {α μ : ℕ → ℝ} {x₀ : EuclideanSpace ℝ (Fin n)}
  {ρ σ : ℝ}

/-- Any accepted step is bounded by the distance of the two endpoints. -/
theorem secondOrderStepRule_unit_size_le
    (h : IsNegativeCurvatureDirectionSequenceOn f D x₀ x s d α ρ σ) (k : ℕ) :
    α k ≤ ‖x (k+1) - x k‖ := by
  have hs : 0 ≤ inner ℝ (d k) (s k) := by
    rw [h.gradient_step k, inner_neg_right, neg_nonneg]
    exact (h.descent_pair k).elim (fun hw => hw.inner_right_nonpos)
      (fun hw => hw.inner_right_nonpos)
  have hα := (h.step_size_pos k).le
  have he := (NegativeCurvature.displacement_bounds hα hs).1
  rw [h.step_eq k, negativeCurvatureSearchPath, add_assoc, add_sub_cancel_left]
  simpa only [norm_smul, h.direction_unit k, Real.norm_of_nonneg hα, mul_one] using he

theorem secondOrderStepRule_unit_size_bounded
    (hK : IsCompact (negativeCurvatureLevelSet D f x₀))
    (h : IsNegativeCurvatureDirectionSequenceOn f D x₀ x s d α ρ σ) :
    ∃ M : ℝ, ∀ k, α k ≤ M := by
  obtain ⟨M,hM⟩ := hK.isBounded.exists_norm_le
  have hx := secondOrderStepRule_iterates_memLevelSet h.toIsBoundedNegativeCurvatureDirectionSequenceOn
  exact ⟨M+M, fun k => (secondOrderStepRule_unit_size_le h k).trans
    ((norm_sub_le _ _).trans (add_le_add (hM _ (hx _)) (hM _ (hx _))))⟩

variable (hD : IsOpen D) (hC2 : ContDiffOn ℝ 2 f D)
  (hK : IsCompact (negativeCurvatureLevelSet D f x₀))
  (h : IsNegativeCurvatureDirectionSequenceOn f D x₀ x s d α ρ σ)
  (hLeast : ∀ k, IsLeast
    {v : ℝ | HasEigenvalue (Matrix.toEuclideanLin (hessianMatrixAt f (x k))) v} (μ k))
  (hd : ∀ k, hessianAt f (x k) (d k) = μ k • d k)

include hD hC2 hK h hLeast hd

/-- A positive limit of the accepted step sizes is the length of a
chord between distinct stationary points of equal value. The chord
lies in the kernel at the first endpoint. No backtracking assumption. -/
theorem secondOrderStepRule_unit_chord {φ : ℕ → ℕ} {r : ℝ}
    (hφ : StrictMono φ) (hr : 0 < r) (ha : Tendsto (α ∘ φ) atTop (𝓝 r)) :
    ∃ p ∈ negativeCurvatureStationaryPointsInLevelSet D f x₀,
      ∃ q ∈ negativeCurvatureStationaryPointsInLevelSet D f x₀,
        HasPositiveSemidefiniteHessianAt f p ∧ HasPositiveSemidefiniteHessianAt f q ∧
        f p = f q ∧ hessianAt f p (q - p) = 0 ∧ ‖q - p‖ = r ∧ p ≠ q := by
  have hx := secondOrderStepRule_iterates_memLevelSet h.toIsBoundedNegativeCurvatureDirectionSequenceOn
  obtain ⟨p, hp, ψ, hψ, hxp⟩ := hK.tendsto_subseq (fun i => hx (φ i))
  obtain ⟨q, hq, τ, hτ, hxq⟩ := hK.tendsto_subseq (fun i => hx (φ (ψ i) + 1))
  let ν := φ ∘ ψ ∘ τ
  have hν := hφ.comp (hψ.comp hτ)
  have hν' : StrictMono (fun i => ν i + 1) := fun i j hij => Nat.add_lt_add_right (hν hij) _
  have hp' : Tendsto (x ∘ ν) atTop (𝓝 p) := hxp.comp hτ.tendsto_atTop
  have hq' : Tendsto (x ∘ fun i => ν i + 1) atTop (𝓝 q) := hxq
  obtain ⟨_, hpS, hpP, -⟩ := secondOrderStepRule_unit_cluster hD hC2 hK h hLeast hd hν hp'
  obtain ⟨_, hqS, hqP, -⟩ := secondOrderStepRule_unit_cluster hD hC2 hK h hLeast hd hν' hq'
  have hsame : f p = f q := by
    have ht := (secondOrderStepRule_objectiveAlong_tendsto hD hC2 hp.1 hp').sub
      (secondOrderStepRule_objectiveAlong_tendsto hD hC2 hq.1 hq')
    exact sub_eq_zero.mp (tendsto_nhds_unique ht
      ((secondOrderStepRule_objectiveGap_tendsto_zero hC2 hK h).comp hν.tendsto_atTop))
  have hα : Tendsto (α ∘ ν) atTop (𝓝 r) := ha.comp (hψ.comp hτ).tendsto_atTop
  have hs := (secondOrderStepRule_auxiliaryStep_tendsto_zero hD hC2 hK
    h.toIsBoundedNegativeCurvatureDirectionSequenceOn).comp hν.tendsto_atTop
  have hlin : Tendsto (fun i => α (ν i) • d (ν i)) atTop (𝓝 (q-p)) := by
    have hv := (hq'.sub hp').sub ((hα.pow 2).smul hs)
    rw [smul_zero, sub_zero] at hv
    refine Tendsto.congr' (Eventually.of_forall fun i => ?_) hv
    simp only [ν, Function.comp_apply, h.step_eq, negativeCurvatureSearchPath,
      add_assoc, add_sub_cancel_left, add_sub_cancel_right]
  have hdist : ‖q-p‖ = r := by
    have ht : Tendsto (fun i => ‖α (ν i) • d (ν i)‖) atTop (𝓝 r) := by
      simpa only [norm_smul, Real.norm_of_nonneg (h.step_size_pos _).le, h.direction_unit,
        mul_one, Function.comp_def] using hα
    exact tendsto_nhds_unique hlin.norm ht
  have hker : hessianAt f p (q-p) = 0 := by
    have hH : ContinuousAt (hessianAt f) p :=
      continuousAt_gradientFDeriv_of_contDiffOn f hD hC2 hp.1
    have hh : Tendsto (fun i => hessianAt f (x (ν i)) (α (ν i) • d (ν i))) atTop
        (𝓝 (hessianAt f p (q-p))) := (Continuous.clm_apply continuous_fst continuous_snd).continuousAt.tendsto.comp
          (Filter.Tendsto.prodMk_nhds (hH.tendsto.comp hp') hlin)
    have hz := ((leastEigenvalue_tendsto_zero_of_secondOrderStepRule hD hC2 hK h hd).comp
      hν.tendsto_atTop).smul hlin
    rw [zero_smul] at hz
    refine tendsto_nhds_unique hh (Tendsto.congr' (Eventually.of_forall fun i => ?_) hz)
    simp only [Function.comp_apply, map_smul, hd]
    exact smul_comm _ _ _
  refine ⟨p,⟨hp,hpS⟩,q,⟨hq,hqS⟩,hpP,hqP,hsame,hker,hdist,?_⟩
  intro he
  rw [he, sub_self, norm_zero] at hdist
  exact hr.ne hdist

/-- A sufficient geometric condition independent of the step grid. -/
theorem secondOrderStepRule_unit_converges_of_no_chords
    (hS : Set.Finite (negativeCurvatureStationaryPointsInLevelSet D f x₀))
    (hsep : ∀ p ∈ negativeCurvatureStationaryPointsInLevelSet D f x₀,
      ∀ q ∈ negativeCurvatureStationaryPointsInLevelSet D f x₀,
        HasPositiveSemidefiniteHessianAt f p → HasPositiveSemidefiniteHessianAt f q →
        f p = f q → hessianAt f p (q-p) = 0 → p = q) :
    ∃ z, Tendsto x atTop (𝓝 z) := by
  rw [secondOrderStepRule_unit_converges_iff hD hC2 hK hS h]
  by_contra hne
  obtain ⟨ε,hε,φ,hφ,hb⟩ := secondOrderStepRule_badAlphaSubseq h.step_size_pos hne
  obtain ⟨M,hM⟩ := secondOrderStepRule_unit_size_bounded hK h
  obtain ⟨r,hr,ψ,hψ,ha⟩ := (isCompact_Icc (a := ε) (b := M)).tendsto_subseq
    (x := α ∘ φ) (fun i => ⟨hb i,hM _⟩)
  obtain ⟨p,hp,q,hq,hP,hQ,he,hz,-,hne'⟩ := secondOrderStepRule_unit_chord
    hD hC2 hK h hLeast hd (hφ.comp hψ) (hε.trans_le hr.1) ha
  exact hne' (hsep p hp q hq hP hQ he hz)

end
