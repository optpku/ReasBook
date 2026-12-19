/-
Authors: Chenyi Li, Siyuan Shao, Yijie Wang, Feiming Wang, Weiran Shi, Yuhao Jiang, Zebo Liu, Wentao Long
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: optpku/ReasBook@f9674e6420188b5921fdbff7917aaf0e10cfa8a0:ReasBook/Books/IntroductoryLecturesOnConvexOptimization_Nesterov_2004/README.md (Contributors).
-/
import Incoming.IntroductoryLecturesOnConvexOptimization_Nesterov_2004.Chap05.Theorem_5_4_6_13.OriginalExtension
import Incoming.IntroductoryLecturesOnConvexOptimization_Nesterov_2004.Chap05.Example_5_3_1_3

/-! # Limits of the unrestricted product formulas

A zero-dimensional final factor makes the original supremum norm exactly
the norm of the first coordinate. Thus these examples meet the old product
inner product assumptions as written.
-/

noncomputable section

namespace ConeComposition.Original.Obstruction

open Set Topology

abbrev Z := Fin 0 → ℝ

local instance product (A : Type*) [NormedAddCommGroup A] [InnerProductSpace ℝ A] :
    InnerProductSpace ℝ (A × Z) where
  toNormedSpace := Prod.normedSpace
  inner x y := inner ℝ x.1 y.1
  norm_sq_eq_re_inner x := by
    rw [Prod.norm_def, Subsingleton.elim x.2 0, norm_zero, max_eq_left (norm_nonneg _)]
    exact InnerProductSpace.norm_sq_eq_re_inner (𝕜 := ℝ) x.1
  conj_inner_symm x y := InnerProductSpace.conj_inner_symm x.1 y.1
  add_left x y z := inner_add_left x.1 y.1 z.1
  smul_left x y t := inner_smul_left x.1 y.1 t

def Q : Set ℝ := Ici 0
def K : ConvexCone ℝ ℂ := (⊥ : Submodule ℝ ℂ).toConvexCone
def g : ℝ → ℂ := Complex.ofRealCLM
def F (x : ℝ) : ℝ := -Real.log x
def G (z : ℂ × Z) := -(z.1.re ^ 2) - F z.1.re
def S : Set (ℂ × Z) := (fun z => z.1.im) ⁻¹' {0}

lemma K_iff {s : ℂ} : s ∈ K ↔ s = 0 := Submodule.mem_bot ℝ

lemma S_closed : IsClosed S :=
  isClosed_singleton.preimage (Complex.continuous_im.comp continuous_fst)

lemma S_convex : Convex ℝ S :=
  (convex_singleton (0 : ℝ)).linear_preimage
    (Complex.imCLM.toLinearMap.comp (LinearMap.fst ℝ ℂ Z))

lemma S_interior : interior S = ∅ := by
  let p := Complex.imCLM.comp (ContinuousLinearMap.fst ℝ ℂ Z)
  have ho : IsOpenMap p := p.isOpenMap (by
    intro r
    exact ⟨(⟨0,r⟩,0), rfl⟩)
  change interior (p ⁻¹' {0}) = ∅
  rw [← ho.preimage_interior_eq_interior_preimage p.continuous, interior_singleton, preimage_empty]

lemma recession (T : Set (ℂ × Z)) ⦃s : ℂ⦄ (hs : s ∈ (K : Set ℂ))
    ⦃p : ℂ × Z⦄ (hp : p ∈ T) (t : ℝ) (_ht : 0 ≤ t) : p + t • (s, (0 : Z)) ∈ T := by
  rw [K_iff.mp hs, show ((0:ℂ),(0:Z)) = 0 from rfl, smul_zero, add_zero]
  exact hp

lemma first : IsSelfConcordantBarrierOnWith (interior Q) 1 F := by
  rw [Q, interior_Ici]
  exact negLog_isSelfConcordantBarrierOnWith_nonnegativeRay

lemma second {T : Set (ℂ × Z)} (h : interior T = ∅) :
    IsSelfConcordantBarrierOnWith (interior T) 1 G := by
  rw [h]
  exact ⟨⟨isOpen_empty, contDiffOn_empty, ⟨convex_empty, fun _ hx => hx.elim⟩,
    fun hx => hx.elim⟩, fun hx => hx.elim⟩

lemma derivs (x : ℝ) (n : ℕ) (h : 2 ≤ n) : iteratedFDeriv ℝ n g x = 0 := by
  obtain ⟨i, rfl⟩ := Nat.exists_eq_add_of_le h
  rw [add_comm, iteratedFDeriv_succ_eq_comp_right]
  simp [g, ContinuousLinearMap.fderiv, iteratedFDeriv_succ_const]

lemma concave : IsThreeTimesContDiffConcaveOnWith Q K g := by
  letI : Fact (IsClosed (K : Set ℂ)) :=
    ⟨show IsClosed ((⊥ : Submodule ℝ ℂ) : Set ℂ) by simp⟩
  refine ⟨isClosed_Ici, convex_Ici _, Complex.ofRealCLM.contDiff.contDiffOn, ?_⟩
  intro x hx d
  rw [iteratedFDerivWithin_of_isOpen 2 isOpen_interior hx, derivs _ _ le_rfl]
  simp [K_iff]

lemma compatible : IsBetaCompatibleWith Q K F 1 g := by
  refine ⟨convex_Ici _, by rw [Q, interior_Ici]; exact nonempty_Ioi, le_rfl,
    ⟨1, first⟩, Complex.ofRealCLM.contDiff.contDiffOn, ?_⟩
  intro x hx d
  simp [vectorSecondDirectionalDerivative, vectorThirdDirectionalDerivative,
    ReasLib.secondDirectionalFDeriv, ReasLib.thirdDirectionalFDeriv,
    derivs x 2 le_rfl, derivs x 3 (by decide), K_iff]

lemma feasible : coneCompositionFeasibleSet Q K g S =
    (Prod.fst : ℝ × Z → ℝ) ⁻¹' Q := by
  rw [coneCompositionFeasibleSet_eq_graphConstraintSet (K_iff.mpr rfl) (recession S)]
  ext p
  exact and_iff_left (show (g p.1,p.2) ∈ S from rfl)

lemma nonconvex :
    ¬ IsSelfConcordantBarrierOnWith (interior (coneCompositionFeasibleSet Q K g S))
      (1 + (1:NNReal)^3 * 1) (coneCompositionBarrier F G g 1) := by
  rw [feasible, ← isOpenMap_fst.preimage_interior_eq_interior_preimage continuous_fst, Q,
    interior_Ici]
  intro h
  have hc := h.toIsStandardSelfConcordantOn.convexOn.2
    (show ((1,0) : ℝ × Z) ∈ Prod.fst ⁻¹' Ioi (0 : ℝ) from (zero_lt_one : (0:ℝ) < 1))
    (show ((3,0) : ℝ × Z) ∈ Prod.fst ⁻¹' Ioi (0 : ℝ) from (by norm_num : (0:ℝ) < 3))
    (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num)
  norm_num [coneCompositionBarrier, G, g, Prod.smul_mk, Prod.mk_add_mk] at hc

/-- Feasibility is not guaranteed by the original hypotheses. -/
theorem not_coneCompositionBarrier_sourceBarrierOnFeasibleInterior :
    ¬ (∀ {Q : Set ℝ} {Q₂ : Set (ℂ × Z)} {K : ConvexCone ℝ ℂ}
    {F : ℝ → ℝ} {Φ : ℂ × Z → ℝ} {ξ : ℝ → ℂ} {β μ ν : NNReal}
    (_hξ_concave : IsThreeTimesContDiffConcaveOnWith Q K ξ)
    (_hξ_compat : IsBetaCompatibleWith Q K F β ξ)
    (_hQ₂_closed : IsClosed Q₂)
    (_hQ₂_convex : Convex ℝ Q₂)
    (_hF : IsSelfConcordantBarrierOnWith (interior Q) ν F)
    (_hΦ : IsSelfConcordantBarrierOnWith (interior Q₂) μ Φ)
    (_hK_recession :
      ∀ ⦃s : ℂ⦄ (_hs : s ∈ (K : Set ℂ)) ⦃p : ℂ × Z⦄
        (_hp : p ∈ Q₂) (τ : ℝ) (_hτ : 0 ≤ τ),
          p + τ • (s, (0 : Z)) ∈ Q₂),
    IsConeCompositionBarrierSourceBarrierOnFeasibleInterior
      Q Q₂ K F Φ ξ β μ ν) := by
  intro h
  have H := h concave compatible (isClosed_empty (X := ℂ × Z))
    (convex_empty (𝕜 := ℝ)) first (second interior_empty) (recession ∅)
  obtain ⟨_, hψ⟩ := H.exists_barrierFunctionOn
  obtain ⟨p, hp⟩ := hψ.interior_nonempty
  obtain ⟨_, _, _, hy⟩ := interior_subset hp
  exact hy.elim

/-- A whole graph can lie on a face, leaving the outer data unrestricted there. -/
theorem not_coneCompositionBarrier_isSelfConcordantBarrierOnWith_onFeasibleInterior :
    ¬ (∀ {Q : Set ℝ} {Q₂ : Set (ℂ × Z)} {K : ConvexCone ℝ ℂ}
    {F : ℝ → ℝ} {Φ : ℂ × Z → ℝ} {ξ : ℝ → ℂ} {β μ ν : NNReal}
    (_hξ_concave : IsThreeTimesContDiffConcaveOnWith Q K ξ)
    (_hξ_compat : IsBetaCompatibleWith Q K F β ξ)
    (_hQ₂_closed : IsClosed Q₂)
    (_hQ₂_convex : Convex ℝ Q₂)
    (_hF : IsSelfConcordantBarrierOnWith (interior Q) ν F)
    (_hΦ : IsSelfConcordantBarrierOnWith (interior Q₂) μ Φ)
    (_hK_recession :
      ∀ ⦃s : ℂ⦄ (_hs : s ∈ (K : Set ℂ)) ⦃p : ℂ × Z⦄
        (_hp : p ∈ Q₂) (τ : ℝ) (_hτ : 0 ≤ τ),
          p + τ • (s, (0 : Z)) ∈ Q₂),
    IsSelfConcordantBarrierOnWith
      (interior (coneCompositionFeasibleSet Q K ξ Q₂))
      (μ + β ^ 3 * ν)
      (coneCompositionBarrier F Φ ξ β)) := by
  intro h
  exact nonconvex (h concave compatible S_closed S_convex first (second S_interior) (recession S))

/-- Even on an unconstrained domain the old definition could not supply
continuity of the prescribed formula for arbitrary data. -/
theorem not_coneCompositionBarrierOnFeasibleInterior :
    ¬ (∀ (Q : Set ℝ) (Q₂ : Set (ℂ × Z)) (K : ConvexCone ℝ ℂ)
      (F : ℝ → ℝ) (Φ : ℂ × Z → ℝ) (ξ : ℝ → ℂ) (β : NNReal),
      Continuous (fun q : interior (coneCompositionFeasibleSet Q K ξ Q₂) =>
        coneCompositionBarrier F Φ ξ β q.1)) := by
  intro h
  have he : coneCompositionFeasibleSet (univ : Set ℝ) K g (univ : Set (ℂ × Z)) = univ := by
    rw [coneCompositionFeasibleSet_eq_graphConstraintSet (K_iff.mpr rfl) (recession _)]
    exact Set.eq_univ_of_forall (fun _ => ⟨trivial, trivial⟩)
  let v : ℝ → interior (coneCompositionFeasibleSet (univ : Set ℝ) K g (univ : Set (ℂ × Z))) :=
    fun x => ⟨(x, 0), by rw [he, interior_univ]; exact mem_univ _⟩
  let spike (x : ℝ) : ℝ := if x = 0 then 1 else 0
  have hv : Continuous v := (continuous_id.prodMk continuous_const).subtype_mk _
  have hs : Continuous spike := by
    simpa [v, Function.comp_def, coneCompositionBarrier, spike] using
      (h univ univ K spike (fun _ => 0) g 1).comp hv
  have hs' : IsOpen ({0} : Set ℝ) := by
    have hu : spike ⁻¹' Ioi 0 = {0} := by
      ext x
      by_cases hx : x = 0 <;> simp [spike, hx]
    exact hu ▸ isOpen_Ioi.preimage hs
  exact (singleton_nonempty _).ne_empty (hs'.interior_eq.symm.trans (interior_singleton (0 : ℝ)))

end ConeComposition.Original.Obstruction
