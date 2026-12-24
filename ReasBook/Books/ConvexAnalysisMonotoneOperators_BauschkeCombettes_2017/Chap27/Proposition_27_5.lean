/-
Authors: Yifan Bai, Zichen Wang, Zaiwen Wen
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: optpku/ReasBook@27b1884b425e21534fa998f6ea571f578671cc34:ReasBook/Books/ConvexAnalysisMonotoneOperators_BauschkeCombettes_2017/README.md (Contributors).
-/

import ConvexAnalysisMonotoneOperators_BauschkeCombettes_2017.Chap11.Definition_11_3
import ConvexAnalysisMonotoneOperators_BauschkeCombettes_2017.Chap12.Definition_12_34
import ConvexAnalysisMonotoneOperators_BauschkeCombettes_2017.Chap12.Corollary_12_31
import ConvexAnalysisMonotoneOperators_BauschkeCombettes_2017.Chap13.Corollary_13_38
import ConvexAnalysisMonotoneOperators_BauschkeCombettes_2017.Chap13.Proposition_13_48
import ConvexAnalysisMonotoneOperators_BauschkeCombettes_2017.Chap15.Definition_15_19
import ConvexAnalysisMonotoneOperators_BauschkeCombettes_2017.Chap15.Definition_15_24_1
import ConvexAnalysisMonotoneOperators_BauschkeCombettes_2017.Chap15.FenchelSameSpaceAttainment
import ConvexAnalysisMonotoneOperators_BauschkeCombettes_2017.Chap15.Proposition_15_24
import ConvexAnalysisMonotoneOperators_BauschkeCombettes_2017.Chap16.Theorem_16_3
import ConvexAnalysisMonotoneOperators_BauschkeCombettes_2017.Chap16.Proposition_16_6
import ConvexAnalysisMonotoneOperators_BauschkeCombettes_2017.Chap19.Theorem_19_1

open Set
open scoped InnerProductSpace Pointwise

noncomputable section

universe u v

namespace ERealFunction

open ContinuousLinearMap

section PolyhedralCertificate

/-- Helper for Proposition 27.5: Farkas' lemma for finitely many linear functionals. If `γ ≤ 0`
wherever all `α i ≤ 0`, then `γ` is a nonnegative combination of the `α i`. The proof is Bartl's
induction on the number of functionals. -/
private lemma exists_nonneg_sum_smul_eq_of_forall_nonpos
    {W ι : Type*} [AddCommGroup W] [Module ℝ W] (s : Finset ι) :
    ∀ (α : ι → W →ₗ[ℝ] ℝ) (γ : W →ₗ[ℝ] ℝ),
      (∀ w, (∀ i ∈ s, α i w ≤ 0) → γ w ≤ 0) →
      ∃ c : ι → ℝ, (∀ i ∈ s, 0 ≤ c i) ∧ γ = ∑ i ∈ s, c i • α i := by
  classical
  induction s using Finset.induction_on with
  | empty =>
      intro α γ h
      refine ⟨0, by simp, ?_⟩
      ext w
      have h₁ := h w (by simp)
      have h₂ := h (-w) (by simp)
      rw [map_neg] at h₂
      simp only [Finset.sum_empty, LinearMap.zero_apply]
      linarith
  | insert j s hj ih =>
      intro α γ h
      have hne : ∀ i ∈ s, i ≠ j := fun i hi hij ↦ hj (hij ▸ hi)
      by_cases hdrop : ∀ w, (∀ i ∈ s, α i w ≤ 0) → γ w ≤ 0
      · -- The functional `α j` is not needed.
        obtain ⟨c, hc, hγ⟩ := ih α γ hdrop
        refine ⟨Function.update c j 0, ?_, ?_⟩
        · intro i hi
          rcases Finset.mem_insert.1 hi with rfl | hi
          · simp
          · rw [Function.update_of_ne (hne i hi)]
            exact hc i hi
        · rw [Finset.sum_insert hj, Function.update_self, zero_smul, zero_add, hγ]
          exact Finset.sum_congr rfl fun i hi ↦ by rw [Function.update_of_ne (hne i hi)]
      · -- Otherwise some `w₀` violates the conclusion; project along it onto `ker (α j)`.
        push Not at hdrop
        obtain ⟨w₀, hw₀, hγ₀⟩ := hdrop
        have hj₀ : 0 < α j w₀ := by
          by_contra hcon
          refine absurd (h w₀ fun i hi ↦ ?_) (not_le.2 hγ₀)
          rcases Finset.mem_insert.1 hi with rfl | hi
          · exact not_lt.1 hcon
          · exact hw₀ i hi
        obtain ⟨c, hc, hγ⟩ :=
          ih (fun i ↦ α i - (α i w₀ / α j w₀) • α j) (γ - (γ w₀ / α j w₀) • α j) (by
            intro w hw
            have hw' := h (w - (α j w / α j w₀) • w₀) (by
              intro i hi
              rw [map_sub, map_smul, smul_eq_mul]
              rcases Finset.mem_insert.1 hi with rfl | hi
              · rw [div_mul_cancel₀ _ hj₀.ne', sub_self]
              · have hi' := hw i hi
                rw [LinearMap.sub_apply, LinearMap.smul_apply, smul_eq_mul] at hi'
                calc
                  α i w - α j w / α j w₀ * α i w₀ = α i w - α i w₀ / α j w₀ * α j w := by ring
                  _ ≤ 0 := hi')
            rw [map_sub, map_smul, smul_eq_mul] at hw'
            rw [LinearMap.sub_apply, LinearMap.smul_apply, smul_eq_mul]
            calc
              γ w - γ w₀ / α j w₀ * α j w = γ w - α j w / α j w₀ * γ w₀ := by ring
              _ ≤ 0 := hw')
        refine ⟨Function.update c j ((γ w₀ - ∑ i ∈ s, c i * α i w₀) / α j w₀), ?_, ?_⟩
        · intro i hi
          rcases Finset.mem_insert.1 hi with rfl | hi
          · rw [Function.update_self]
            have hsum : ∑ k ∈ s, c k * α k w₀ ≤ 0 :=
              Finset.sum_nonpos fun k hk ↦ mul_nonpos_of_nonneg_of_nonpos (hc k hk) (hw₀ k hk)
            exact div_nonneg (by linarith) hj₀.le
          · rw [Function.update_of_ne (hne i hi)]
            exact hc i hi
        · ext w
          have hw := congrArg (fun φ : W →ₗ[ℝ] ℝ ↦ φ w) hγ
          simp only [LinearMap.sub_apply, LinearMap.smul_apply, smul_eq_mul,
            LinearMap.sum_apply] at hw
          have hsplit : ∑ i ∈ s, c i * (α i w - α i w₀ / α j w₀ * α j w) =
              ∑ i ∈ s, c i * α i w - α j w / α j w₀ * ∑ i ∈ s, c i * α i w₀ := by
            rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
            exact Finset.sum_congr rfl fun i _ ↦ by ring
          have hupdate : ∑ i ∈ s,
              Function.update c j ((γ w₀ - ∑ k ∈ s, c k * α k w₀) / α j w₀) i * α i w =
                ∑ i ∈ s, c i * α i w :=
            Finset.sum_congr rfl fun i hi ↦ by rw [Function.update_of_ne (hne i hi)]
          rw [Finset.sum_insert hj, LinearMap.add_apply, LinearMap.sum_apply]
          simp only [LinearMap.smul_apply, smul_eq_mul, Function.update_self]
          rw [hupdate]
          rw [hsplit] at hw
          calc
            γ w = (γ w - γ w₀ / α j w₀ * α j w) + γ w₀ / α j w₀ * α j w := by ring
            _ = (γ w₀ - ∑ k ∈ s, c k * α k w₀) / α j w₀ * α j w + ∑ i ∈ s, c i * α i w := by
              rw [hw]
              ring

/-- Helper for Proposition 27.5: a continuous linear functional bounded by `μ` on the slice
`Q ∩ (z₀ + M)` of a polyhedral set `Q` is bounded on all of `Q` by `μ` plus a functional that
vanishes on `M`. -/
private lemma exists_annihilator_of_le_on_polyhedral_slice
    {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] {Q : Set X} (hQ : Q.IsPolyhedral)
    {z₀ : X} (hz₀ : z₀ ∈ Q) (M : Submodule ℝ X) (c : X →L[ℝ] ℝ) (μ : ℝ)
    (hc : ∀ q ∈ Q, q - z₀ ∈ M → c q ≤ μ) :
    ∃ φ : X →L[ℝ] ℝ, (∀ w ∈ M, φ w = 0) ∧ ∀ q ∈ Q, c q ≤ μ + φ (q - z₀) := by
  classical
  obtain ⟨t₀, rfl⟩ := hQ
  -- Adding the trivial half-space `0 ≤ 1` encodes the sign of the homogenizing variable.
  let t : Finset ((X →L[ℝ] ℝ) × ℝ) := insert ((0 : X →L[ℝ] ℝ), (1 : ℝ)) t₀
  have hmem : ∀ q : X, q ∈ ⋂ p ∈ t₀, closedHalfspace p.1 p.2 ↔ ∀ p ∈ t, p.1 q ≤ p.2 := by
    intro q
    simp [t, Set.mem_iInter, Set.mem_closedHalfspace_iff]
  rw [hmem] at hz₀
  let α : (X →L[ℝ] ℝ) × ℝ → (M × ℝ) →ₗ[ℝ] ℝ := fun p ↦
    ((p.1 : X →ₗ[ℝ] ℝ).comp M.subtype).coprod ((p.1 z₀ - p.2) • LinearMap.id)
  let γ : (M × ℝ) →ₗ[ℝ] ℝ :=
    ((c : X →ₗ[ℝ] ℝ).comp M.subtype).coprod ((c z₀ - μ) • LinearMap.id)
  have hα : ∀ p (w : M) (s : ℝ), α p (w, s) = p.1 (w : X) + (p.1 z₀ - p.2) * s := by
    intro p w s
    simp [α]
  have hγ_apply : ∀ (w : M) (s : ℝ), γ (w, s) = c (w : X) + (c z₀ - μ) * s := by
    intro w s
    simp [γ]
  obtain ⟨a, ha, hγ⟩ := exists_nonneg_sum_smul_eq_of_forall_nonpos t α γ (by
    rintro ⟨w, s⟩ hws
    have hp : ∀ p ∈ t, p.1 (w : X) + (p.1 z₀ - p.2) * s ≤ 0 := fun p hp ↦ by
      rw [← hα]
      exact hws p hp
    have hs : 0 ≤ s := by
      have h := hp ((0 : X →L[ℝ] ℝ), (1 : ℝ)) (Finset.mem_insert_self _ _)
      simp only [_root_.zero_apply] at h
      linarith
    rw [hγ_apply]
    -- Along the ray through `w`, the slice inequality holds at every admissible step.
    have hray : ∀ r : ℝ, 0 ≤ r → (∀ p ∈ t, p.1 z₀ + r * p.1 (w : X) ≤ p.2) →
        c z₀ + r * c (w : X) ≤ μ := by
      intro r _ hr
      have h := hc (z₀ + r • (w : X))
        ((hmem _).2 fun p hp ↦ by
          rw [map_add, map_smul, smul_eq_mul]
          exact hr p hp)
        (by
          rw [add_sub_cancel_left]
          exact M.smul_mem r w.2)
      rwa [map_add, map_smul, smul_eq_mul] at h
    rcases hs.eq_or_lt with rfl | hs
    · -- `w` is a recession direction of the polyhedral set.
      simp only [mul_zero, add_zero] at hp ⊢
      by_contra hcw
      have hcw' : 0 < c (w : X) := not_le.1 hcw
      have hstep : ∀ r : ℝ, 0 ≤ r → c z₀ + r * c (w : X) ≤ μ := fun r hr ↦
        hray r hr fun p hpt ↦ by
          nlinarith [hz₀ p hpt, mul_nonpos_of_nonneg_of_nonpos hr (hp p hpt)]
      have h₀ := hstep 0 le_rfl
      have h₁ := hstep ((μ - c z₀ + 1) / c (w : X)) (div_nonneg (by linarith) hcw'.le)
      rw [div_mul_cancel₀ _ hcw'.ne'] at h₁
      linarith
    · -- Otherwise rescale to a genuine point of the slice.
      have h := hray s⁻¹ (inv_nonneg.2 hs.le) fun p hpt ↦ by
        have h' := mul_le_mul_of_nonneg_left (hp p hpt) (inv_nonneg.2 hs.le)
        rw [mul_zero, mul_add, mul_comm (p.1 z₀ - p.2) s, inv_mul_cancel_left₀ hs.ne'] at h'
        linarith
      have h' := mul_le_mul_of_nonneg_left h hs.le
      rw [mul_add, mul_inv_cancel_left₀ hs.ne'] at h'
      linarith)
  -- Read off the two coordinates of the Farkas identity.
  have hM : ∀ w ∈ M, c w = ∑ p ∈ t, a p * p.1 w := by
    intro w hw
    have h := congrArg (fun φ : (M × ℝ) →ₗ[ℝ] ℝ ↦ φ (⟨w, hw⟩, 0)) hγ
    simpa [hα, hγ_apply, LinearMap.sum_apply] using h
  have hone : c z₀ - μ = ∑ p ∈ t, a p * (p.1 z₀ - p.2) := by
    have h := congrArg (fun φ : (M × ℝ) →ₗ[ℝ] ℝ ↦ φ (0, 1)) hγ
    simpa [hα, hγ_apply, LinearMap.sum_apply] using h
  have hφ : ∀ x : X, (c - ∑ p ∈ t, a p • p.1) x = c x - ∑ p ∈ t, a p * p.1 x := by
    intro x
    simp
  refine ⟨c - ∑ p ∈ t, a p • p.1, ?_, ?_⟩
  · intro w hw
    rw [hφ, hM w hw, sub_self]
  · intro q hq
    rw [hmem] at hq
    rw [map_sub, hφ, hφ]
    have hsum : ∑ p ∈ t, a p * p.1 q ≤ ∑ p ∈ t, a p * p.2 :=
      Finset.sum_le_sum fun p hp ↦ mul_le_mul_of_nonneg_left (hq p hp) (ha p hp)
    have hone' : c z₀ - μ = ∑ p ∈ t, a p * p.1 z₀ - ∑ p ∈ t, a p * p.2 := by
      rw [hone, ← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun p _ ↦ by ring
    linarith

/-- Helper for Proposition 27.5: a product of polyhedral sets is polyhedral. -/
private lemma isPolyhedral_prod
    {X Y : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    {A : Set X} {B : Set Y} (hA : A.IsPolyhedral) (hB : B.IsPolyhedral) :
    (A ×ˢ B).IsPolyhedral := by
  classical
  obtain ⟨s, rfl⟩ := hA
  obtain ⟨t, rfl⟩ := hB
  refine ⟨s.image (fun p ↦ (p.1.comp (ContinuousLinearMap.fst ℝ X Y), p.2)) ∪
    t.image (fun p ↦ (p.1.comp (ContinuousLinearMap.snd ℝ X Y), p.2)), ?_⟩
  ext ⟨x, y⟩
  simp only [Set.mem_prod, Set.mem_iInter, Set.mem_closedHalfspace_iff, Finset.mem_union,
    Finset.mem_image]
  constructor
  · rintro ⟨hs, ht⟩ _ (⟨p, hp, rfl⟩ | ⟨p, hp, rfl⟩)
    · exact hs p hp
    · exact ht p hp
  · intro h
    exact ⟨fun p hp ↦ h _ (Or.inl ⟨p, hp, rfl⟩), fun p hp ↦ h _ (Or.inr ⟨p, hp, rfl⟩)⟩

/-- Helper for Proposition 27.5: on the effective domain, `toReal` recovers the function value. -/
private lemma coe_toReal_of_mem_effectiveDomain
    {E : Type*} {φ : E → Set.Ioi (⊥ : EReal)} {x : E} (hx : x ∈ effectiveDomain φ) :
    (((φ x : EReal).toReal : ℝ) : EReal) = (φ x : EReal) :=
  EReal.coe_toReal (ne_of_lt hx) (ne_of_gt (φ x).2)

/-- Helper for Proposition 27.5: a point of the epigraph lies over the effective domain, above the
real function value. -/
private lemma mem_effectiveDomain_and_toReal_le_of_mem_epigraph
    {E : Type*} {φ : E → Set.Ioi (⊥ : EReal)} {x : E} {r : ℝ}
    (h : (x, r) ∈ epigraph φ.asEReal) :
    x ∈ effectiveDomain φ ∧ (φ x : EReal).toReal ≤ r := by
  have hxr : (φ x : EReal) ≤ (r : EReal) := h
  have hx : x ∈ effectiveDomain φ := lt_of_le_of_lt hxr (EReal.coe_lt_top r)
  exact ⟨hx, EReal.coe_le_coe_iff.1 ((coe_toReal_of_mem_effectiveDomain hx).trans_le hxr)⟩

private lemma mk_toReal_mem_epigraph
    {E : Type*} {φ : E → Set.Ioi (⊥ : EReal)} {x : E} (hx : x ∈ effectiveDomain φ) :
    (x, (φ x : EReal).toReal) ∈ epigraph φ.asEReal :=
  (coe_toReal_of_mem_effectiveDomain hx).ge

variable {H : Type u} {K : Type v}
variable [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
variable [NormedAddCommGroup K] [InnerProductSpace ℝ K] [CompleteSpace K]

omit [CompleteSpace H] in
/-- Helper for Proposition 27.5: if `f` and `g` are polyhedral and `f + g ∘ L` is feasible, then
each real lower bound `m` of `f + g ∘ L` is certified by a vector `v` with
`⟪y - L x, v⟫ ≤ f x + g y - m`. -/
private lemma exists_inner_sub_le_of_polyhedral
    {f : H → Set.Ioi (⊥ : EReal)} (hfPoly : Polyhedral f.asEReal)
    {g : K → Set.Ioi (⊥ : EReal)} (hgPoly : Polyhedral g.asEReal) (L : H →L[ℝ] K)
    {x₀ : H} (hx₀f : x₀ ∈ effectiveDomain f) (hx₀g : L x₀ ∈ effectiveDomain g) {m : ℝ}
    (hm : ∀ x ∈ effectiveDomain f, L x ∈ effectiveDomain g →
      m ≤ (f x : EReal).toReal + (g (L x) : EReal).toReal) :
    ∃ v : K, ∀ x ∈ effectiveDomain f, ∀ y ∈ effectiveDomain g,
      ⟪y - L x, v⟫_ℝ ≤ (f x : EReal).toReal + (g y : EReal).toReal - m := by
  -- Work with quadruples `((x, r), (y, s))` in the product of the two epigraphs.
  let ψ : ((H × ℝ) × (K × ℝ)) →ₗ[ℝ] K :=
    (LinearMap.fst ℝ K ℝ).comp (LinearMap.snd ℝ (H × ℝ) (K × ℝ)) -
      (L : H →ₗ[ℝ] K).comp ((LinearMap.fst ℝ H ℝ).comp (LinearMap.fst ℝ (H × ℝ) (K × ℝ)))
  have hψ : ∀ (x : H) (r : ℝ) (y : K) (s : ℝ), ψ ((x, r), (y, s)) = y - L x := fun _ _ _ _ ↦ rfl
  let c : ((H × ℝ) × (K × ℝ)) →L[ℝ] ℝ :=
    -((ContinuousLinearMap.snd ℝ H ℝ).comp (ContinuousLinearMap.fst ℝ (H × ℝ) (K × ℝ)) +
      (ContinuousLinearMap.snd ℝ K ℝ).comp (ContinuousLinearMap.snd ℝ (H × ℝ) (K × ℝ)))
  have hc : ∀ (x : H) (r : ℝ) (y : K) (s : ℝ), c ((x, r), (y, s)) = -(r + s) := fun _ _ _ _ ↦ rfl
  obtain ⟨φ, hφM, hφ⟩ :=
    exists_annihilator_of_le_on_polyhedral_slice (isPolyhedral_prod hfPoly hgPoly)
      (z₀ := ((x₀, (f x₀ : EReal).toReal), (L x₀, (g (L x₀) : EReal).toReal)))
      ⟨mk_toReal_mem_epigraph hx₀f, mk_toReal_mem_epigraph hx₀g⟩ (LinearMap.ker ψ) c (-m) (by
        rintro ⟨⟨x, r⟩, ⟨y, s⟩⟩ ⟨hx, hy⟩ hM
        obtain ⟨hxf, hxr⟩ := mem_effectiveDomain_and_toReal_le_of_mem_epigraph hx
        obtain ⟨hyg, hys⟩ := mem_effectiveDomain_and_toReal_le_of_mem_epigraph hy
        have hyL : y = L x := by
          have h : y - L x₀ - L (x - x₀) = 0 := hM
          rw [map_sub, sub_sub_sub_cancel_right] at h
          exact sub_eq_zero.1 h
        subst hyL
        rw [hc]
        linarith [hm x hxf hyg])
  -- The annihilator depends only on `y - L x`; represent it by a vector of `K`.
  let ℓ : StrongDual ℝ K :=
    φ.comp ((ContinuousLinearMap.inr ℝ (H × ℝ) (K × ℝ)).comp (ContinuousLinearMap.inl ℝ K ℝ))
  refine ⟨-(InnerProductSpace.toDual ℝ K).symm ℓ, fun x hx y hy ↦ ?_⟩
  have h := hφ ((x, (f x : EReal).toReal), (y, (g y : EReal).toReal))
    ⟨mk_toReal_mem_epigraph hx, mk_toReal_mem_epigraph hy⟩
  have hker : φ ((x - x₀, (f x : EReal).toReal - (f x₀ : EReal).toReal),
      (L x - L x₀, (g y : EReal).toReal - (g (L x₀) : EReal).toReal)) = 0 := by
    refine hφM _ ?_
    rw [LinearMap.mem_ker, hψ, map_sub, sub_self]
  have hsplit : ((x, (f x : EReal).toReal), (y, (g y : EReal).toReal)) -
      ((x₀, (f x₀ : EReal).toReal), (L x₀, (g (L x₀) : EReal).toReal)) =
      ((0, 0), (y - L x, 0)) +
        ((x - x₀, (f x : EReal).toReal - (f x₀ : EReal).toReal),
          (L x - L x₀, (g y : EReal).toReal - (g (L x₀) : EReal).toReal)) := by
    simp
  have hℓ : φ ((0, 0), (y - L x, 0)) = ⟪(InnerProductSpace.toDual ℝ K).symm ℓ, y - L x⟫_ℝ :=
    (InnerProductSpace.toDual_symm_apply (𝕜 := ℝ) (x := y - L x) (y := ℓ)).symm
  rw [hsplit, map_add, hker, add_zero, hℓ, hc] at h
  rw [inner_neg_right, real_inner_comm]
  linarith

/-- Helper for Proposition 27.5: for polyhedral `g`, every finite value of `(g ∘ L)^*` is attained
on the fiber of `L^*`. -/
private lemma exists_adjoint_eq_and_conjugate_le_of_polyhedral
    {g : K → Set.Ioi (⊥ : EReal)} (hgPoly : Polyhedral g.asEReal) (L : H →L[ℝ] K)
    (hdom : (Set.range L ∩ effectiveDomain g).Nonempty) {u : H}
    (hu : ((g.asEReal ∘ L)∗) u < ⊤) :
    ∃ v : K, L.adjoint v = u ∧ g.asEReal∗ v ≤ ((g.asEReal ∘ L)∗) u := by
  obtain ⟨_, ⟨x₀, rfl⟩, hx₀⟩ := hdom
  have hproper : IsProper (g.asEReal ∘ L) := ⟨fun x ↦ ne_of_gt (g (L x)).2, x₀, hx₀⟩
  obtain ⟨μ, hμ⟩ : ∃ μ : ℝ, ((g.asEReal ∘ L)∗) u = (μ : EReal) :=
    ⟨(((g.asEReal ∘ L)∗) u).toReal,
      (EReal.coe_toReal (ne_of_lt hu) (conjugate_ne_bot_of_isProper hproper u)).symm⟩
  have hle : ∀ x, L x ∈ effectiveDomain g → ⟪x, u⟫_ℝ - (g (L x) : EReal).toReal ≤ μ := by
    intro x hx
    have h := le_iSup (fun z : H ↦ ((⟪z, u⟫_ℝ : ℝ) : EReal) - (g.asEReal ∘ L) z) x
    rw [← conjugate_apply, hμ, Function.comp_apply, Function.asEReal_apply,
      ← coe_toReal_of_mem_effectiveDomain hx, ← EReal.coe_sub] at h
    exact EReal.coe_le_coe_iff.1 h
  -- Apply the polyhedral certificate to the linear function `x ↦ -⟪x, u⟫`.
  let f : H → Set.Ioi (⊥ : EReal) := fun x ↦ ⟨((-⟪x, u⟫_ℝ : ℝ) : EReal), EReal.bot_lt_coe _⟩
  have hf_dom : ∀ x, x ∈ effectiveDomain f := fun x ↦ EReal.coe_lt_top _
  have hf_val : ∀ x, (f x : EReal).toReal = -⟪x, u⟫_ℝ := fun x ↦ EReal.toReal_coe _
  have hfPoly : Polyhedral f.asEReal := by
    refine ⟨{(-(innerSL ℝ u).comp (ContinuousLinearMap.fst ℝ H ℝ) -
      ContinuousLinearMap.snd ℝ H ℝ, 0)}, ?_⟩
    ext ⟨x, r⟩
    simp only [Finset.mem_singleton, Set.iInter_iInter_eq_left, Set.mem_closedHalfspace_iff]
    change ((-⟪x, u⟫_ℝ : ℝ) : EReal) ≤ (r : EReal) ↔ -⟪u, x⟫_ℝ - r ≤ 0
    rw [EReal.coe_le_coe_iff, real_inner_comm, sub_nonpos]
  obtain ⟨v, hv⟩ :=
    exists_inner_sub_le_of_polyhedral hfPoly hgPoly L (hf_dom x₀) hx₀ (m := -μ) (by
      intro x _ hx
      rw [hf_val]
      linarith [hle x hx])
  simp only [hf_val] at hv
  refine ⟨v, ?_, ?_⟩
  · -- A linear functional bounded above vanishes, which forces `L^* v = u`.
    have hbound : ∀ t : ℝ, t * ‖u - L.adjoint v‖ ^ 2 ≤
        (g (L x₀) : EReal).toReal + μ - ⟪L x₀, v⟫_ℝ := by
      intro t
      have h := hv (t • (u - L.adjoint v)) (hf_dom _) (L x₀) hx₀
      rw [inner_sub_left,
        ← ContinuousLinearMap.adjoint_inner_right L (t • (u - L.adjoint v)) v] at h
      have hnorm : t * ‖u - L.adjoint v‖ ^ 2 =
          ⟪t • (u - L.adjoint v), u⟫_ℝ - ⟪t • (u - L.adjoint v), L.adjoint v⟫_ℝ := by
        rw [← inner_sub_right, real_inner_smul_left, real_inner_self_eq_norm_sq]
      linarith
    by_contra hne
    have hpos : 0 < ‖u - L.adjoint v‖ ^ 2 := by
      have h : 0 < ‖u - L.adjoint v‖ := norm_pos_iff.2 (sub_ne_zero.2 (Ne.symm hne))
      positivity
    have h := hbound (((g (L x₀) : EReal).toReal + μ - ⟪L x₀, v⟫_ℝ + 1) / ‖u - L.adjoint v‖ ^ 2)
    rw [div_mul_cancel₀ _ hpos.ne'] at h
    linarith
  · rw [hμ, conjugate_apply]
    refine iSup_le fun y ↦ ?_
    by_cases hy : y ∈ effectiveDomain g
    · rw [Function.asEReal_apply, ← coe_toReal_of_mem_effectiveDomain hy, ← EReal.coe_sub,
        EReal.coe_le_coe_iff]
      have h := hv 0 (hf_dom 0) y hy
      rw [map_zero, sub_zero, inner_zero_left] at h
      linarith
    · have hytop : (g y : EReal) = ⊤ := not_lt_top_iff.1 hy
      simp [hytop]

/-- Helper for Proposition 27.5: if `K` is finite-dimensional, `g` is polyhedral, and `dom g` meets
the relative interior of `L '' dom f`, then each real lower bound `m` of `f + g ∘ L` is certified by
a vector `v` with `⟪y - L x, v⟫ ≤ f x + g y - m`. -/
private lemma exists_inner_sub_le_of_polyhedral_of_mem_ri
    {f : H → Set.Ioi (⊥ : EReal)} (hf : f ∈ Γ₀(H))
    {g : K → Set.Ioi (⊥ : EReal)} (hg : g ∈ Γ₀(K)) (hgPoly : Polyhedral g.asEReal)
    (L : H →L[ℝ] K) [FiniteDimensional ℝ K] {z₀ : K} (hz₀g : z₀ ∈ effectiveDomain g)
    (hz₀ri : z₀ ∈ ri (L '' effectiveDomain f)) {m : ℝ}
    (hm : ∀ x ∈ effectiveDomain f, L x ∈ effectiveDomain g →
      m ≤ (f x : EReal).toReal + (g (L x) : EReal).toReal) :
    ∃ v : K, ∀ x ∈ effectiveDomain f, ∀ y ∈ effectiveDomain g,
      ⟪y - L x, v⟫_ℝ ≤ (f x : EReal).toReal + (g y : EReal).toReal - m := by
  obtain ⟨hz₀D, hcone⟩ := Set.mem_relativeInterior_iff.1 hz₀ri
  have hLF : Convex ℝ (L '' effectiveDomain f) :=
    hf.2.toReal_convexOn_effectiveDomain.1.linear_image (L : H →ₗ[ℝ] K)
  -- `A = z₀ + U` is the affine hull of `L '' dom f`.
  let U : Submodule ℝ K := Submodule.span ℝ (L '' effectiveDomain f - ({z₀} : Set K))
  have hU_closed : IsClosed (U : Set K) := U.closed_of_finiteDimensional
  have hDU : ∀ x ∈ effectiveDomain f, L x - z₀ ∈ U := fun x hx ↦
    Submodule.subset_span (Set.sub_mem_sub (Set.mem_image_of_mem L hx) (Set.mem_singleton z₀))
  let A : Set K := {y | y - z₀ ∈ U}
  have hz₀A : z₀ ∈ A := by
    change z₀ - z₀ ∈ U
    rw [sub_self]
    exact U.zero_mem
  have hA_closed : IsClosed A := hU_closed.preimage (continuous_id.sub continuous_const)
  have hA_convex : Convex ℝ A := by
    intro y hy z hz a b _ _ hab
    change a • y + b • z - z₀ ∈ U
    have hsplit : a • y + b • z - z₀ = a • (y - z₀) + b • (z - z₀) := by
      have hz₀ : z₀ = a • z₀ + b • z₀ := by rw [← add_smul, hab, one_smul]
      calc
        a • y + b • z - z₀ = a • y + b • z - (a • z₀ + b • z₀) := by rw [← hz₀]
        _ = a • (y - z₀) + b • (z - z₀) := by module
    rw [hsplit]
    exact U.add_mem (U.smul_mem a hy) (U.smul_mem b hz)
  -- Restrict `g` to `A`; the strong relative interior condition then holds.
  let gA : K → Set.Ioi (⊥ : EReal) := g + ι[A]
  have hgA : gA ∈ Γ₀(K) :=
    pointwiseAdd_mem_gammaZero g (ι[A]) hg
      (indicator_mem_gammaZero_of_nonempty_isClosed_convex ⟨z₀, hz₀A⟩ hA_closed hA_convex)
      ⟨z₀, hz₀g, by rwa [effectiveDomain_indicator]⟩
  have hgA_val : ∀ y ∈ A, (gA y : EReal) = (g y : EReal) := by
    intro y hy
    simp [gA, hy]
  have hgA_dom : ∀ y, y ∈ effectiveDomain gA ↔ y ∈ effectiveDomain g ∧ y ∈ A := by
    intro y
    by_cases hy : y ∈ A
    · rw [mem_effectiveDomain_iff, mem_effectiveDomain_iff, hgA_val y hy]
      exact ⟨fun h ↦ ⟨h, hy⟩, fun h ↦ h.1⟩
    · have htop : (gA y : EReal) = ⊤ := by
        simp [gA, hy, EReal.add_top_of_ne_bot (ne_of_gt (g y).2)]
      rw [mem_effectiveDomain_iff, htop]
      exact ⟨fun h ↦ absurd h (lt_irrefl _), fun h ↦ absurd h.2 hy⟩
  have hC_sub : effectiveDomain gA - L '' effectiveDomain f ⊆ (U : Set K) := by
    rintro _ ⟨y, hy, _, ⟨x, hx, rfl⟩, rfl⟩
    have h := U.sub_mem ((hgA_dom y).1 hy).2 (hDU x hx)
    rwa [sub_sub_sub_cancel_right] at h
  have hC_convex : Convex ℝ (effectiveDomain gA - L '' effectiveDomain f) :=
    hgA.2.toReal_convexOn_effectiveDomain.1.sub hLF
  have hsri : (0 : K) ∈ sri (effectiveDomain gA - L '' effectiveDomain f) := by
    rw [Set.mem_strongRelativeInterior_iff]
    refine ⟨⟨z₀, (hgA_dom z₀).2 ⟨hz₀g, hz₀A⟩, z₀, hz₀D, sub_self z₀⟩, ?_⟩
    rw [Set.sub_singleton]
    simp only [sub_zero, Set.image_id']
    apply Set.Subset.antisymm
    · intro w hw
      obtain ⟨r, _, y, hy, rfl⟩ := (ConvexCone.mem_hull_of_convex hC_convex).1 hw
      exact Submodule.le_topologicalClosure _
        (Submodule.smul_mem _ r (Submodule.subset_span hy))
    · intro w hw
      have hwU : w ∈ U :=
        Submodule.topologicalClosure_minimal _ (Submodule.span_le.2 hC_sub) hU_closed hw
      -- `-w` lies in the cone of `L '' dom f - z₀`, so `w` lies in the cone of `z₀ - L '' dom f`.
      have hneg : -w ∈ cone (L '' effectiveDomain f - ({z₀} : Set K)) := by
        rw [hcone]
        exact U.neg_mem hwU
      obtain ⟨r, hr, _, ⟨y, hy, z, hz, rfl⟩, hyz⟩ :=
        (ConvexCone.mem_hull_of_convex (hLF.sub (convex_singleton z₀))).1 hneg
      obtain rfl : z = z₀ := hz
      refine (ConvexCone.mem_hull_of_convex hC_convex).2
        ⟨r, hr, z - y, ⟨z, (hgA_dom z).2 ⟨hz₀g, hz₀A⟩, y, hy, rfl⟩, ?_⟩
      change r • (z - y) = w
      have hyz' : r • (y - z) = -w := hyz
      rw [← neg_sub y z, smul_neg, hyz', neg_neg]
  obtain ⟨v₁, hv₁⟩ :=
    exists_inner_sub_le_of_zero_mem_sri_sub_image_effectiveDomain f hf gA hgA L hsri (m := m) (by
      intro x hx hLx
      rw [hgA_val _ ((hgA_dom _).1 hLx).2]
      exact hm x hx ((hgA_dom _).1 hLx).1)
  have hv₁' : ∀ x ∈ effectiveDomain f, ∀ y ∈ effectiveDomain g, y ∈ A →
      ⟪y - L x, v₁⟫_ℝ ≤ (f x : EReal).toReal + (g y : EReal).toReal - m := by
    intro x hx y hy hyA
    have h := hv₁ x hx y ((hgA_dom y).2 ⟨hy, hyA⟩)
    rwa [hgA_val y hyA] at h
  -- Let `μ` be the best constant for `g` alone on `A`, and remove the restriction to `A`.
  obtain ⟨x₁, hx₁, _⟩ := hz₀D
  let T : Set ℝ := {t | ∃ y ∈ effectiveDomain g, y ∈ A ∧ t = ⟪y, v₁⟫_ℝ - (g y : EReal).toReal}
  have hT_le : ∀ x ∈ effectiveDomain f, ∀ t ∈ T, t ≤ (f x : EReal).toReal + ⟪L x, v₁⟫_ℝ - m := by
    rintro x hx _ ⟨y, hy, hyA, rfl⟩
    have h := hv₁' x hx y hy hyA
    rw [inner_sub_left] at h
    linarith
  have hT_ne : T.Nonempty := ⟨_, z₀, hz₀g, hz₀A, rfl⟩
  have hμ_ge : ∀ y ∈ effectiveDomain g, y ∈ A → ⟪y, v₁⟫_ℝ - (g y : EReal).toReal ≤ sSup T :=
    fun y hy hyA ↦ le_csSup ⟨_, fun t ht ↦ hT_le x₁ hx₁ t ht⟩ ⟨y, hy, hyA, rfl⟩
  have hμ_le : ∀ x ∈ effectiveDomain f, sSup T ≤ (f x : EReal).toReal + ⟪L x, v₁⟫_ℝ - m :=
    fun x hx ↦ csSup_le hT_ne (hT_le x hx)
  let c : (K × ℝ) →L[ℝ] ℝ :=
    (innerSL ℝ v₁).comp (ContinuousLinearMap.fst ℝ K ℝ) - ContinuousLinearMap.snd ℝ K ℝ
  have hc : ∀ (y : K) (s : ℝ), c (y, s) = ⟪v₁, y⟫_ℝ - s := fun _ _ ↦ rfl
  obtain ⟨φ, hφM, hφ⟩ :=
    exists_annihilator_of_le_on_polyhedral_slice hgPoly (z₀ := (z₀, (g z₀ : EReal).toReal))
      (mk_toReal_mem_epigraph hz₀g) (U.comap (LinearMap.fst ℝ K ℝ)) c (sSup T) (by
        rintro ⟨y, s⟩ hy hM
        obtain ⟨hyg, hys⟩ := mem_effectiveDomain_and_toReal_le_of_mem_epigraph hy
        have h := hμ_ge y hyg hM
        rw [hc, real_inner_comm]
        linarith)
  let ℓ : StrongDual ℝ K := φ.comp (ContinuousLinearMap.inl ℝ K ℝ)
  have hℓ : ∀ y : K, ⟪(InnerProductSpace.toDual ℝ K).symm ℓ, y⟫_ℝ = φ (y, 0) := fun y ↦
    InnerProductSpace.toDual_symm_apply (𝕜 := ℝ) (x := y) (y := ℓ)
  have hℓU : ∀ w ∈ U, ⟪(InnerProductSpace.toDual ℝ K).symm ℓ, w⟫_ℝ = 0 := fun w hw ↦ by
    rw [hℓ]
    exact hφM _ hw
  refine ⟨v₁ - (InnerProductSpace.toDual ℝ K).symm ℓ, fun x hx y hy ↦ ?_⟩
  have h := hφ (y, (g y : EReal).toReal) (mk_toReal_mem_epigraph hy)
  have hsplit : (y, (g y : EReal).toReal) - (z₀, (g z₀ : EReal).toReal) =
      (y - z₀, 0) + (0, (g y : EReal).toReal - (g z₀ : EReal).toReal) := by
    simp
  have hvert : φ (0, (g y : EReal).toReal - (g z₀ : EReal).toReal) = 0 :=
    hφM _ (U.zero_mem)
  rw [hsplit, map_add, hvert, add_zero, ← hℓ, hc] at h
  -- The correction vector is orthogonal to `L x - z₀ ∈ U`.
  have horth : ⟪(InnerProductSpace.toDual ℝ K).symm ℓ, y - L x⟫_ℝ =
      ⟪(InnerProductSpace.toDual ℝ K).symm ℓ, y - z₀⟫_ℝ := by
    have h₀ := hℓU _ (hDU x hx)
    rw [← sub_sub_sub_cancel_right y (L x) z₀, inner_sub_right, h₀, sub_zero]
  rw [inner_sub_right, real_inner_comm ((InnerProductSpace.toDual ℝ K).symm ℓ) (y - L x), horth,
    inner_sub_left, real_inner_comm v₁ y]
  linarith [hμ_le x hx]

/-- Helper for Proposition 27.5: in a finite-dimensional space, a common point of `ri C` and `ri D`
gives the strong relative interior condition `0 ∈ sri (C - D)`. -/
private lemma zero_mem_sri_sub_of_ri_inter_nonempty
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    {C D : Set E} (hC : Convex ℝ C) (hD : Convex ℝ D) (h : (ri C ∩ ri D).Nonempty) :
    (0 : E) ∈ sri (C - D) := by
  obtain ⟨z, hzC, hzD⟩ := h
  obtain ⟨hzC, hconeC⟩ := Set.mem_relativeInterior_iff.1 hzC
  obtain ⟨hzD, hconeD⟩ := Set.mem_relativeInterior_iff.1 hzD
  rw [Set.mem_strongRelativeInterior_iff]
  refine ⟨⟨z, hzC, z, hzD, sub_self z⟩, ?_⟩
  rw [Set.sub_singleton]
  simp only [sub_zero, Set.image_id']
  apply Set.Subset.antisymm
  · intro w hw
    obtain ⟨r, _, y, hy, rfl⟩ := (ConvexCone.mem_hull_of_convex (hC.sub hD)).1 hw
    exact Submodule.le_topologicalClosure _ (Submodule.smul_mem _ r (Submodule.subset_span hy))
  · -- The span is `span (C - z) ⊔ span (D - z)`, and both parts lie in the cone of `C - D`.
    let U : Submodule ℝ E :=
      Submodule.span ℝ (C - ({z} : Set E)) ⊔ Submodule.span ℝ (D - ({z} : Set E))
    have hsub : C - D ⊆ (U : Set E) := by
      rintro _ ⟨c, hc, d, hd, rfl⟩
      have hc' : c - z ∈ U := Submodule.mem_sup_left
        (Submodule.subset_span (Set.sub_mem_sub hc (Set.mem_singleton z)))
      have hd' : d - z ∈ U := Submodule.mem_sup_right
        (Submodule.subset_span (Set.sub_mem_sub hd (Set.mem_singleton z)))
      have hcd := U.sub_mem hc' hd'
      rwa [sub_sub_sub_cancel_right] at hcd
    intro w hw
    have hwU : w ∈ U :=
      Submodule.topologicalClosure_minimal _ (Submodule.span_le.2 hsub)
        U.closed_of_finiteDimensional hw
    obtain ⟨a, ha, b, hb, rfl⟩ := Submodule.mem_sup.1 hwU
    have ha' : a ∈ cone (C - ({z} : Set E)) := by
      rw [hconeC]
      exact ha
    have hb' : -b ∈ cone (D - ({z} : Set E)) := by
      rw [hconeD]
      exact Submodule.neg_mem _ hb
    obtain ⟨r, hr, _, ⟨c, hc, z₁, hz₁, rfl⟩, hac⟩ :=
      (ConvexCone.mem_hull_of_convex (hC.sub (convex_singleton z))).1 ha'
    obtain ⟨s, hs, _, ⟨d, hd, z₂, hz₂, rfl⟩, hbd⟩ :=
      (ConvexCone.mem_hull_of_convex (hD.sub (convex_singleton z))).1 hb'
    obtain rfl : z₁ = z := hz₁
    obtain rfl : z₂ = z₁ := hz₂
    have hac' : r • (c - z₂) = a := hac
    have hbd' : s • (z₂ - d) = b := by
      have hbd'' : s • (d - z₂) = -b := hbd
      rw [← neg_sub d z₂, smul_neg, hbd'', neg_neg]
    rw [← hac', ← hbd']
    exact ConvexCone.add_mem _
      (ConvexCone.smul_mem _ hr (ConvexCone.subset_hull (Set.sub_mem_sub hc hzD)))
      (ConvexCone.smul_mem _ hs (ConvexCone.subset_hull (Set.sub_mem_sub hzC hd)))

end PolyhedralCertificate

section CompositeOptimality

variable {H : Type u} {K : Type v}
variable [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
variable [NormedAddCommGroup K] [InnerProductSpace ℝ K] [CompleteSpace K]

/-- Proposition 27.5 (1): every zero of `∂ f + L^* ∘ (∂ g) ∘ L`, realized as
`(∂ f) + adjointImageSubdifferential L g`, is a minimizer of the composite primal objective
`x ↦ f x + g (L x)`. -/
theorem zeros_subdifferential_sum_subset_argmin_compositePrimalObjective
    {f : H → Set.Ioi (⊥ : EReal)}
    {g : K → Set.Ioi (⊥ : EReal)}
    (L : H →L[ℝ] K) :
    ((∂ f) + adjointImageSubdifferential L g).zeros ⊆
      Argmin (compositePrimalObjective f g L) := by
  intro x hx
  have hxzero : x ∈ (∂ (f + g ∘ L)).zeros := by
    rw [SetValuedOperator.mem_zeros_iff] at hx ⊢
    exact subdifferential_add_adjoint_image_subset_subdifferential_add_comp f g L x hx
  have hxarg : x ∈ Argmin ((f + g ∘ L).asEReal) := by
    simpa [argmin_eq_zeros_subdifferential] using hxzero
  have hfun : (f + g ∘ L).asEReal = compositePrimalObjective f g L := rfl
  rw [← hfun]
  exact hxarg

/-- Helper for Proposition 27.5: swapping `f` and `g` for the conjugate problem rewrites the
composite primal objective into the composite dual objective. -/
lemma compositeDualObjective_eq_swapped_conjugate_compositePrimalObjective
    {f : H → Set.Ioi (⊥ : EReal)} (hf : f ∈ Γ₀(H))
    {g : K → Set.Ioi (⊥ : EReal)} (hg : g ∈ Γ₀(K))
    (L : H →L[ℝ] K) :
    compositePrimalObjective (g∗[hg]) (f∗[hf]) (-L.adjoint) = compositeDualObjective f g L := by
  -- Evaluate both owner objectives at a dual point and rewrite the packaged conjugates.
  funext v
  simp [compositePrimalObjective_apply, compositeDualObjective_apply, add_comm]

/-- Proposition 27.5 (2): every zero of `-L ∘ (∂ f^*) ∘ (-L^*) + ∂ g^*`, realized as
`(∂ (g∗[hg])) + adjointImageSubdifferential (-L.adjoint) (f∗[hf])`, is a minimizer of the
composite dual objective `v ↦ f^*(-L^* v) + g^*(v)`. -/
theorem zeros_conjugate_subdifferential_sum_subset_argmin_compositeDualObjective
    {f : H → Set.Ioi (⊥ : EReal)} (hf : f ∈ Γ₀(H))
    {g : K → Set.Ioi (⊥ : EReal)} (hg : g ∈ Γ₀(K))
    (L : H →L[ℝ] K) :
    ((∂ (g∗[hg])) + adjointImageSubdifferential (-L.adjoint) (f∗[hf])).zeros ⊆
      Argmin (compositeDualObjective f g L) := by
  -- Reuse the primal inclusion on the conjugate-swapped problem and then normalize the objective.
  simpa [compositeDualObjective_eq_swapped_conjugate_compositePrimalObjective (hf := hf)
    (hg := hg) (L := L)] using
    (zeros_subdifferential_sum_subset_argmin_compositePrimalObjective
      (f := g∗[hg]) (g := f∗[hf]) (-L.adjoint))

/-- The four textbook regularity alternatives used to identify the minimizers of
`compositePrimalObjective f g L` with the zeros of `∂ f + L^* ∘ (∂ g) ∘ L`. -/
inductive CompositePrimalObjectiveRegularity
    (f : H → Set.Ioi (⊥ : EReal))
    (g : K → Set.Ioi (⊥ : EReal))
    (L : H →L[ℝ] K) : Prop where
  | zero_mem_sri
      (hsri : (0 : K) ∈ sri (effectiveDomain g - L '' effectiveDomain f)) :
      CompositePrimalObjectiveRegularity f g L
  | finiteDimensional_ri
      (hfin : FiniteDimensional ℝ K)
      (hri : (ri (effectiveDomain g) ∩ ri (L '' effectiveDomain f)).Nonempty) :
      CompositePrimalObjectiveRegularity f g L
  | polyhedral_finiteDimensional_ri
      (hfin : FiniteDimensional ℝ K)
      (hpoly : Polyhedral g.asEReal)
      (hri : (effectiveDomain g ∩ ri (L '' effectiveDomain f)).Nonempty) :
      CompositePrimalObjectiveRegularity f g L
  | polyhedral_finiteDimensional
      (hfinH : FiniteDimensional ℝ H)
      (hfinK : FiniteDimensional ℝ K)
      (hpolyf : Polyhedral f.asEReal)
      (hpolyg : Polyhedral g.asEReal)
      (hnonempty : (effectiveDomain g ∩ L '' effectiveDomain f).Nonempty) :
      CompositePrimalObjectiveRegularity f g L

private theorem CompositePrimalObjectiveRegularity.toSriOrPolyhedralRegularity
    {f : H → Set.Ioi (⊥ : EReal)} (hf : f ∈ Γ₀(H))
    {g : K → Set.Ioi (⊥ : EReal)} (hg : g ∈ Γ₀(K))
    {L : H →L[ℝ] K}
    (hregular : CompositePrimalObjectiveRegularity f g L) :
    (0 : K) ∈ sri (effectiveDomain g - L '' effectiveDomain f) ∨
      (FiniteDimensional ℝ K ∧ Polyhedral g.asEReal ∧
        (effectiveDomain g ∩ ri (L '' effectiveDomain f)).Nonempty) ∨
      (FiniteDimensional ℝ K ∧ Polyhedral g.asEReal ∧
        FiniteDimensional ℝ H ∧ Polyhedral f.asEReal ∧
        (effectiveDomain g ∩ L '' effectiveDomain f).Nonempty) := by
  cases hregular with
  | zero_mem_sri hsri =>
      exact Or.inl hsri
  | finiteDimensional_ri hfin hri =>
      exact
        Or.inl <|
          zero_mem_sri_sub_of_ri_inter_nonempty hg.2.toReal_convexOn_effectiveDomain.1
            (hf.2.toReal_convexOn_effectiveDomain.1.linear_image (L : H →ₗ[ℝ] K)) hri
  | polyhedral_finiteDimensional_ri hfin hpoly hri =>
      exact Or.inr <| Or.inl ⟨hfin, hpoly, hri⟩
  | polyhedral_finiteDimensional hfinH hfinK hpolyf hpolyg hnonempty =>
      exact Or.inr <| Or.inr <| ⟨hfinK, hpolyg, hfinH, hpolyf, hnonempty⟩

/-- Every Chapter 27 regularity case supplies a point in
`L (effectiveDomain f) ∩ effectiveDomain g`. -/
theorem CompositePrimalObjectiveRegularity.image_inter_effectiveDomain_nonempty
    {f : H → Set.Ioi (⊥ : EReal)} (hf : f ∈ Γ₀(H))
    {g : K → Set.Ioi (⊥ : EReal)} (hg : g ∈ Γ₀(K))
    {L : H →L[ℝ] K}
    (hregular : CompositePrimalObjectiveRegularity f g L) :
    (L '' effectiveDomain f ∩ effectiveDomain g).Nonempty := by
  rcases hregular.toSriOrPolyhedralRegularity hf hg with hsri | hpoly | hpoly
  · rcases Set.mem_strongRelativeInterior_iff.mp hsri with ⟨hzero, _⟩
    rcases Set.mem_sub.mp hzero with ⟨y, hy, z, hz, hyz⟩
    rcases hz with ⟨x, hx, rfl⟩
    refine ⟨L x, ⟨x, hx, rfl⟩, ?_⟩
    simpa [sub_eq_zero.mp hyz] using hy
  · rcases hpoly with ⟨_, _, ⟨y, hy, hyri⟩⟩
    exact ⟨y, (Set.mem_relativeInterior_iff.mp hyri).1, hy⟩
  · rcases hpoly with ⟨_, _, _, _, ⟨y, hy, hyImage⟩⟩
    exact ⟨y, hyImage, hy⟩

/-- Helper for Proposition 27.5: the same chapter regularity cases also give the range-based
intersection `Set.range L ∩ effectiveDomain g ≠ ∅` used by the Chapter 13/15 exactness owners. -/
theorem CompositePrimalObjectiveRegularity.range_inter_effectiveDomain_nonempty
    {f : H → Set.Ioi (⊥ : EReal)} (hf : f ∈ Γ₀(H))
    {g : K → Set.Ioi (⊥ : EReal)} (hg : g ∈ Γ₀(K))
    {L : H →L[ℝ] K}
    (hregular : CompositePrimalObjectiveRegularity f g L) :
    (Set.range L ∩ effectiveDomain g).Nonempty := by
  -- First reuse the stronger image-based witness already extracted from the regularity split.
  rcases CompositePrimalObjectiveRegularity.image_inter_effectiveDomain_nonempty
      (hf := hf) (hg := hg) hregular with ⟨y, hyImage, hyg⟩
  rcases hyImage with ⟨x, _, rfl⟩
  -- Then forget the domain witness and package the same point as a range witness for `L`.
  exact ⟨L x, ⟨x, rfl⟩, hyg⟩

/-- Helper for Proposition 27.5: once the pointwise dual minimizer for `(f, g ∘ L)` is known and
the Chapter 13 composition-conjugation bridge is fixed, exactness of the adjoint infimal
postcomposition lifts that minimizing point to the composite dual problem. -/
theorem exists_mem_argmin_compositeDualObjective_of_mem_argmin_pointwiseDualObjective_and_exact_postcomposition_local
    {f : H → Set.Ioi (⊥ : EReal)}
    {g : K → Set.Ioi (⊥ : EReal)} (hg : g ∈ Γ₀(K))
    (L : H →L[ℝ] K)
    (hcompconj : (g.asEReal ∘ L)∗ = L.adjoint ▷ g.asEReal∗)
    (hexact : infimalPostcomposition.Exact L.adjoint (g∗[hg]))
    {u : H}
    (huDom : u ∈ dom ((g.asEReal ∘ L)∗))
    (huArg :
      u ∈ Argmin (fun z : H ↦ f.asEReal∗ (-z) + ((g.asEReal ∘ L)∗ z)))
    (hvalue :
      compositePrimalOptimalValue f g L =
        -(f.asEReal∗ (-u) + ((g.asEReal ∘ L)∗ u))) :
    ∃ v ∈ Argmin (compositeDualObjective f g L),
      compositePrimalOptimalValue f g L = -(compositeDualObjective f g L v) := by
  let pointwiseDualObjective : H → EReal :=
    fun z ↦ f.asEReal∗ (-z) + ((g.asEReal ∘ L)∗ z)
  have huDom' : u ∈ dom (L.adjoint ▷ g.asEReal∗) := by
    -- Rewrite the composite conjugate once so the exactness hypothesis applies to the same owner.
    simpa [hcompconj] using huDom
  have huExact : infimalPostcomposition.ExactAt L.adjoint (g∗[hg]) u := hexact huDom'
  rcases (infimalPostcomposition.exactAt_iff_exists_eq L.adjoint (g∗[hg]) u).1 huExact with
    ⟨_, v, hLv, hvExact⟩
  have hvPost :
      ((g.asEReal ∘ L)∗ u) = g.asEReal∗ v := by
    -- Exactness identifies the composite conjugate value with the chosen dual fiber value.
    calc
      ((g.asEReal ∘ L)∗ u) = (L.adjoint ▷ g.asEReal∗) u := by
        rw [hcompconj]
      _ = g.asEReal∗ v := by
        simpa [gammaZeroConjugate_apply] using hvExact
  have hvPointwise :
      pointwiseDualObjective u = compositeDualObjective f g L v := by
    -- The exact postcomposition witness turns the pointwise objective into the composite dual one.
    calc
      pointwiseDualObjective u = f.asEReal∗ (-u) + ((g.asEReal ∘ L)∗ u) := rfl
      _ = f.asEReal∗ (-(L.adjoint v)) + g.asEReal∗ v := by rw [hLv, hvPost]
      _ = compositeDualObjective f g L v := by
        rw [compositeDualObjective_apply]
  have hvArg : v ∈ Argmin (compositeDualObjective f g L) := by
    rw [mem_argmin_iff, isMinOn_univ_iff]
    intro w
    have hwFiber :
        (L.adjoint ▷ g.asEReal∗) (L.adjoint w) ≤ g.asEReal∗ w := by
      -- The comparison point `w` belongs to the adjoint fiber over `L.adjoint w`.
      change
        sInf (g.asEReal∗ '' ((L.adjoint) ⁻¹' ({L.adjoint w} : Set H))) ≤ g.asEReal∗ w
      exact sInf_le ⟨w, by simp, rfl⟩
    have hwPost :
        ((g.asEReal ∘ L)∗ (L.adjoint w)) ≤ g.asEReal∗ w := by
      -- Push the fiber inequality back through the composition-conjugation identity.
      rw [hcompconj]
      exact hwFiber
    have huMin : ∀ z : H, pointwiseDualObjective u ≤ pointwiseDualObjective z := by
      exact isMinOn_univ_iff.mp ((mem_argmin_iff).1 huArg)
    have huw :
        pointwiseDualObjective u ≤ pointwiseDualObjective (L.adjoint w) :=
      huMin (L.adjoint w)
    calc
      compositeDualObjective f g L v = pointwiseDualObjective u := hvPointwise.symm
      _ ≤ pointwiseDualObjective (L.adjoint w) := huw
      _ = f.asEReal∗ (-(L.adjoint w)) + ((g.asEReal ∘ L)∗ (L.adjoint w)) := rfl
      _ ≤ f.asEReal∗ (-(L.adjoint w)) + g.asEReal∗ w := by
        simpa [add_comm, add_left_comm, add_assoc] using
          add_le_add_left hwPost (f.asEReal∗ (-(L.adjoint w)))
      _ = compositeDualObjective f g L w := by
        rw [compositeDualObjective_apply]
  refine ⟨v, hvArg, ?_⟩
  -- Replace the minimizing pointwise value by the attained composite dual value.
  calc
    compositePrimalOptimalValue f g L =
        -(f.asEReal∗ (-u) + ((g.asEReal ∘ L)∗ u)) := hvalue
    _ = -(compositeDualObjective f g L v) := by rw [← hvPointwise]

/-- Helper for Proposition 27.5: for polyhedral `g`, the range-domain hypothesis identifies the
conjugate of `g ∘ L` with the adjoint infimal postcomposition `L.adjoint ▷ g∗`. Polyhedrality cannot
be dropped: for `g (x, y) = exp (-√(x * y))` on the nonnegative quadrant and `L t = (t, 0)`, the two
sides differ at `0`. -/
lemma conjugate_comp_eq_adjointInfimalPostcomposition_of_range_inter_effectiveDomain_nonempty_local
    {g : K → Set.Ioi (⊥ : EReal)} (hgPoly : Polyhedral g.asEReal)
    (L : H →L[ℝ] K)
    (hdom : (Set.range L ∩ effectiveDomain g).Nonempty) :
    (g.asEReal ∘ L)∗ = L.adjoint ▷ g.asEReal∗ := by
  funext u
  apply le_antisymm
  · -- Every fiber point gives an upper bound.
    refine le_sInf ?_
    rintro _ ⟨v, hv, rfl⟩
    have hv' : L.adjoint v = u := hv
    rw [conjugate_apply]
    refine iSup_le fun x ↦ ?_
    rw [← hv', ContinuousLinearMap.adjoint_inner_right]
    exact le_iSup (fun y : K ↦ ((⟪y, v⟫_ℝ : ℝ) : EReal) - g.asEReal y) (L x)
  · -- Conversely, a finite value is attained on the fiber.
    rcases eq_or_ne (((g.asEReal ∘ L)∗) u) ⊤ with htop | htop
    · rw [htop]
      exact le_top
    · obtain ⟨v, hv, hle⟩ :=
        exists_adjoint_eq_and_conjugate_le_of_polyhedral hgPoly L hdom (lt_top_iff_ne_top.2 htop)
      refine le_trans (sInf_le ?_) hle
      exact ⟨v, hv, rfl⟩

/-- Helper for Proposition 27.5: a minimizing dual point evaluates the composite dual objective
at the canonical dual optimal value. -/
lemma compositeDualObjective_eq_compositeDualOptimalValue_of_mem_argmin
    {f : H → Set.Ioi (⊥ : EReal)}
    {g : K → Set.Ioi (⊥ : EReal)}
    {L : H →L[ℝ] K}
    {v : K}
    (hvArg : v ∈ Argmin (compositeDualObjective f g L)) :
    compositeDualObjective f g L v = compositeDualOptimalValue f g L := by
  -- `Argmin` rewrites the attained dual value to the owner infimum by definition.
  simpa [compositeDualOptimalValue_def] using (mem_argmin_iff_eq_sInf.mp hvArg)

/-- Helper for Proposition 27.5: the source polyhedral regularity split should force exactness of
the adjoint infimal postcomposition attached to `g`. -/
lemma exact_adjointInfimalPostcomposition_of_polyhedralRegularity_local
    {f : H → Set.Ioi (⊥ : EReal)}
    {g : K → Set.Ioi (⊥ : EReal)} (hg : g ∈ Γ₀(K))
    (L : H →L[ℝ] K)
    [FiniteDimensional ℝ K] (hgPoly : Polyhedral g.asEReal)
    (hregular :
      (effectiveDomain g ∩ ri (L '' effectiveDomain f)).Nonempty ∨
        (FiniteDimensional ℝ H ∧ Polyhedral f.asEReal ∧
          (effectiveDomain g ∩ L '' effectiveDomain f).Nonempty)) :
    infimalPostcomposition.Exact L.adjoint (g∗[hg]) := by
  have hdom : (Set.range L ∩ effectiveDomain g).Nonempty := by
    rcases hregular with ⟨y, hyg, hy⟩ | ⟨_, _, y, hyg, hy⟩
    · obtain ⟨x, _, rfl⟩ := (Set.mem_relativeInterior_iff.1 hy).1
      exact ⟨L x, ⟨x, rfl⟩, hyg⟩
    · obtain ⟨x, _, rfl⟩ := hy
      exact ⟨L x, ⟨x, rfl⟩, hyg⟩
  have hcomp :=
    conjugate_comp_eq_adjointInfimalPostcomposition_of_range_inter_effectiveDomain_nonempty_local
      hgPoly L hdom
  intro u hu
  -- A finite value of `L^* ▷ g^*` is a finite value of `(g ∘ L)^*`, hence attained on the fiber.
  have hval : ((g.asEReal ∘ L)∗) u = (L.adjoint ▷ g.asEReal∗) u := by rw [hcomp]
  obtain ⟨v, hv, hle⟩ :=
    exists_adjoint_eq_and_conjugate_le_of_polyhedral hgPoly L hdom (hval.trans_lt hu)
  exact
    (infimalPostcomposition.exactAt_iff_exists_eq L.adjoint (g∗[hg]) u).2
      ⟨hu, v, hv, le_antisymm (sInf_le ⟨v, hv, rfl⟩) (hle.trans_eq hval)⟩

/-- Helper for Proposition 27.5: the source polyhedral regularity split should first attain the
ordinary dual problem for the pair `(f, g ∘ L)`. -/
lemma exists_mem_argmin_pointwiseDualObjective_eq_neg_compositePrimalOptimalValue_of_polyhedralRegularity_local
    {f : H → Set.Ioi (⊥ : EReal)} (hf : f ∈ Γ₀(H))
    {g : K → Set.Ioi (⊥ : EReal)} (hg : g ∈ Γ₀(K))
    (L : H →L[ℝ] K)
    [FiniteDimensional ℝ K] (hgPoly : Polyhedral g.asEReal)
    (hregular :
      (effectiveDomain g ∩ ri (L '' effectiveDomain f)).Nonempty ∨
        (FiniteDimensional ℝ H ∧ Polyhedral f.asEReal ∧
          (effectiveDomain g ∩ L '' effectiveDomain f).Nonempty)) :
    ∃ u, u ∈ dom ((g.asEReal ∘ L)∗) ∧
      u ∈ Argmin (fun z : H ↦ f.asEReal∗ (-z) + ((g.asEReal ∘ L)∗ z)) ∧
        compositePrimalOptimalValue f g L =
          -(f.asEReal∗ (-u) + ((g.asEReal ∘ L)∗ u)) := by
  obtain ⟨x₀, hx₀f, hx₀g⟩ : ∃ x₀ ∈ effectiveDomain f, L x₀ ∈ effectiveDomain g := by
    rcases hregular with ⟨y, hyg, hy⟩ | ⟨_, _, y, hyg, hy⟩
    · obtain ⟨x, hx, rfl⟩ := (Set.mem_relativeInterior_iff.1 hy).1
      exact ⟨x, hx, hyg⟩
    · obtain ⟨x, hx, rfl⟩ := hy
      exact ⟨x, hx, hyg⟩
  have hf_proper : IsProper f.asEReal := isProper_of_mem_gammaZero hf
  -- Solve the dual of the same-space pair `(f, g ∘ L)`; its certificates are `L^* v`.
  obtain ⟨u, hu, hvalue⟩ :=
    exists_mem_argmin_compositeDual_eq_neg_primalOptimalValue_of_inner_sub_le f (g ∘ L)
      (ContinuousLinearMap.id ℝ H) hx₀f hx₀g (by
        intro m hm
        obtain ⟨v, hv⟩ : ∃ v : K, ∀ x ∈ effectiveDomain f, ∀ y ∈ effectiveDomain g,
            ⟪y - L x, v⟫_ℝ ≤ (f x : EReal).toReal + (g y : EReal).toReal - m := by
          rcases hregular with ⟨z₀, hz₀g, hz₀ri⟩ | ⟨_, hfPoly, _⟩
          · exact exists_inner_sub_le_of_polyhedral_of_mem_ri hf hg hgPoly L hz₀g hz₀ri hm
          · exact exists_inner_sub_le_of_polyhedral hfPoly hgPoly L hx₀f hx₀g hm
        refine ⟨L.adjoint v, fun x hx y hy ↦ ?_⟩
        rw [ContinuousLinearMap.adjoint_inner_right, map_sub]
        exact hv x hx (L y) hy)
  have hadj : (ContinuousLinearMap.id ℝ H).adjoint = ContinuousLinearMap.id ℝ H := by
    ext x
    refine ext_inner_right ℝ fun y ↦ ?_
    rw [ContinuousLinearMap.adjoint_inner_left]
    rfl
  rw [hadj] at hu hvalue
  have hvalue' : compositePrimalOptimalValue f g L =
      -(f.asEReal∗ (-u) + ((g.asEReal ∘ L)∗ u)) := hvalue
  have hu' : ∀ z : H, f.asEReal∗ (-u) + ((g.asEReal ∘ L)∗ u) ≤
      f.asEReal∗ (-z) + ((g.asEReal ∘ L)∗ z) := isMinOn_univ_iff.1 (mem_argmin_iff.1 hu)
  by_cases hdom : ((g.asEReal ∘ L)∗) u < ⊤
  · exact ⟨u, hdom, hu, hvalue'⟩
  · -- Then every dual value is `⊤`, so any point of `dom (g ∘ L)^*` works.
    have htop : f.asEReal∗ (-u) + ((g.asEReal ∘ L)∗ u) = ⊤ := by
      rw [not_lt_top_iff.1 hdom]
      exact EReal.add_top_of_ne_bot (conjugate_ne_bot_of_isProper hf_proper _)
    have hall : ∀ z : H, f.asEReal∗ (-z) + ((g.asEReal ∘ L)∗ z) = ⊤ := fun z ↦
      top_le_iff.1 (htop ▸ hu' z)
    obtain ⟨v₀, hv₀⟩ := (conjugate_mem_gammaZero_and_biconjugate_eq hg).1.2.nonempty
    refine ⟨L.adjoint v₀, ?_, ?_, ?_⟩
    · refine lt_of_le_of_lt ?_ (show g.asEReal∗ v₀ < ⊤ from hv₀)
      rw [conjugate_apply]
      refine iSup_le fun x ↦ ?_
      rw [ContinuousLinearMap.adjoint_inner_right]
      exact le_iSup (fun y : K ↦ ((⟪y, v₀⟫_ℝ : ℝ) : EReal) - g.asEReal y) (L x)
    · refine mem_argmin_iff.2 (isMinOn_univ_iff.2 fun z ↦ ?_)
      rw [hall z]
      exact le_top
    · rw [hvalue', htop, hall]

/-- Helper for Proposition 27.5: the polyhedral regularity alternatives yield a dual minimizer
with the strong-duality identity needed by Theorem 19.1. -/
lemma exists_mem_argmin_compositeDualObjective_and_strongDuality_of_polyhedralRegularity
    {f : H → Set.Ioi (⊥ : EReal)} (hf : f ∈ Γ₀(H))
    {g : K → Set.Ioi (⊥ : EReal)} (hg : g ∈ Γ₀(K))
    {L : H →L[ℝ] K}
    (hregular :
      (FiniteDimensional ℝ K ∧ Polyhedral g.asEReal ∧
        (effectiveDomain g ∩ ri (L '' effectiveDomain f)).Nonempty) ∨
      (FiniteDimensional ℝ K ∧ Polyhedral g.asEReal ∧
        FiniteDimensional ℝ H ∧ Polyhedral f.asEReal ∧
        (effectiveDomain g ∩ L '' effectiveDomain f).Nonempty)) :
    ∃ v ∈ Argmin (compositeDualObjective f g L),
      compositePrimalOptimalValue f g L = -compositeDualOptimalValue f g L := by
  -- Combine the ordinary dual solution for `(f, g ∘ L)` with the conjugate formula for `g ∘ L`
  -- and the exactness of `L^* ▷ g^*`.
  rcases hregular with hri | hpoly
  · rcases hri with ⟨hfinK, hgPoly, hnonempty⟩
    letI : FiniteDimensional ℝ K := hfinK
    have hchapterRegularity : CompositePrimalObjectiveRegularity f g L :=
      .polyhedral_finiteDimensional_ri hfinK hgPoly hnonempty
    have hrange :
        (Set.range L ∩ effectiveDomain g).Nonempty :=
      CompositePrimalObjectiveRegularity.range_inter_effectiveDomain_nonempty
        (hf := hf) (hg := hg) hchapterRegularity
    have hcompconj :
        (g.asEReal ∘ L)∗ = L.adjoint ▷ g.asEReal∗ :=
      conjugate_comp_eq_adjointInfimalPostcomposition_of_range_inter_effectiveDomain_nonempty_local
        (hgPoly := hgPoly) (L := L) hrange
    have hexact :
        infimalPostcomposition.Exact L.adjoint (g∗[hg]) :=
      exact_adjointInfimalPostcomposition_of_polyhedralRegularity_local
        (hg := hg) (L := L) (hgPoly := hgPoly) (hregular := Or.inl hnonempty)
    obtain ⟨u, huDom, huArg, huValue⟩ :=
      exists_mem_argmin_pointwiseDualObjective_eq_neg_compositePrimalOptimalValue_of_polyhedralRegularity_local
        (hf := hf) (hg := hg) (L := L) (hgPoly := hgPoly) (hregular := Or.inl hnonempty)
    obtain ⟨v, hvArg, hvValue⟩ :=
      exists_mem_argmin_compositeDualObjective_of_mem_argmin_pointwiseDualObjective_and_exact_postcomposition_local
        (hg := hg) (L := L) hcompconj hexact huDom huArg huValue
    have hvOptimal :
        compositeDualObjective f g L v = compositeDualOptimalValue f g L := by
      -- The minimizing dual point rewrites its attained value to the owner dual optimum.
      exact compositeDualObjective_eq_compositeDualOptimalValue_of_mem_argmin hvArg
    refine ⟨v, hvArg, ?_⟩
    calc
      compositePrimalOptimalValue f g L = -(compositeDualObjective f g L v) := hvValue
      _ = -compositeDualOptimalValue f g L := by rw [hvOptimal]
  · rcases hpoly with ⟨hfinK, hgPoly, hfinH, hfPoly, hnonempty⟩
    letI : FiniteDimensional ℝ K := hfinK
    letI : FiniteDimensional ℝ H := hfinH
    have hchapterRegularity : CompositePrimalObjectiveRegularity f g L :=
      .polyhedral_finiteDimensional hfinH hfinK hfPoly hgPoly hnonempty
    have hrange :
        (Set.range L ∩ effectiveDomain g).Nonempty :=
      CompositePrimalObjectiveRegularity.range_inter_effectiveDomain_nonempty
        (hf := hf) (hg := hg) hchapterRegularity
    have hcompconj :
        (g.asEReal ∘ L)∗ = L.adjoint ▷ g.asEReal∗ :=
      conjugate_comp_eq_adjointInfimalPostcomposition_of_range_inter_effectiveDomain_nonempty_local
        (hgPoly := hgPoly) (L := L) hrange
    have hexact :
        infimalPostcomposition.Exact L.adjoint (g∗[hg]) :=
      exact_adjointInfimalPostcomposition_of_polyhedralRegularity_local
        (hg := hg) (L := L) (hgPoly := hgPoly)
        (hregular := Or.inr ⟨hfinH, hfPoly, hnonempty⟩)
    obtain ⟨u, huDom, huArg, huValue⟩ :=
      exists_mem_argmin_pointwiseDualObjective_eq_neg_compositePrimalOptimalValue_of_polyhedralRegularity_local
        (hf := hf) (hg := hg) (L := L) (hgPoly := hgPoly)
        (hregular := Or.inr ⟨hfinH, hfPoly, hnonempty⟩)
    obtain ⟨v, hvArg, hvValue⟩ :=
      exists_mem_argmin_compositeDualObjective_of_mem_argmin_pointwiseDualObjective_and_exact_postcomposition_local
        (hg := hg) (L := L) hcompconj hexact huDom huArg huValue
    have hvOptimal :
        compositeDualObjective f g L v = compositeDualOptimalValue f g L := by
      -- The minimizing dual point rewrites its attained value to the owner dual optimum.
      exact compositeDualObjective_eq_compositeDualOptimalValue_of_mem_argmin hvArg
    refine ⟨v, hvArg, ?_⟩
    calc
      compositePrimalOptimalValue f g L = -(compositeDualObjective f g L v) := hvValue
      _ = -compositeDualOptimalValue f g L := by rw [hvOptimal]

/-- Helper for Proposition 27.5: the `sri` regularity branch already provides a dual minimizer
and the strong-duality identity needed by Theorem 19.1. -/
lemma exists_mem_argmin_compositeDualObjective_and_strongDuality_of_zero_mem_sri_sub_image_effectiveDomain
    {f : H → Set.Ioi (⊥ : EReal)} (hf : f ∈ Γ₀(H))
    {g : K → Set.Ioi (⊥ : EReal)} (hg : g ∈ Γ₀(K))
    (L : H →L[ℝ] K)
    (hsri : (0 : K) ∈ sri (effectiveDomain g - L '' effectiveDomain f)) :
    ∃ v ∈ Argmin (compositeDualObjective f g L),
      compositePrimalOptimalValue f g L = -compositeDualOptimalValue f g L := by
  obtain ⟨y₀, hy₀, _, ⟨x₀, hx₀, rfl⟩, hxy₀⟩ := (Set.mem_strongRelativeInterior_iff.1 hsri).1
  obtain rfl : y₀ = L x₀ := sub_eq_zero.1 hxy₀
  -- The regularity condition certifies every real lower bound of the primal problem.
  obtain ⟨v, hv, hvalue⟩ :=
    exists_mem_argmin_compositeDual_eq_neg_primalOptimalValue_of_inner_sub_le f g L hx₀ hy₀
      fun _ hm ↦ exists_inner_sub_le_of_zero_mem_sri_sub_image_effectiveDomain f hf g hg L hsri hm
  have hv' : v ∈ Argmin (compositeDualObjective f g L) := hv
  refine ⟨v, hv', ?_⟩
  rw [← compositeDualObjective_eq_compositeDualOptimalValue_of_mem_argmin hv']
  exact hvalue

/-- Helper for Proposition 27.5: every chapter regularity branch produces the same dual
certificate shape for the composite primal problem. -/
lemma exists_mem_argmin_compositeDualObjective_and_strongDuality_of_regular
    {f : H → Set.Ioi (⊥ : EReal)} (hf : f ∈ Γ₀(H))
    {g : K → Set.Ioi (⊥ : EReal)} (hg : g ∈ Γ₀(K))
    (L : H →L[ℝ] K)
    (hregular : CompositePrimalObjectiveRegularity f g L) :
    ∃ v ∈ Argmin (compositeDualObjective f g L),
      compositePrimalOptimalValue f g L = -compositeDualOptimalValue f g L := by
  -- Split the wrapper once, then normalize each branch to the same certificate output.
  rcases hregular.toSriOrPolyhedralRegularity hf hg with hsri | hpoly | hpoly
  · exact
      exists_mem_argmin_compositeDualObjective_and_strongDuality_of_zero_mem_sri_sub_image_effectiveDomain
        (hf := hf) (hg := hg) (L := L) hsri
  · exact
      exists_mem_argmin_compositeDualObjective_and_strongDuality_of_polyhedralRegularity
        (hf := hf) (hg := hg) (hregular := Or.inl hpoly)
  · exact
      exists_mem_argmin_compositeDualObjective_and_strongDuality_of_polyhedralRegularity
        (hf := hf) (hg := hg) (hregular := Or.inr hpoly)

/-- Helper for Proposition 27.5: a primal minimizer is already a zero of
`(∂ f) + adjointImageSubdifferential L g` once a dual minimizer realizes strong duality. -/
lemma mem_zeros_subdifferential_sum_of_mem_argmin_compositePrimalObjective_of_dual_certificate
    {f : H → Set.Ioi (⊥ : EReal)} (hf : f ∈ Γ₀(H))
    {g : K → Set.Ioi (⊥ : EReal)} (hg : g ∈ Γ₀(K))
    (L : H →L[ℝ] K)
    {v : K}
    (hvArg : v ∈ Argmin (compositeDualObjective f g L))
    (hstrong : compositePrimalOptimalValue f g L = -compositeDualOptimalValue f g L)
    {x : H}
    (hx : x ∈ Argmin (compositePrimalObjective f g L)) :
    x ∈ ((∂ f) + adjointImageSubdifferential L g).zeros := by
  have hxValue :
      compositePrimalObjective f g L x = compositePrimalOptimalValue f g L := by
    simpa [compositePrimalOptimalValue_def] using (mem_argmin_iff_eq_sInf.mp hx)
  have hvValue :
      compositeDualObjective f g L v = compositeDualOptimalValue f g L := by
    -- The dual certificate attains the canonical dual optimal value.
    exact compositeDualObjective_eq_compositeDualOptimalValue_of_mem_argmin hvArg
  have hcontact :
      compositePrimalObjective f g L x = -compositeDualObjective f g L v := by
    calc
      compositePrimalObjective f g L x = compositePrimalOptimalValue f g L := hxValue
      _ = -compositeDualOptimalValue f g L := hstrong
      _ = -compositeDualObjective f g L v := by rw [hvValue]
  have hzeroGap :
      ((f x : EReal) + (g (L x) : EReal)) +
          (f.asEReal∗ (-(L.adjoint v)) + g.asEReal∗ v) = 0 := by
    exact (composite_contact_eq_iff_zero_gap hf hg L x v).mp hcontact
  have hsubgrad :
      -L.adjoint v ∈ (∂ f) x ∧
        v ∈ (∂ g) (L x) := by
    exact (composite_fenchel_young_zero_iff_subgradient_pair hf hg L x v).mp hzeroGap
  rw [SetValuedOperator.mem_zeros_iff]
  -- The dual witness gives opposite subgradients for the two summands, so they sum to zero.
  refine ⟨-L.adjoint v, hsubgrad.1, L.adjoint v, ?_, by simp⟩
  rw [ContinuousLinearMap.adjointImageSubdifferential_apply, Set.mem_image]
  exact ⟨v, hsubgrad.2, rfl⟩

/-- Helper for Proposition 27.5: under the chapter regularity wrapper, every primal minimizer is
already a zero of `(∂ f) + adjointImageSubdifferential L g`. -/
lemma mem_zeros_subdifferential_sum_of_mem_argmin_compositePrimalObjective_of_regular
    {f : H → Set.Ioi (⊥ : EReal)} (hf : f ∈ Γ₀(H))
    {g : K → Set.Ioi (⊥ : EReal)} (hg : g ∈ Γ₀(K))
    (L : H →L[ℝ] K)
    (hregular : CompositePrimalObjectiveRegularity f g L)
    {x : H}
    (hx : x ∈ Argmin (compositePrimalObjective f g L)) :
    x ∈ ((∂ f) + adjointImageSubdifferential L g).zeros := by
  obtain ⟨v, hvArg, hstrong⟩ :=
    exists_mem_argmin_compositeDualObjective_and_strongDuality_of_regular
      (hf := hf) (hg := hg) (L := L) hregular
  -- Every regularity branch now closes through the same Chapter 19 primal-dual optimality bridge.
  exact
    mem_zeros_subdifferential_sum_of_mem_argmin_compositePrimalObjective_of_dual_certificate
      (hf := hf) (hg := hg) (L := L) hvArg hstrong hx

/-- Proposition 27.5 (3): under any of the source regularity hypotheses `(1)` through `(4)`, the
primal minimizer set equals the zero set of `∂ f + L^* ∘ (∂ g) ∘ L`. A separate nonemptiness
assumption then yields the common-set nonemptiness companion below. -/
theorem argmin_compositePrimalObjective_eq_zeros_subdifferential_sum_of_regular
    {f : H → Set.Ioi (⊥ : EReal)} (hf : f ∈ Γ₀(H))
    {g : K → Set.Ioi (⊥ : EReal)} (hg : g ∈ Γ₀(K))
    (L : H →L[ℝ] K)
    (hregular : CompositePrimalObjectiveRegularity f g L) :
    Argmin (compositePrimalObjective f g L) =
      ((∂ f) + adjointImageSubdifferential L g).zeros := by
  apply Set.Subset.antisymm
  · intro x hx
    exact
      mem_zeros_subdifferential_sum_of_mem_argmin_compositePrimalObjective_of_regular
        (hf := hf) (hg := hg) (L := L) hregular hx
  · exact
      zeros_subdifferential_sum_subset_argmin_compositePrimalObjective
        (f := f) (g := g) L

/-- Helper for Proposition 27.5: a common minimizer of `f` and `g ∘ L` is a zero of
`(∂ f) + adjointImageSubdifferential L g`. -/
lemma mem_zeros_subdifferential_sum_of_mem_argmin_inter_preimage_argmin
    {f : H → Set.Ioi (⊥ : EReal)}
    {g : K → Set.Ioi (⊥ : EReal)} (hg : g ∈ Γ₀(K))
    (L : H →L[ℝ] K)
    (hsri : (0 : K) ∈ sri (effectiveDomain g - Set.range L))
    {x : H}
    (hx : x ∈ Argmin f.asEReal ∩ L ⁻¹' Argmin g.asEReal) :
    x ∈ ((∂ f) + adjointImageSubdifferential L g).zeros := by
  let _ := hg
  let _ := hsri
  rw [SetValuedOperator.mem_zeros_iff]
  rcases hx with ⟨hxf, hxg⟩
  have hxzero_f : (0 : H) ∈ (∂ f) x := by
    simpa [argmin_eq_zeros_subdifferential f, SetValuedOperator.mem_zeros_iff] using hxf
  have hxzero_g : (0 : K) ∈ (∂ g) (L x) := by
    simpa [argmin_eq_zeros_subdifferential g, SetValuedOperator.mem_zeros_iff] using hxg
  -- A zero subgradient for both terms gives a zero element in their Minkowski sum.
  refine ⟨0, hxzero_f, 0, ?_, by simp⟩
  rw [ContinuousLinearMap.adjointImageSubdifferential_apply, Set.mem_image]
  exact ⟨0, hxzero_g, by simp⟩

/-- Under the hypotheses of Proposition 27.5 (3), the zero set of
`(∂ f) + adjointImageSubdifferential L g` is nonempty. -/
theorem zeros_subdifferential_sum_nonempty_of_nonempty_argmin_and_regular
    {f : H → Set.Ioi (⊥ : EReal)} (hf : f ∈ Γ₀(H))
    {g : K → Set.Ioi (⊥ : EReal)} (hg : g ∈ Γ₀(K))
    (L : H →L[ℝ] K)
    (hargmin : (Argmin (compositePrimalObjective f g L)).Nonempty)
    (hregular : CompositePrimalObjectiveRegularity f g L) :
    (((∂ f) + adjointImageSubdifferential L g).zeros).Nonempty := by
  rw [← argmin_compositePrimalObjective_eq_zeros_subdifferential_sum_of_regular
    hf hg L hregular]
  exact hargmin

/-- Proposition 27.5 (4): if every primal minimizer is simultaneously a minimizer of `f` and of
`g ∘ L`, if such simultaneous minimizers exist, and if `0 ∈ sri (dom g - ran L)`, then the
primal minimizer set equals the zero set of `∂ f + L^* ∘ (∂ g) ∘ L` and is nonempty. -/
theorem argmin_compositePrimalObjective_eq_zeros_subdifferential_sum_of_separate_minimizers
    {f : H → Set.Ioi (⊥ : EReal)} (_hf : f ∈ Γ₀(H))
    {g : K → Set.Ioi (⊥ : EReal)} (hg : g ∈ Γ₀(K))
    (L : H →L[ℝ] K)
    (hsubset :
      Argmin (compositePrimalObjective f g L) ⊆
        Argmin f.asEReal ∩ L ⁻¹' (Argmin g.asEReal))
    (hnonempty :
      (Argmin f.asEReal ∩ L ⁻¹' (Argmin g.asEReal)).Nonempty)
    (hsri : (0 : K) ∈ sri (effectiveDomain g - Set.range L)) :
    Argmin (compositePrimalObjective f g L) =
        ((∂ f) + adjointImageSubdifferential L g).zeros ∧
      (Argmin (compositePrimalObjective f g L)).Nonempty := by
  have hforward :
      Argmin (compositePrimalObjective f g L) ⊆
        ((∂ f) + adjointImageSubdifferential L g).zeros := by
    intro x hx
    -- The assumed common-minimizer inclusion reduces the forward direction to the local helper.
    exact
      mem_zeros_subdifferential_sum_of_mem_argmin_inter_preimage_argmin
        (hg := hg) (L := L) hsri (hsubset hx)
  have hbackward :
      ((∂ f) + adjointImageSubdifferential L g).zeros ⊆
        Argmin (compositePrimalObjective f g L) :=
    zeros_subdifferential_sum_subset_argmin_compositePrimalObjective (f := f) (g := g) L
  have heq :
      Argmin (compositePrimalObjective f g L) =
        ((∂ f) + adjointImageSubdifferential L g).zeros :=
    Set.Subset.antisymm hforward hbackward
  have hzeros_nonempty :
      (((∂ f) + adjointImageSubdifferential L g).zeros).Nonempty := by
    rcases hnonempty with ⟨x, hx⟩
    exact ⟨x, mem_zeros_subdifferential_sum_of_mem_argmin_inter_preimage_argmin
      (hg := hg) (L := L) hsri hx⟩
  -- Equality with the zero set transfers nonemptiness back to the primal argmin set.
  refine ⟨heq, ?_⟩
  simpa [heq] using hzeros_nonempty

omit [CompleteSpace H] [CompleteSpace K] in
/-- Helper for Proposition 27.5: the indicator composite objective is exactly the indicator of the
feasible set `C ∩ L ⁻¹' D`. -/
lemma compositePrimalObjective_indicator_indicator_eq_indicator_feasibleSet
    (C : Set H) (D : Set K) (L : H →L[ℝ] K) :
    compositePrimalObjective (ι[C]) (ι[D]) L = (ι[C ∩ L ⁻¹' D]).asEReal := by
  -- Split on feasibility and rewrite both indicators pointwise.
  funext x
  by_cases hxC : x ∈ C
  · by_cases hxD : L x ∈ D
    · simp [compositePrimalObjective_apply, indicator_apply, hxC, hxD]
    · simp [compositePrimalObjective_apply, indicator_apply, hxC, hxD]
  · have hleft : compositePrimalObjective (ι[C]) (ι[D]) L x = ⊤ := by
      have hxTop : ((ι[C]) x : EReal) = ⊤ := by
        simp [indicator_apply, hxC]
      rw [compositePrimalObjective_apply, hxTop, EReal.top_add_of_ne_bot]
      exact ne_of_gt (((ι[D]) (L x)).2)
    have hright : ((ι[C ∩ L ⁻¹' D]).asEReal x) = ⊤ := by
      simp [indicator_apply, hxC]
    rw [hleft, hright]

/-- Helper for Proposition 27.5: the minimizers of a nonempty indicator are exactly the underlying
set. -/
lemma argmin_indicator_eq_set_of_nonempty
    {X : Type*} (S : Set X) (hS : S.Nonempty) :
    Argmin ((ι[S]).asEReal) = S := by
  ext x
  constructor
  · intro hx
    rw [mem_argmin_iff, isMinOn_univ_iff] at hx
    -- Comparing with a feasible witness excludes the case `x ∉ S`.
    by_contra hxS
    rcases hS with ⟨y, hy⟩
    simpa [indicator_apply, hxS, hy] using hx y
  · intro hxS
    rw [mem_argmin_iff, isMinOn_univ_iff]
    -- On feasible points the indicator is `0`, and every other value is at least `0`.
    intro y
    by_cases hy : y ∈ S <;> simp [indicator_apply, hxS, hy]

/-- Proposition 27.5 (5): if `C ⊆ H` and `D ⊆ K` are closed convex sets with
`C ∩ L⁻¹(D) ≠ ∅` and `0 ∈ sri (D - ran L)`, then for the indicator specialization
`f = ι[C]` and `g = ι[D]` the primal minimizer set equals the zero set of
`∂ (ι[C]) + L^* ∘ (∂ (ι[D])) ∘ L` and is nonempty. -/
theorem argmin_compositeIndicatorObjective_eq_zeros_subdifferential_sum_of_feasibility
    (C : Set H) (D : Set K)
    (hC_closed : IsClosed C) (hC_convex : Convex ℝ C)
    (hD_closed : IsClosed D) (hD_convex : Convex ℝ D)
    (L : H →L[ℝ] K)
    (hfeasible : (C ∩ L ⁻¹' D).Nonempty)
    (hsri : (0 : K) ∈ sri (D - Set.range L)) :
    Argmin (compositePrimalObjective (ι[C]) (ι[D]) L) =
        ((∂ (ι[C])) + adjointImageSubdifferential L (ι[D])).zeros ∧
      (Argmin (compositePrimalObjective (ι[C]) (ι[D]) L)).Nonempty := by
  rcases hfeasible with ⟨x, hxC, hxD⟩
  have hC_nonempty : C.Nonempty := ⟨x, hxC⟩
  have hD_nonempty : D.Nonempty := ⟨L x, hxD⟩
  have hC_gamma : (ι[C]) ∈ Γ₀(H) :=
    indicator_mem_gammaZero_of_nonempty_isClosed_convex hC_nonempty hC_closed hC_convex
  have hD_gamma : (ι[D]) ∈ Γ₀(K) :=
    indicator_mem_gammaZero_of_nonempty_isClosed_convex hD_nonempty hD_closed hD_convex
  have hargminC : Argmin ((ι[C]).asEReal) = C :=
    argmin_indicator_eq_set_of_nonempty C hC_nonempty
  have hargminD : Argmin ((ι[D]).asEReal) = D :=
    argmin_indicator_eq_set_of_nonempty D hD_nonempty
  have hargminFeasible :
      Argmin (compositePrimalObjective (ι[C]) (ι[D]) L) = C ∩ L ⁻¹' D := by
    -- Rewrite the composite indicator objective as the feasible-set indicator.
    rw [compositePrimalObjective_indicator_indicator_eq_indicator_feasibleSet]
    exact argmin_indicator_eq_set_of_nonempty (C ∩ L ⁻¹' D) ⟨x, hxC, hxD⟩
  have hsubset :
      Argmin (compositePrimalObjective (ι[C]) (ι[D]) L) ⊆
        Argmin (ι[C]).asEReal ∩ L ⁻¹' Argmin (ι[D]).asEReal := by
    intro y hy
    have hyFeasible : y ∈ C ∩ L ⁻¹' D := by
      simpa [hargminFeasible] using hy
    refine ⟨?_, ?_⟩
    · simpa [hargminC] using hyFeasible.1
    · simpa [hargminD] using hyFeasible.2
  have hnonempty :
      (Argmin (ι[C]).asEReal ∩ L ⁻¹' Argmin (ι[D]).asEReal).Nonempty := by
    refine ⟨x, ?_, ?_⟩
    · simpa [hargminC] using hxC
    · simpa [hargminD] using hxD
  have hsri_indicator : (0 : K) ∈ sri (effectiveDomain (ι[D]) - Set.range L) := by
    simpa [effectiveDomain_indicator] using hsri
  -- Apply the separate-minimizer branch to the indicator specialization.
  simpa [effectiveDomain_indicator] using
    (argmin_compositePrimalObjective_eq_zeros_subdifferential_sum_of_separate_minimizers
      (f := ι[C]) (_hf := hC_gamma) (g := ι[D]) (hg := hD_gamma)
      (L := L) hsubset hnonempty hsri_indicator)

end CompositeOptimality

end ERealFunction
