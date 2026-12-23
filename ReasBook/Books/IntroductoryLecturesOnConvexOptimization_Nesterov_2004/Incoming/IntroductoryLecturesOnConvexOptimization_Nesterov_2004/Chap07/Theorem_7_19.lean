/-
Authors: Chenyi Li, Siyuan Shao, Yijie Wang, Feiming Wang, Weiran Shi, Yuhao Jiang, Zebo Liu, Wentao Long
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: optpku/ReasBook@f9674e6420188b5921fdbff7917aaf0e10cfa8a0:ReasBook/Books/IntroductoryLecturesOnConvexOptimization_Nesterov_2004/README.md (Contributors).
-/

import ReasLib.Analysis.Convex.Subdifferential.PositiveMaximum
import Incoming.IntroductoryLecturesOnConvexOptimization_Nesterov_2004.Chap03.Theorem_3_1_15
import Incoming.IntroductoryLecturesOnConvexOptimization_Nesterov_2004.Chap07.Definition_7_81

/-! # Strict positivity of the augmented objective, Theorem 7.4.1

A feasible subgradient is needed only at interior points. At an excluded
point the norm term controls every ambient support, and this estimate
extends to the boundary by continuity of the affine support and the norm.
-/

noncomputable section

open scoped WithTopConvexAnalysis

universe u

variable {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- A constrained-subgradient analogue of Definition 7.81 for functions controlled only on a
feasible set `Q`. -/
def StrictlyPositiveOnWithin (Q : Set E) (f : E → ℝ) : Prop :=
  ∀ ⦃x y g : E⦄,
    x ∈ Q →
    y ∈ Q →
    g ∈ ∂[Q] f(x) →
    0 ≤ f y + f x + inner ℝ g (y - x)

/-- A function that is strictly positive on `Q` in the constrained-subgradient sense satisfies the
defining inequality at every pair of feasible points and every feasible subgradient. -/
theorem StrictlyPositiveOnWithin.inequality
    {Q : Set E} {f : E → ℝ} (hf : StrictlyPositiveOnWithin Q f)
    {x y g : E} (hx : x ∈ Q) (hy : y ∈ Q) (hg : g ∈ ∂[Q] f(x)) :
    0 ≤ f y + f x + inner ℝ g (y - x) := by
  simpa [StrictlyPositiveOnWithin] using hf hx hy hg

/-- The canonical `⊤`-extension of a real-valued function restricted to a feasible set `Q`. -/
noncomputable def topExtensionOn (Q : Set E) (f : E → ℝ) : E → WithTop ℝ := by
  classical
  exact fun z : E ↦ if z ∈ Q then ((f z : ℝ) : WithTop ℝ) else ⊤

omit [NormedAddCommGroup E] [InnerProductSpace ℝ E] in
@[simp] theorem topExtensionOn_apply_of_mem
    {Q : Set E} {f : E → ℝ} {z : E} (hz : z ∈ Q) :
    topExtensionOn Q f z = ((f z : ℝ) : WithTop ℝ) := by
  classical
  simp [topExtensionOn, hz]

omit [NormedAddCommGroup E] [InnerProductSpace ℝ E] in
@[simp] theorem topExtensionOn_apply_of_not_mem
    {Q : Set E} {f : E → ℝ} {z : E} (hz : z ∉ Q) :
    topExtensionOn Q f z = ⊤ := by
  classical
  simp [topExtensionOn, hz]

/-- A source-faithful top-extension version of Definition 7.81 for functions specified only on a
feasible set `Q`. -/
def StrictlyPositiveOnTopExtension (Q : Set E) (f : E → ℝ) : Prop :=
  ∀ ⦃x y g : E⦄,
    x ∈ Q →
    y ∈ Q →
    g ∈ ∂ (topExtensionOn Q f)(x) →
    0 ≤ f y + f x + inner ℝ g (y - x)

/-- A function that is strictly positive on `Q` in the top-extension sense satisfies the defining
inequality at every pair of feasible points and every top-extension subgradient. -/
theorem StrictlyPositiveOnTopExtension.inequality
    {Q : Set E} {f : E → ℝ} (hf : StrictlyPositiveOnTopExtension Q f)
    {x y g : E} (hx : x ∈ Q) (hy : y ∈ Q) (hg : g ∈ ∂ (topExtensionOn Q f)(x)) :
    0 ≤ f y + f x + inner ℝ g (y - x) := by
  -- Apply the defining top-extension positivity inequality to the chosen feasible data.
  simpa [StrictlyPositiveOnTopExtension] using hf hx hy hg

/-- The zero extension of a source-side real-valued function `φ : Q → ℝ` to the ambient space. -/
noncomputable def zeroExtensionOn (Q : Set E) (φ : Q → ℝ) : E → ℝ := by
  classical
  exact fun x : E ↦ if hx : x ∈ Q then φ ⟨x, hx⟩ else 0

@[simp] theorem zeroExtensionOn_apply_of_mem
    {Q : Set E} {φ : Q → ℝ} {x : E} (hx : x ∈ Q) :
    zeroExtensionOn Q φ x = φ ⟨x, hx⟩ := by
  classical
  simp [zeroExtensionOn, hx]

@[simp] theorem zeroExtensionOn_apply_of_not_mem
    {Q : Set E} {φ : Q → ℝ} {x : E} (hx : x ∉ Q) :
    zeroExtensionOn Q φ x = 0 := by
  classical
  simp [zeroExtensionOn, hx]

/-- The source augmented objective from Theorem 7.19, viewed as a function on the feasible set
`Q`. -/
def augmentedFunctionOn {Q : Set E} (p : Seminorm ℝ E) (φ : Q → ℝ) (L : ℝ) : Q → ℝ :=
  fun x : Q ↦ max (φ x) (L * p x)

@[simp] theorem augmentedFunctionOn_apply
    {Q : Set E} {p : Seminorm ℝ E} {φ : Q → ℝ} {L : ℝ} (x : Q) :
    augmentedFunctionOn p φ L x = max (φ x) (L * p x) := rfl

/-- The canonical ambient representative of the source augmented objective from Theorem 7.19,
obtained by combining the zero extension of `φ` with the seminorm branch on the whole space. -/
def augmentedZeroExtensionOn (Q : Set E) (p : Seminorm ℝ E) (φ : Q → ℝ) (L : ℝ) : E → ℝ :=
  fun x : E ↦ max (zeroExtensionOn Q φ x) (L * p x)

@[simp] theorem augmentedZeroExtensionOn_apply_of_mem
    {Q : Set E} {p : Seminorm ℝ E} {φ : Q → ℝ} {L : ℝ} {x : E} (hx : x ∈ Q) :
    augmentedZeroExtensionOn Q p φ L x = augmentedFunctionOn p φ L ⟨x, hx⟩ := by
  simp [augmentedZeroExtensionOn, augmentedFunctionOn, zeroExtensionOn, hx]

/-- Source-side strict positivity for a function on `Q`, packaged as existence of an ambient
real-valued representative that is strictly positive on `Q` in the sense of Definition 7.81. -/
def StrictlyPositiveOnSubtype (Q : Set E) (f : Q → ℝ) : Prop :=
  ∃ F : E → ℝ,
    (∀ ⦃x : E⦄ (hx : x ∈ Q), F x = f ⟨x, hx⟩) ∧
      StrictlyPositiveOn Q F

/-- A source-side function on `Q` is strictly positive once one ambient representative agrees with
it on `Q` and satisfies Definition 7.81 there. -/
theorem StrictlyPositiveOnSubtype.of_strictlyPositiveOn
    {Q : Set E} {f : Q → ℝ} {F : E → ℝ}
    (hF : ∀ ⦃x : E⦄ (hx : x ∈ Q), F x = f ⟨x, hx⟩)
    (hStrict : StrictlyPositiveOn Q F) :
    StrictlyPositiveOnSubtype Q f :=
  ⟨F, hF, hStrict⟩

/-- Bridge API: a source-side strictly positive function on `Q` comes with an ambient
`StrictlyPositiveOn` representative. -/
theorem StrictlyPositiveOnSubtype.exists_strictlyPositiveOn
    {Q : Set E} {f : Q → ℝ} (hf : StrictlyPositiveOnSubtype Q f) :
    ∃ F : E → ℝ,
      (∀ ⦃x : E⦄ (hx : x ∈ Q), F x = f ⟨x, hx⟩) ∧
        StrictlyPositiveOn Q F :=
  hf


private theorem exists_subgradientWithin_at_interior
    [FiniteDimensional ℝ E] {Q : Set E} {f : E → ℝ}
    (hf : ConvexOn ℝ Q f) {z : E} (hz : z ∈ interior Q) :
    (subdifferentialWithin Q f z).Nonempty := by
  classical
  let ψ := topExtensionOn Q f
  have hdom : dom ψ = Q := by
    ext x
    rw [mem_withTopEffectiveDomain_iff]
    by_cases hx : x ∈ Q <;> simp [ψ, hx]
  have hcv : ConvexOn ℝ (dom ψ) (withTopRealPart ψ) := by
    rw [hdom]
    apply hf.congr
    intro x hx
    simp [ψ, topExtensionOn, hx, withTopRealPart]
  obtain ⟨v, hv⟩ := subdifferential_nonempty_of_convexOn_of_mem_interior hcv
    (show z ∈ interior (dom ψ) by rwa [hdom])
  refine ⟨v, mem_subdifferentialWithin_iff.mpr ⟨interior_subset hz, ?_⟩⟩
  intro y hy
  have hh := (mem_subdifferential_iff.mp hv).2 (show y ∈ dom ψ by rwa [hdom])
  simpa only [ψ, topExtensionOn_apply_of_mem hy, topExtensionOn_apply_of_mem (interior_subset hz),
    ← WithTop.coe_add, WithTop.coe_le_coe] using hh

/-- Every ambient supporting vector has bounded dual norm. No choice of
a supporting vector at the boundary point itself is needed. -/
theorem dualNormLe_of_mem_augmentedZeroExtensionOn_subdifferential
    (Q : Set E) [FiniteDimensional ℝ E]
    (p : Seminorm ℝ E) [Seminorm.IsNorm p]
    (φ : Q → ℝ) (L : ℝ) (hL_nonneg : 0 ≤ L)
    {x g : E} (hx : x ∈ Q) (hφ_convex : ConvexOn ℝ Q (zeroExtensionOn Q φ))
    (hsubgradient_bound :
      ∀ ⦃x g : E⦄, g ∈ ∂[Q] (zeroExtensionOn Q φ)(x) → p.dualNorm g ≤ L)
    (hg : g ∈ ∂[Set.univ] (augmentedZeroExtensionOn Q p φ L)(x)) :
    p.dualNorm g ≤ L := by
  let a := augmentedZeroExtensionOn Q p φ L
  have hs (z : E) : a x + inner ℝ g (z - x) ≤ a z :=
    (mem_subdifferentialWithin_iff.mp hg).2 (Set.mem_univ z)
  let K := {z : E | a x + inner ℝ g (z - x) ≤ L * p z}
  have hc : IsClosed K :=
    isClosed_le (continuous_const.add (continuous_const.inner (continuous_id.sub continuous_const)))
      (continuous_const.mul p.continuous_of_finiteDimensional)
  have hout : closure Qᶜ ⊆ K := by
    refine closure_minimal ?_ hc
    intro z hz
    apply (hs z).trans
    apply max_le _ le_rfl
    rw [zeroExtensionOn_apply_of_not_mem hz]
    exact mul_nonneg hL_nonneg (apply_nonneg p z)
  apply Seminorm.dualNorm_le_of_unit_ball_pairing_bound
  intro u hu
  have ha : L * p (x + u) ≤ a x + L := by
    have h := mul_le_mul_of_nonneg_left (map_add_le_add p x u) hL_nonneg
    linarith only [h, (show L * p x ≤ a x from le_max_right _ _),
      mul_le_mul_of_nonneg_left hu hL_nonneg]
  have h : a x + inner ℝ g ((x + u) - x) ≤ a x + L := by
    by_cases hi : x + u ∈ interior Q
    · obtain ⟨v, hv⟩ := exists_subgradientWithin_at_interior hφ_convex hi
      have hvx := (mem_subdifferentialWithin_iff.mp hv).2 hx
      rw [show x - (x + u) = -u by abel, inner_neg_right] at hvx
      have hb := (p.inner_le_dualNorm_mul u v).trans
        (mul_le_mul_of_nonneg_right (hsubgradient_bound hv) (apply_nonneg p u))
      apply (hs (x + u)).trans
      apply max_le _ ha
      linarith only [hvx, hb, mul_le_mul_of_nonneg_left hu hL_nonneg,
        show zeroExtensionOn Q φ x ≤ a x from le_max_left _ _]
    · have hz : x + u ∈ closure Qᶜ := by rw [closure_compl]; exact hi
      exact le_trans (hout hz) ha
  rw [add_sub_cancel_left] at h
  exact le_of_add_le_add_left h

/-- The original nonleft case is a special case of the full estimate. -/
lemma dualNormLe_of_mem_augmentedZeroExtensionOn_subdifferential_nonleft_of_noFeasibleSubgradient
    (Q : Set E) [FiniteDimensional ℝ E]
    (p : Seminorm ℝ E) [Seminorm.IsNorm p]
    (φ : Q → ℝ) (L : ℝ) (hL_nonneg : 0 ≤ L)
    {x g : E}
    (hx : x ∈ Q)
    (hφ_convex : ConvexOn ℝ Q (zeroExtensionOn Q φ))
    (hsubgradient_bound :
      ∀ ⦃x g : E⦄, g ∈ ∂[Q] (zeroExtensionOn Q φ)(x) → p.dualNorm g ≤ L)
    (_hnonleft : zeroExtensionOn Q φ x ≤ L * p x)
    (hg : g ∈ ∂[Set.univ] (augmentedZeroExtensionOn Q p φ L)(x))
    (_hφ_empty : ¬ (∂[Q] (zeroExtensionOn Q φ)(x)).Nonempty) :
    p.dualNorm g ≤ L := by
  exact dualNormLe_of_mem_augmentedZeroExtensionOn_subdifferential Q p φ L hL_nonneg hx
    hφ_convex hsubgradient_bound hg

/-- Ambient representative helper for the source-facing Theorem 7.19 statement: the canonical
zero-extension representative of the augmented function is strictly positive on `Q`. -/
theorem strictlyPositiveOn_augmentedZeroExtensionOn
    (Q : Set E) [FiniteDimensional ℝ E]
    (p : Seminorm ℝ E) [Seminorm.IsNorm p]
    (φ : Q → ℝ) (L : ℝ)
    (hφ_convex : ConvexOn ℝ Q (zeroExtensionOn Q φ)) (hL_nonneg : 0 ≤ L)
    (hsubgradient_bound :
      ∀ ⦃x g : E⦄,
        x ∈ Q →
        g ∈ ∂[Q] (zeroExtensionOn Q φ)(x) →
        p.dualNorm g ≤ L) :
    StrictlyPositiveOn Q (augmentedZeroExtensionOn Q p φ L) := by
  refine StrictlyPositiveOn.max_of_bounded_interior_supports p hL_nonneg ?_ ?_
  · intro z hz
    rw [zeroExtensionOn_apply_of_not_mem hz]
    exact mul_nonneg hL_nonneg (apply_nonneg p z)
  · intro z hz
    obtain ⟨v, hv⟩ := exists_subgradientWithin_at_interior hφ_convex hz
    exact ⟨v, hv, hsubgradient_bound (interior_subset hz) hv⟩

/-- Theorem 7.19 (Strict positivity of the augmented function): if `φ : Q → ℝ` is convex on the
feasible set `Q` and every feasible constrained subgradient of `φ` has dual norm at most `L`,
then the source augmented function `x ↦ max (φ x) (L * p x)` is strictly positive on `Q` in the
sense of Definition 7.81. -/
theorem strictlyPositiveOn_max_of_subgradientWithin_dualNorm_le
    (Q : Set E) [FiniteDimensional ℝ E]
    (p : Seminorm ℝ E) [Seminorm.IsNorm p]
    (φ : Q → ℝ) (L : ℝ)
    (hφ_convex : ConvexOn ℝ Q (zeroExtensionOn Q φ)) (hL_nonneg : 0 ≤ L)
    (hsubgradient_bound :
      ∀ ⦃x g : E⦄,
        x ∈ Q →
        g ∈ ∂[Q] (zeroExtensionOn Q φ)(x) →
        p.dualNorm g ≤ L) :
    StrictlyPositiveOnSubtype Q (augmentedFunctionOn p φ L) := by
  -- Package the ambient zero-extension theorem into the source-side subtype owner.
  refine
    StrictlyPositiveOnSubtype.of_strictlyPositiveOn
      (F := augmentedZeroExtensionOn Q p φ L)
      (f := augmentedFunctionOn p φ L)
      ?_ ?_
  · intro x hx
    -- The canonical ambient representative agrees with the source max objective on feasible
    -- points by construction.
    simpa using (augmentedZeroExtensionOn_apply_of_mem (p := p) (φ := φ) (L := L) hx)
  · -- Feed the source hypotheses into the ambient theorem.
    exact
      strictlyPositiveOn_augmentedZeroExtensionOn
        Q p φ L hφ_convex hL_nonneg hsubgradient_bound
