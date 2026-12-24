/-
Authors: Yifan Bai, Zichen Wang, Zaiwen Wen
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: optpku/ReasBook@27b1884b425e21534fa998f6ea571f578671cc34:ReasBook/Books/ConvexAnalysisMonotoneOperators_BauschkeCombettes_2017/README.md (Contributors).
-/

import Mathlib
import ConvexAnalysisMonotoneOperators_BauschkeCombettes_2017.Chap13.Proposition_13_10
import ConvexAnalysisMonotoneOperators_BauschkeCombettes_2017.Chap13.Corollary_13_38
import ConvexAnalysisMonotoneOperators_BauschkeCombettes_2017.Chap15.Definition_15_10

-- Declarations for shared same-space Fenchel attainment helpers.

open Set
open scoped InnerProductSpace Pointwise

universe u v

namespace ERealFunction

section FenchelDuality

variable {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

/-- Helper for Proposition 15 13 and Theorem 15 23: the zero slice of `f^* □ g^*` is the infimum
of the Fenchel dual objective `u ↦ f^*(-u) + g^*(u)`. -/
lemma sInf_range_fenchelDualObjective_eq_infimalConvolution_conjugates_zero_shared
    (f g : H → Set.Ioi (⊥ : EReal)) :
    sInf (Set.range (fenchelDualObjective f g)) =
      (f.asEReal∗ □ g.asEReal∗) (0 : H) := by
  -- Rewrite the range infimum as an indexed infimum of the dual objective.
  rw [sInf_range, infimalConvolution_apply]
  calc
    (⨅ u : H, fenchelDualObjective f g u) =
        ⨅ y : H, f.asEReal∗ y + g.asEReal∗ (-y) := by
          -- Reindex the dual variable by the involution `u = -y`.
          exact (Equiv.neg H).iInf_congr fun y ↦ by
            simp [fenchelDualObjective_apply]
    _ = ⨅ y : H, f.asEReal∗ y + g.asEReal∗ (0 - y) := by
          -- Normalize the infimal-convolution slice at the origin.
          refine iInf_congr fun y ↦ ?_
          simp

/-- Helper for Proposition 15 13 and Theorem 15 23: an exact zero slice of `f^* □ g^*` already
produces a minimizing Fenchel dual vector after the sign normalization `u = -y`. -/
lemma argmin_fenchelDualObjective_of_exactAt_zero_shared
    (f : H → Set.Ioi (⊥ : EReal)) (hf : f ∈ Γ₀(H))
    (g : H → Set.Ioi (⊥ : EReal)) (hg : g ∈ Γ₀(H))
    (hexact0 :
      infimalConvolution.ExactAt
        (gammaZeroConjugate f hf)
        (gammaZeroConjugate g hg)
        (0 : H)) :
    ∃ u ∈ Argmin (fenchelDualObjective f g),
      (f.asEReal∗ □ g.asEReal∗) (0 : H) = fenchelDualObjective f g u := by
  rcases hexact0 with ⟨y, hy⟩
  refine ⟨-y, ?_, ?_⟩
  · -- The exact zero-slice equality identifies `u = -y` with the infimum of the dual range.
    rw [mem_argmin_iff_eq_sInf]
    calc
      fenchelDualObjective f g (-y) = (f.asEReal∗ □ g.asEReal∗) (0 : H) := by
        simpa [fenchelDualObjective_apply, gammaZeroConjugate_apply] using hy.symm
      _ = sInf (Set.range (fenchelDualObjective f g)) := by
        symm
        exact
          sInf_range_fenchelDualObjective_eq_infimalConvolution_conjugates_zero_shared
            (f := f) (g := g)
  · -- Reuse the same sign-normalized zero-slice equality for the downstream value identity.
    simpa [fenchelDualObjective_apply, gammaZeroConjugate_apply] using hy

/-- Helper for Proposition 15 13 and Theorem 15 23: evaluating the conjugate of the primal
pointwise sum at the origin rewrites it as the negative primal optimal value. -/
lemma pointwiseAdd_conjugate_zero_eq_neg_primalOptimalValue_shared
    (f g : H → Set.Ioi (⊥ : EReal)) :
    (f + g).asEReal∗ (0 : H) = -primalOptimalValue f g := by
  -- At the origin, the primal sum conjugate is the negative infimum of the primal objective.
  rw [conjugate_zero_eq_neg_iInf]
  simp [primalOptimalValue_eq_iInf_primalObjective]

/-- Helper for Proposition 15 13 and Theorem 15 23: once the zero slice of `f^* □ g^*` is known
to equal `- primalOptimalValue f g`, exactness at `0` already yields an attained Fenchel dual
vector with the source-facing value identity. -/
lemma exists_mem_argmin_fenchelDualObjective_eq_neg_primalOptimalValue_of_zero_slice_shared
    (f : H → Set.Ioi (⊥ : EReal)) (hf : f ∈ Γ₀(H))
    (g : H → Set.Ioi (⊥ : EReal)) (hg : g ∈ Γ₀(H))
    (hexact0 :
      infimalConvolution.ExactAt
        (gammaZeroConjugate f hf)
        (gammaZeroConjugate g hg)
        (0 : H))
    (hzero :
      (f.asEReal∗ □ g.asEReal∗) (0 : H) = -primalOptimalValue f g) :
    ∃ u ∈ Argmin (fenchelDualObjective f g),
      primalOptimalValue f g = -(fenchelDualObjective f g u) := by
  -- First extract the minimizing dual vector from exactness at the zero slice.
  obtain ⟨u, huArg, huValue⟩ :=
    argmin_fenchelDualObjective_of_exactAt_zero_shared f hf g hg hexact0
  refine ⟨u, huArg, ?_⟩
  -- Then rewrite the zero-slice value through `hzero` and the attained equality `huValue`.
  calc
    primalOptimalValue f g = -((f.asEReal∗ □ g.asEReal∗) (0 : H)) := by
      rw [hzero]
      simp
    _ = -(fenchelDualObjective f g u) := by rw [huValue]

section BoundedSublevel

variable {E : Type*}

private lemma coe_toReal_of_mem_effectiveDomain {φ : E → Set.Ioi (⊥ : EReal)} {x : E}
    (hx : x ∈ effectiveDomain φ) :
    (((φ x : EReal).toReal : ℝ) : EReal) = (φ x : EReal) :=
  EReal.coe_toReal (ne_of_lt hx) (ne_of_gt (φ x).2)

variable [NormedAddCommGroup E]

/-- Helper for Proposition 15 13 and Theorem 15 23: the part of the sublevel set `{φ ≤ n}` that lies
in the closed ball of radius `n`. -/
private def boundedSublevel (φ : E → Set.Ioi (⊥ : EReal)) (n : ℕ) : Set E :=
  Metric.closedBall (0 : E) n ∩ {x | (φ x : EReal) ≤ ((n : ℝ) : EReal)}

private lemma isBounded_boundedSublevel (φ : E → Set.Ioi (⊥ : EReal)) (n : ℕ) :
    Bornology.IsBounded (boundedSublevel φ n) :=
  Metric.isBounded_closedBall.subset Set.inter_subset_left

private lemma monotone_boundedSublevel (φ : E → Set.Ioi (⊥ : EReal)) :
    Monotone (boundedSublevel φ) := by
  intro a b hab x hx
  have hab' : (a : ℝ) ≤ b := by exact_mod_cast hab
  exact ⟨Metric.closedBall_subset_closedBall hab' hx.1, hx.2.trans (EReal.coe_le_coe_iff.2 hab')⟩

private lemma mem_effectiveDomain_of_mem_boundedSublevel {φ : E → Set.Ioi (⊥ : EReal)} {n : ℕ}
    {x : E} (hx : x ∈ boundedSublevel φ n) : x ∈ effectiveDomain φ :=
  lt_of_le_of_lt hx.2 (EReal.coe_lt_top _)

private lemma toReal_le_of_mem_boundedSublevel {φ : E → Set.Ioi (⊥ : EReal)} {n : ℕ} {x : E}
    (hx : x ∈ boundedSublevel φ n) : (φ x : EReal).toReal ≤ n :=
  EReal.coe_le_coe_iff.1
    ((coe_toReal_of_mem_effectiveDomain (mem_effectiveDomain_of_mem_boundedSublevel hx)).trans_le
      hx.2)

private lemma exists_mem_boundedSublevel {φ : E → Set.Ioi (⊥ : EReal)} {x : E}
    (hx : x ∈ effectiveDomain φ) : ∃ n, x ∈ boundedSublevel φ n := by
  obtain ⟨n, hn⟩ := exists_nat_ge (max ‖x‖ (φ x : EReal).toReal)
  refine ⟨n, by simpa using (le_max_left _ _).trans hn, ?_⟩
  change (φ x : EReal) ≤ ((n : ℝ) : EReal)
  rw [← coe_toReal_of_mem_effectiveDomain hx]
  exact EReal.coe_le_coe_iff.2 ((le_max_right _ _).trans hn)

variable [InnerProductSpace ℝ E]

private lemma isClosed_boundedSublevel {φ : E → Set.Ioi (⊥ : EReal)} (hφ : φ ∈ Γ₀(E)) (n : ℕ) :
    IsClosed (boundedSublevel φ n) :=
  Metric.isClosed_closedBall.inter (hφ.1.isClosed_preimage ((n : ℝ) : EReal))

private lemma convex_boundedSublevel {φ : E → Set.Ioi (⊥ : EReal)} (hφ : φ ∈ Γ₀(E)) (n : ℕ) :
    Convex ℝ (boundedSublevel φ n) :=
  (convex_closedBall _ _).inter (convex_lowerLevelSet_asEReal_of_mem_gammaZero hφ _)

end BoundedSublevel

section CompositeCertificate

variable {K : Type v} [NormedAddCommGroup K] [InnerProductSpace ℝ K] [CompleteSpace K]

/-- Helper for Proposition 15 13 and Theorem 15 23: if `B` and `C` are bounded, closed, and convex,
then `C - L '' B` is closed, because both sets are weakly compact. -/
private lemma isClosed_sub_image_of_isBounded_of_isClosed_of_convex
    {B : Set H} {C : Set K} (hB_bdd : Bornology.IsBounded B) (hB_closed : IsClosed B)
    (hB_convex : Convex ℝ B) (hC_bdd : Bornology.IsBounded C) (hC_closed : IsClosed C)
    (hC_convex : Convex ℝ C) (L : H →L[ℝ] K) :
    IsClosed (C - L '' B) := by
  have hLB_convex : Convex ℝ (L '' B) := hB_convex.linear_image (L : H →ₗ[ℝ] K)
  have hLB_compact : IsCompact (toWeakSpace ℝ K '' (L '' B)) := by
    have h :=
      (weaklyCompact_of_bounded_closed_convex hB_bdd hB_closed hB_convex).image
        (WeakSpace.map L).continuous
    rw [Set.image_image] at h ⊢
    exact h
  -- For a convex set, norm closedness and weak closedness agree.
  rw [isClosed_iff_weak_image_isClosed_of_convex (hC_convex.sub hLB_convex), Set.image_sub]
  -- The difference of the weakly compact images is again weakly compact, hence weakly closed.
  rw [← Set.sub_image_prod]
  exact
    (((weaklyCompact_of_bounded_closed_convex hC_bdd hC_closed hC_convex).prod
      hLB_compact).image (continuous_fst.sub continuous_snd)).isClosed

end CompositeCertificate

/-- Helper for Proposition 15 13 and Theorem 15 23: an increasing sequence of closed convex sets
that absorbs a closed subspace `V` contains, from some index on, a ball of `V` around the origin.
This is the Baire category step of the Attouch--Brézis argument. -/
private lemma exists_ball_subset_of_absorbing_of_monotone
    (V : Submodule ℝ H) (hV : IsClosed (V : Set H)) (S : ℕ → Set H)
    (hS_closed : ∀ n, IsClosed (S n)) (hS_convex : ∀ n, Convex ℝ (S n)) (hS_mono : Monotone S)
    (hS_zero : ∃ n, (0 : H) ∈ S n)
    (hS_absorbs : ∀ v ∈ V, ∃ n, ∃ t : ℝ, 0 < t ∧ t • v ∈ S n) :
    ∃ n, ∃ δ : ℝ, 0 < δ ∧ ∀ v ∈ V, ‖v‖ < δ → v ∈ S n := by
  obtain ⟨n₀, hn₀⟩ := hS_zero
  haveI : CompleteSpace V := hV.completeSpace_coe
  have hzero : ∀ n, (0 : H) ∈ S (n₀ + n) := fun n ↦ hS_mono (Nat.le_add_right _ _) hn₀
  -- Convexity and `0 ∈ S` let us shrink a scalar factor.
  have hshrink : ∀ {n : ℕ} {v : H} {s t : ℝ}, 0 ≤ s → s ≤ t → 0 < t →
      t • v ∈ S (n₀ + n) → s • v ∈ S (n₀ + n) := by
    intro n v s t hs hst ht hv
    have h :=
      (hS_convex (n₀ + n)).smul_mem_of_zero_mem (hzero n) hv
        (t := s / t) ⟨by positivity, (div_le_one ht).2 hst⟩
    rwa [smul_smul, div_mul_cancel₀ _ ht.ne'] at h
  -- Rescaled slices, viewed inside the complete space `V`.
  let T : ℕ → Set V := fun n ↦ {v | ((n : ℝ) + 1)⁻¹ • (v : H) ∈ S (n₀ + n)}
  have hT_closed : ∀ n, IsClosed (T n) := fun n ↦
    (hS_closed (n₀ + n)).preimage (continuous_subtype_val.const_smul ((n : ℝ) + 1)⁻¹)
  have hT_convex : ∀ n, Convex ℝ (T n) := fun n ↦
    (hS_convex (n₀ + n)).linear_preimage (((n : ℝ) + 1)⁻¹ • V.subtype)
  have hinv : ∀ {a b : ℕ}, a ≤ b → ((b : ℝ) + 1)⁻¹ ≤ ((a : ℝ) + 1)⁻¹ := by
    intro a b hab
    have hab' : (a : ℝ) ≤ b := by exact_mod_cast hab
    exact inv_anti₀ (by positivity) (by linarith)
  have hT_mono : Monotone T := by
    intro a b hab v hv
    exact hshrink (by positivity) (hinv hab) (by positivity)
      (hS_mono (Nat.add_le_add_left hab n₀) hv)
  have hT_univ : ⋃ n, T n = univ := by
    refine eq_univ_of_forall fun v ↦ ?_
    obtain ⟨n, t, ht, hv⟩ := hS_absorbs v v.2
    obtain ⟨k, hk⟩ := exists_nat_one_div_lt ht
    refine mem_iUnion.2 ⟨max n k, ?_⟩
    have hv' : t • (v : H) ∈ S (n₀ + max n k) :=
      hS_mono ((le_max_left n k).trans (Nat.le_add_left _ _)) hv
    refine hshrink (by positivity) ((hinv (le_max_right n k)).trans ?_) ht hv'
    rw [← one_div]
    exact hk.le
  -- Baire: one slice has an interior point; symmetrizing it puts the origin in the interior.
  obtain ⟨N, v₀, hv₀⟩ := nonempty_interior_of_iUnion_of_closed hT_closed hT_univ
  obtain ⟨M, hM⟩ : ∃ M, -v₀ ∈ T M := by
    simpa using (hT_univ ▸ mem_univ (-v₀) : -v₀ ∈ ⋃ n, T n)
  have h0 : (0 : V) ∈ interior (T (max N M)) := by
    have h :=
      (hT_convex (max N M)).combo_interior_self_mem_interior
        (interior_mono (hT_mono (le_max_left N M)) hv₀) (hT_mono (le_max_right N M) hM)
        (a := 1 / 2) (b := 1 / 2) (by norm_num) (by norm_num) (by norm_num)
    simpa using h
  obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.1 (mem_interior_iff_mem_nhds.1 h0)
  have hK : (0 : ℝ) < ((max N M : ℕ) : ℝ) + 1 := by positivity
  refine ⟨n₀ + max N M, ε / (((max N M : ℕ) : ℝ) + 1), by positivity, fun v hv hvδ ↦ ?_⟩
  have hw : (((max N M : ℕ) : ℝ) + 1) • (⟨v, hv⟩ : V) ∈ T (max N M) := by
    refine hball ?_
    rw [mem_ball_zero_iff, norm_smul, Real.norm_of_nonneg hK.le]
    exact (lt_div_iff₀' hK).1 hvδ
  have hw' : (((max N M : ℕ) : ℝ) + 1)⁻¹ • ((((max N M : ℕ) : ℝ) + 1) • v) ∈
      S (n₀ + max N M) := hw
  rwa [inv_smul_smul₀ hK.ne'] at hw'

/-- Helper for Proposition 15 13 and Theorem 15 23: let `R ⊆ V × ℝ` be convex over a closed
subspace `V`, contain a cylinder above a ball of `V`, and stay above `0` on the fiber of the
origin. Then some vector `u` satisfies `⟪v, u⟫ ≤ r` for every `(v, r) ∈ R`. This is the separation
step of the Attouch--Brézis argument. -/
private lemma exists_inner_le_of_convex_of_ball
    (V : Submodule ℝ H) (hV : IsClosed (V : Set H)) (R : Set (H × ℝ)) (hR_convex : Convex ℝ R)
    (hR_sub : ∀ q ∈ R, q.1 ∈ V) (hR_zero : ∀ r : ℝ, ((0 : H), r) ∈ R → 0 ≤ r)
    {δ M : ℝ} (hδ : 0 < δ) (hR_ball : ∀ v ∈ V, ‖v‖ < δ → ∀ r : ℝ, M ≤ r → (v, r) ∈ R) :
    ∃ u : H, ∀ q ∈ R, ⟪q.1, u⟫_ℝ ≤ q.2 := by
  haveI : CompleteSpace V := hV.completeSpace_coe
  let K : Set (V × ℝ) := {q | ((q.1 : H), q.2) ∈ R}
  have hK_convex : Convex ℝ K := by
    intro a ha b hb s t hs ht hst
    simpa [K] using hR_convex ha hb hs ht hst
  -- Points high above the origin are interior points of `K`.
  have hK_int : ∀ r : ℝ, M < r → ((0 : V), r) ∈ interior K := by
    intro r hr
    have hopen : IsOpen (Metric.ball (0 : V) δ ×ˢ Ioi M) := Metric.isOpen_ball.prod isOpen_Ioi
    refine mem_interior.2 ⟨_, ?_, hopen, ⟨by simpa using hδ, hr⟩⟩
    rintro ⟨v, s⟩ ⟨hv, hs⟩
    exact hR_ball v v.2 (by simpa using hv) s (le_of_lt hs)
  -- The origin itself is not interior, since `K` stays above `0` on the zero fiber.
  have h0 : ((0 : V), (0 : ℝ)) ∉ interior K := by
    intro h
    have hcont : Continuous fun r : ℝ ↦ ((0 : V), r) := by fun_prop
    have hev : ∀ᶠ r in nhds (0 : ℝ), ((0 : V), r) ∈ K :=
      hcont.continuousAt.eventually (mem_interior_iff_mem_nhds.1 h)
    obtain ⟨ε, hε, hball⟩ := Metric.eventually_nhds_iff.1 hev
    have hmem : ((0 : V), -(ε / 2)) ∈ K := by
      refine hball ?_
      rw [Real.dist_eq, sub_zero, abs_neg, abs_of_pos (by linarith)]
      linarith
    have hnonneg : 0 ≤ -(ε / 2) := hR_zero _ (by simpa [K] using hmem)
    linarith
  obtain ⟨ℓ, hℓ⟩ := geometric_hahn_banach_open_point hK_convex.interior isOpen_interior h0
  have hℓ0 : ℓ ((0 : V), (0 : ℝ)) = 0 := map_zero ℓ
  -- By density of the interior, the separating functional is nonpositive on all of `K`.
  have hℓK : ∀ q ∈ K, ℓ q ≤ 0 := by
    intro q hq
    have hq_closure : q ∈ closure (interior K) := by
      rw [hK_convex.closure_interior_eq_closure_of_nonempty_interior
        ⟨_, hK_int (M + 1) (by linarith)⟩]
      exact subset_closure hq
    exact
      closure_minimal (fun a ha ↦ (hℓ a ha).le.trans_eq hℓ0)
        (isClosed_le ℓ.continuous continuous_const) hq_closure
  -- The functional is non-vertical: its slope in the `ℝ` direction is negative.
  have hsplit : ∀ (v : V) (r : ℝ), ℓ (v, r) = ℓ (v, 0) + r * ℓ ((0 : V), (1 : ℝ)) := by
    intro v r
    have hvr : ((v, r) : V × ℝ) = (v, 0) + r • ((0 : V), (1 : ℝ)) := by ext <;> simp
    rw [hvr, map_add, map_smul, smul_eq_mul]
  have hslope : ℓ ((0 : V), (1 : ℝ)) < 0 := by
    have hr := hℓ _ (hK_int (|M| + 1) (by linarith [le_abs_self M]))
    rw [hℓ0, hsplit, hℓ0, zero_add] at hr
    exact neg_of_mul_neg_right hr (by positivity)
  -- Normalize the functional and represent its restriction to `V` by a vector.
  let φ : StrongDual ℝ V :=
    (-ℓ ((0 : V), (1 : ℝ)))⁻¹ • ℓ.comp (ContinuousLinearMap.inl ℝ V ℝ)
  refine ⟨((InnerProductSpace.toDual ℝ V).symm φ : V), ?_⟩
  rintro ⟨v, r⟩ hq
  have hvV : v ∈ V := hR_sub _ hq
  have hle : ℓ ((⟨v, hvV⟩ : V), r) ≤ 0 := hℓK (⟨v, hvV⟩, r) hq
  rw [hsplit] at hle
  have hinner : ⟪v, (((InnerProductSpace.toDual ℝ V).symm φ : V) : H)⟫_ℝ = φ ⟨v, hvV⟩ := by
    rw [real_inner_comm]
    exact InnerProductSpace.toDual_symm_apply (𝕜 := ℝ) (x := (⟨v, hvV⟩ : V)) (y := φ)
  have hφ : φ ⟨v, hvV⟩ = (-ℓ ((0 : V), (1 : ℝ)))⁻¹ * ℓ ((⟨v, hvV⟩ : V), (0 : ℝ)) := rfl
  change ⟪v, (((InnerProductSpace.toDual ℝ V).symm φ : V) : H)⟫_ℝ ≤ r
  rw [hinner, hφ, inv_mul_le_iff₀ (by linarith)]
  linarith

/-- Helper for Proposition 15 13 and Theorem 15 23: adding two Fenchel--Young inequalities whose
pairings cancel gives weak duality in `EReal`. -/
private lemma neg_add_le_add_of_coe_le_add
    {a b c d : EReal} {r s : ℝ} (ha : a ≠ ⊥) (hb : b ≠ ⊥) (hc : c ≠ ⊥) (hd : d ≠ ⊥)
    (hrs : r + s = 0) (hab : (r : EReal) ≤ a + b) (hcd : (s : EReal) ≤ c + d) :
    -(a + c) ≤ b + d := by
  rcases eq_or_ne a ⊤ with rfl | ha'
  · simp [EReal.top_add_of_ne_bot hc]
  rcases eq_or_ne c ⊤ with rfl | hc'
  · simp [EReal.add_top_of_ne_bot ha]
  rcases eq_or_ne b ⊤ with rfl | hb'
  · simp [EReal.top_add_of_ne_bot hd]
  rcases eq_or_ne d ⊤ with rfl | hd'
  · simp [EReal.add_top_of_ne_bot hb]
  lift a to ℝ using ⟨ha', ha⟩
  lift b to ℝ using ⟨hb', hb⟩
  lift c to ℝ using ⟨hc', hc⟩
  lift d to ℝ using ⟨hd', hd⟩
  norm_cast at hab hcd ⊢
  linarith

section CompositeCertificate

variable {K : Type v} [NormedAddCommGroup K] [InnerProductSpace ℝ K] [CompleteSpace K]

/-- Under the Attouch--Brézis condition `0 ∈ sri (dom g - L '' dom f)`, every real lower bound `m`
of `f + g ∘ L` is certified by a vector `v` with `⟪y - L x, v⟫ ≤ f x + g y - m` for all `x ∈ dom f`
and `y ∈ dom g`. -/
theorem exists_inner_sub_le_of_zero_mem_sri_sub_image_effectiveDomain
    (f : H → Set.Ioi (⊥ : EReal)) (hf : f ∈ Γ₀(H)) (g : K → Set.Ioi (⊥ : EReal)) (hg : g ∈ Γ₀(K))
    (L : H →L[ℝ] K) (hsri : (0 : K) ∈ sri (effectiveDomain g - L '' effectiveDomain f)) {m : ℝ}
    (hm : ∀ x ∈ effectiveDomain f, L x ∈ effectiveDomain g →
      m ≤ (f x : EReal).toReal + (g (L x) : EReal).toReal) :
    ∃ v : K, ∀ x ∈ effectiveDomain f, ∀ y ∈ effectiveDomain g,
      ⟪y - L x, v⟫_ℝ ≤ (f x : EReal).toReal + (g y : EReal).toReal - m := by
  have hF : _root_.ConvexOn ℝ (effectiveDomain f) (fun x ↦ (f x : EReal).toReal) :=
    hf.2.toReal_convexOn_effectiveDomain
  have hG : _root_.ConvexOn ℝ (effectiveDomain g) (fun y ↦ (g y : EReal).toReal) :=
    hg.2.toReal_convexOn_effectiveDomain
  have hLF : Convex ℝ (L '' effectiveDomain f) := hF.1.linear_image (L : H →ₗ[ℝ] K)
  obtain ⟨⟨y₀, hy₀, _, ⟨x₀, hx₀, rfl⟩, hxy₀⟩, hcone⟩ := Set.mem_strongRelativeInterior_iff.1 hsri
  obtain rfl : y₀ = L x₀ := sub_eq_zero.1 hxy₀
  rw [Set.sub_singleton] at hcone
  simp only [sub_zero, Set.image_id'] at hcone
  -- The regularity condition says that `cone (dom g - L '' dom f)` is a closed subspace `V`.
  let V : Submodule ℝ K :=
    (Submodule.span ℝ (effectiveDomain g - L '' effectiveDomain f)).topologicalClosure
  have hV_closed : IsClosed (V : Set K) := Submodule.isClosed_topologicalClosure _
  have hV_cone : ∀ w ∈ V, ∃ r : ℝ, 0 < r ∧
      w ∈ r • (effectiveDomain g - L '' effectiveDomain f) := by
    intro w hw
    have hw' : w ∈ cone (effectiveDomain g - L '' effectiveDomain f) := by
      rw [hcone]
      exact hw
    exact (ConvexCone.mem_hull_of_convex (hG.1.sub hLF)).1 hw'
  have hsub_V : ∀ x ∈ effectiveDomain f, ∀ y ∈ effectiveDomain g, y - L x ∈ V := fun x hx y hy ↦
    Submodule.le_topologicalClosure _
      (Submodule.subset_span (Set.sub_mem_sub hy (Set.mem_image_of_mem L hx)))
  -- Baire: a ball of `V` consists of differences `y - L x` with `f x` and `g y` uniformly bounded.
  obtain ⟨N, δ, hδ, hball⟩ :=
    exists_ball_subset_of_absorbing_of_monotone V hV_closed
      (fun n ↦ boundedSublevel g n - L '' boundedSublevel f n)
      (fun n ↦ isClosed_sub_image_of_isBounded_of_isClosed_of_convex
        (isBounded_boundedSublevel f n) (isClosed_boundedSublevel hf n)
        (convex_boundedSublevel hf n) (isBounded_boundedSublevel g n)
        (isClosed_boundedSublevel hg n) (convex_boundedSublevel hg n) L)
      (fun n ↦ (convex_boundedSublevel hg n).sub
        ((convex_boundedSublevel hf n).linear_image (L : H →ₗ[ℝ] K)))
      (fun a b hab ↦ Set.sub_subset_sub (monotone_boundedSublevel g hab)
        (Set.image_mono (monotone_boundedSublevel f hab)))
      (by
        obtain ⟨a, ha⟩ := exists_mem_boundedSublevel hx₀
        obtain ⟨b, hb⟩ := exists_mem_boundedSublevel hy₀
        exact ⟨max a b, L x₀, monotone_boundedSublevel g (le_max_right a b) hb, L x₀,
          Set.mem_image_of_mem L (monotone_boundedSublevel f (le_max_left a b) ha),
          sub_self (L x₀)⟩)
      (by
        intro w hw
        obtain ⟨r, hr, _, ⟨y, hy, _, ⟨x, hx, rfl⟩, rfl⟩, rfl⟩ := hV_cone w hw
        obtain ⟨a, ha⟩ := exists_mem_boundedSublevel hx
        obtain ⟨b, hb⟩ := exists_mem_boundedSublevel hy
        refine ⟨max a b, r⁻¹, inv_pos.2 hr, ?_⟩
        change r⁻¹ • r • (y - L x) ∈ _
        rw [inv_smul_smul₀ hr.ne']
        exact Set.sub_mem_sub (monotone_boundedSublevel g (le_max_right a b) hb)
          (Set.mem_image_of_mem L (monotone_boundedSublevel f (le_max_left a b) ha)))
  -- Separate the epigraph of the value function from the origin.
  let R : Set (K × ℝ) :=
    {q | ∃ x ∈ effectiveDomain f, ∃ y ∈ effectiveDomain g,
      q.1 = y - L x ∧ (f x : EReal).toReal + (g y : EReal).toReal - m ≤ q.2}
  obtain ⟨v, hv⟩ :=
    exists_inner_le_of_convex_of_ball V hV_closed R
      (by
        rintro ⟨w₁, r₁⟩ ⟨x₁, hx₁, y₁, hy₁, hw₁, hr₁⟩ ⟨w₂, r₂⟩ ⟨x₂, hx₂, y₂, hy₂, hw₂, hr₂⟩
          a b ha hb hab
        refine ⟨a • x₁ + b • x₂, hF.1 hx₁ hx₂ ha hb hab, a • y₁ + b • y₂,
          hG.1 hy₁ hy₂ ha hb hab, ?_, ?_⟩
        · dsimp only at hw₁ hw₂
          change a • w₁ + b • w₂ = _
          rw [hw₁, hw₂, map_add, map_smul, map_smul]
          module
        · have hf_le := hF.2 hx₁ hx₂ ha hb hab
          have hg_le := hG.2 hy₁ hy₂ ha hb hab
          simp only [smul_eq_mul] at hf_le hg_le
          dsimp only at hr₁ hr₂
          change _ ≤ a * r₁ + b * r₂
          have h₁ := mul_le_mul_of_nonneg_left hr₁ ha
          have h₂ := mul_le_mul_of_nonneg_left hr₂ hb
          have hm_split : m = a * m + b * m := by rw [← add_mul, hab, one_mul]
          linarith)
      (by
        rintro ⟨w, r⟩ ⟨x, hx, y, hy, hw, -⟩
        dsimp only at hw ⊢
        rw [hw]
        exact hsub_V x hx y hy)
      (by
        rintro r ⟨x, hx, y, hy, hxy, hr⟩
        obtain rfl : y = L x := sub_eq_zero.1 hxy.symm
        dsimp only at hr
        linarith [hm x hx hy])
      (M := 2 * (N : ℝ) - m) hδ
      (by
        intro w hw hwδ r hr
        obtain ⟨y, hy, _, ⟨x, hx, rfl⟩, hxy⟩ := hball w hw hwδ
        refine ⟨x, mem_effectiveDomain_of_mem_boundedSublevel hx, y,
          mem_effectiveDomain_of_mem_boundedSublevel hy, hxy.symm, ?_⟩
        change _ ≤ r
        linarith [toReal_le_of_mem_boundedSublevel hx, toReal_le_of_mem_boundedSublevel hy])
  exact ⟨v, fun x hx y hy ↦ hv (y - L x, _) ⟨x, hx, y, hy, rfl, le_rfl⟩⟩

/-- Fenchel--Rockafellar attainment from certificates: if the problem `f + g ∘ L` is feasible and
each of its real lower bounds `m` is certified by a vector `v` with `⟪y - L x, v⟫ ≤ f x + g y - m`,
then the dual objective `v ↦ f^*(-L^* v) + g^*(v)` attains `- primalOptimalValue f (g ∘ L)`. -/
theorem exists_mem_argmin_compositeDual_eq_neg_primalOptimalValue_of_inner_sub_le
    (f : H → Set.Ioi (⊥ : EReal)) (g : K → Set.Ioi (⊥ : EReal)) (L : H →L[ℝ] K) {x₀ : H}
    (hx₀f : x₀ ∈ effectiveDomain f) (hx₀g : L x₀ ∈ effectiveDomain g)
    (hcert : ∀ m : ℝ,
      (∀ x ∈ effectiveDomain f, L x ∈ effectiveDomain g →
        m ≤ (f x : EReal).toReal + (g (L x) : EReal).toReal) →
      ∃ v : K, ∀ x ∈ effectiveDomain f, ∀ y ∈ effectiveDomain g,
        ⟪y - L x, v⟫_ℝ ≤ (f x : EReal).toReal + (g y : EReal).toReal - m) :
    ∃ v ∈ Argmin (fun w : K ↦ f.asEReal∗ (-(L.adjoint w)) + g.asEReal∗ w),
      primalOptimalValue f (g ∘ L) = -(f.asEReal∗ (-(L.adjoint v)) + g.asEReal∗ v) := by
  have hf_proper : IsProper f.asEReal := ⟨fun x ↦ ne_of_gt (f x).2, x₀, hx₀f⟩
  have hg_proper : IsProper g.asEReal := ⟨fun y ↦ ne_of_gt (g y).2, L x₀, hx₀g⟩
  -- Weak duality: two Fenchel--Young inequalities whose pairings cancel.
  have hweak : ∀ w : K, -primalOptimalValue f (g ∘ L) ≤
      f.asEReal∗ (-(L.adjoint w)) + g.asEReal∗ w := by
    intro w
    rw [EReal.neg_le, primalOptimalValue_eq_iInf_primalObjective]
    refine le_iInf fun x ↦ ?_
    rw [EReal.neg_le, primalObjective_apply]
    refine
      neg_add_le_add_of_coe_le_add (hf_proper.1 x)
        (conjugate_ne_bot_of_isProper hf_proper (-(L.adjoint w))) (hg_proper.1 (L x))
        (conjugate_ne_bot_of_isProper hg_proper w) ?_
        (fenchel_young_inequality hf_proper x (-(L.adjoint w)))
        (fenchel_young_inequality hg_proper (L x) w)
    rw [inner_neg_right, ContinuousLinearMap.adjoint_inner_right, neg_add_cancel]
  -- Hence it is enough to find `v` with dual value at most `- primalOptimalValue`.
  suffices h : ∃ v : K, f.asEReal∗ (-(L.adjoint v)) + g.asEReal∗ v ≤
      -primalOptimalValue f (g ∘ L) by
    obtain ⟨v, hv⟩ := h
    refine ⟨v, mem_argmin_iff.2 fun w _ ↦ hv.trans (hweak w), ?_⟩
    rw [le_antisymm hv (hweak v), neg_neg]
  have hle : ∀ x, primalOptimalValue f (g ∘ L) ≤ (f x : EReal) + (g (L x) : EReal) := fun x ↦ by
    rw [primalOptimalValue_eq_iInf_primalObjective]
    exact iInf_le (primalObjective f (g ∘ L)) x
  -- If the primal value is `-∞`, every dual vector works.
  rcases eq_or_ne (primalOptimalValue f (g ∘ L)) ⊥ with hbot | hbot
  · exact ⟨0, by rw [hbot, EReal.neg_bot]; exact le_top⟩
  have htop : primalOptimalValue f (g ∘ L) ≠ ⊤ :=
    ne_of_lt ((hle x₀).trans_lt (EReal.add_lt_top (ne_of_lt hx₀f) (ne_of_lt hx₀g)))
  obtain ⟨m, hm⟩ : ∃ m : ℝ, primalOptimalValue f (g ∘ L) = (m : EReal) :=
    ⟨(primalOptimalValue f (g ∘ L)).toReal, (EReal.coe_toReal htop hbot).symm⟩
  obtain ⟨v, hv⟩ := hcert m (by
    intro x hxf hxg
    have hx := hle x
    rw [hm, ← coe_toReal_of_mem_effectiveDomain hxf, ← coe_toReal_of_mem_effectiveDomain hxg] at hx
    exact_mod_cast hx)
  refine ⟨v, ?_⟩
  rw [hm]
  -- First bound `f^*(-L^* v)` by a real number for each `y ∈ dom g`.
  have hfv : ∀ y ∈ effectiveDomain g,
      f.asEReal∗ (-(L.adjoint v)) ≤ (((g y : EReal).toReal - m - ⟪y, v⟫_ℝ : ℝ) : EReal) := by
    intro y hy
    rw [conjugate_apply]
    refine iSup_le fun x ↦ ?_
    by_cases hx : x ∈ effectiveDomain f
    · rw [Function.asEReal_apply, ← coe_toReal_of_mem_effectiveDomain hx, ← EReal.coe_sub,
        EReal.coe_le_coe_iff, inner_neg_right, ContinuousLinearMap.adjoint_inner_right]
      have hxy := hv x hx y hy
      rw [inner_sub_left] at hxy
      linarith
    · have hxtop : (f x : EReal) = ⊤ := not_lt_top_iff.1 hx
      simp [hxtop]
  have hfv_top : f.asEReal∗ (-(L.adjoint v)) ≠ ⊤ :=
    ne_of_lt ((hfv (L x₀) hx₀g).trans_lt (EReal.coe_lt_top _))
  obtain ⟨a, ha⟩ : ∃ a : ℝ, f.asEReal∗ (-(L.adjoint v)) = (a : EReal) :=
    ⟨(f.asEReal∗ (-(L.adjoint v))).toReal,
      (EReal.coe_toReal hfv_top (conjugate_ne_bot_of_isProper hf_proper _)).symm⟩
  -- Then bound `g^*(v)` by `- m - f^*(-L^* v)`.
  have hgv : g.asEReal∗ v ≤ ((-m - a : ℝ) : EReal) := by
    rw [conjugate_apply]
    refine iSup_le fun y ↦ ?_
    by_cases hy : y ∈ effectiveDomain g
    · have hay := hfv y hy
      rw [ha, EReal.coe_le_coe_iff] at hay
      rw [Function.asEReal_apply, ← coe_toReal_of_mem_effectiveDomain hy, ← EReal.coe_sub,
        EReal.coe_le_coe_iff]
      linarith
    · have hytop : (g y : EReal) = ⊤ := not_lt_top_iff.1 hy
      simp [hytop]
  calc
    f.asEReal∗ (-(L.adjoint v)) + g.asEReal∗ v ≤ (a : EReal) + ((-m - a : ℝ) : EReal) := by
      rw [ha]
      gcongr
    _ = -(m : EReal) := by
      rw [← EReal.coe_add, ← EReal.coe_neg]
      congr 1
      ring

end CompositeCertificate

/-- Shared owner for Proposition 15 13 and Theorem 15 23: under the same-space Attouch--Brézis
regularity hypothesis, the Fenchel dual objective attains `- primalOptimalValue`. -/
theorem exists_mem_argmin_fenchelDualObjective_eq_neg_primalOptimalValue_of_zero_mem_sri_sub_effectiveDomain_shared
    (f g : H → Set.Ioi (⊥ : EReal)) (hf : f ∈ Γ₀(H)) (hg : g ∈ Γ₀(H))
    (hsri : (0 : H) ∈ sri (effectiveDomain f - effectiveDomain g)) :
    ∃ u ∈ Argmin (fenchelDualObjective f g),
      primalOptimalValue f g = -(fenchelDualObjective f g u) := by
  obtain ⟨x₀, hx₀f, y₀, hy₀g, hxy₀⟩ := (Set.mem_strongRelativeInterior_iff.1 hsri).1
  obtain rfl : x₀ = y₀ := sub_eq_zero.1 hxy₀
  -- This is the composite statement for `L = Id`; its certificates come from the regularity
  -- condition, with the roles of `f` and `g` exchanged.
  obtain ⟨u, hu, hvalue⟩ :=
    exists_mem_argmin_compositeDual_eq_neg_primalOptimalValue_of_inner_sub_le f g
      (ContinuousLinearMap.id ℝ H) hx₀f hy₀g (by
        intro m hm
        obtain ⟨u, hu⟩ :=
          exists_inner_sub_le_of_zero_mem_sri_sub_image_effectiveDomain g hg f hf
            (ContinuousLinearMap.id ℝ H) (by simpa using hsri) (m := m) (by
              intro x hxg hxf
              have h := hm x hxf hxg
              change m ≤ (g x : EReal).toReal + (f x : EReal).toReal
              change m ≤ (f x : EReal).toReal + (g x : EReal).toReal at h
              linarith)
        refine ⟨-u, fun x hx y hy ↦ ?_⟩
        have h := hu y hy x hx
        change ⟪x - y, u⟫_ℝ ≤ (g y : EReal).toReal + (f x : EReal).toReal - m at h
        change ⟪y - x, -u⟫_ℝ ≤ (f x : EReal).toReal + (g y : EReal).toReal - m
        rw [inner_neg_right, ← inner_neg_left, neg_sub]
        linarith)
  have hadj : (ContinuousLinearMap.id ℝ H).adjoint = ContinuousLinearMap.id ℝ H := by
    ext x
    refine ext_inner_right ℝ fun y ↦ ?_
    rw [ContinuousLinearMap.adjoint_inner_left]
    rfl
  rw [hadj] at hu hvalue
  exact ⟨u, hu, hvalue⟩

end FenchelDuality

end ERealFunction
