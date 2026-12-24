/-
Authors: Yifan Bai, Zichen Wang, Zaiwen Wen
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: optpku/ReasBook@27b1884b425e21534fa998f6ea571f578671cc34:ReasBook/Books/ConvexAnalysisMonotoneOperators_BauschkeCombettes_2017/README.md (Contributors).
-/

import ConvexAnalysisMonotoneOperators_BauschkeCombettes_2017.Chap12.Definition_12_1
import ConvexAnalysisMonotoneOperators_BauschkeCombettes_2017.Chap01.Text_1_0_12
import ConvexAnalysisMonotoneOperators_BauschkeCombettes_2017.Chap09.Proposition_9_30
import ConvexAnalysisMonotoneOperators_BauschkeCombettes_2017.Chap09.Proposition_9_18
import ConvexAnalysisMonotoneOperators_BauschkeCombettes_2017.Chap13.Corollary_13_38
import ConvexAnalysisMonotoneOperators_BauschkeCombettes_2017.Chap13.Proposition_13_24
import ConvexAnalysisMonotoneOperators_BauschkeCombettes_2017.Chap16.Definition_16_1
import ConvexAnalysisMonotoneOperators_BauschkeCombettes_2017.Chap16.Proposition_16_4
import ConvexAnalysisMonotoneOperators_BauschkeCombettes_2017.Chap16.Proposition_16_6
import ConvexAnalysisMonotoneOperators_BauschkeCombettes_2017.Chap16.Proposition_16_10
import ConvexAnalysisMonotoneOperators_BauschkeCombettes_2017.Chap03.Corollary_3_24
import ConvexAnalysisMonotoneOperators_BauschkeCombettes_2017.Chap16.Proposition_16_42
import ConvexAnalysisMonotoneOperators_BauschkeCombettes_2017.Chap16.Corollary_16_30
import ConvexAnalysisMonotoneOperators_BauschkeCombettes_2017.Chap16.Proposition_16_61
import ConvexAnalysisMonotoneOperators_BauschkeCombettes_2017.Chap13.Proposition_13_45
import ConvexAnalysisMonotoneOperators_BauschkeCombettes_2017.Chap16.Remark_16_28
import ConvexAnalysisMonotoneOperators_BauschkeCombettes_2017.Chap07.Exercise_7_2
import ConvexAnalysisMonotoneOperators_BauschkeCombettes_2017.Chap02.Example_2_32_2
import ConvexAnalysisMonotoneOperators_BauschkeCombettes_2017.Chap06.Definition_6_9
import ConvexAnalysisMonotoneOperators_BauschkeCombettes_2017.Chap03.Example_3_41
import ConvexAnalysisMonotoneOperators_BauschkeCombettes_2017.Chap13.Example_13_5
import ConvexAnalysisMonotoneOperators_BauschkeCombettes_2017.Chap13.Proposition_13_23
import ConvexAnalysisMonotoneOperators_BauschkeCombettes_2017.Chap13.Example_13_43
import ConvexAnalysisMonotoneOperators_BauschkeCombettes_2017.Chap16.Proposition_16_33
import ConvexAnalysisMonotoneOperators_BauschkeCombettes_2017.Chap15.Proposition_15_7
import ConvexAnalysisMonotoneOperators_BauschkeCombettes_2017.Chap15.Proposition_15_22
import ConvexAnalysisMonotoneOperators_BauschkeCombettes_2017.Chap01.Lemma_1_32
import ConvexAnalysisMonotoneOperators_BauschkeCombettes_2017.Chap09.Corollary_9_10

open scoped EuclideanSpace InnerProductSpace Pointwise lp

universe u

namespace ERealFunction

noncomputable section

section SubdifferentialCalculus

variable {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

omit [CompleteSpace H] in
/-- Helper for Remark 16.46: a subgradient point of a `Γ₀(H)` function lies in the domain of its
Fenchel conjugate. -/
theorem mem_dom_conjugate_of_mem_subdifferential
    {F : H → Set.Ioi (⊥ : EReal)} (hF : F ∈ Γ₀(H)) {x u : H}
    (hu : u ∈ (∂ F) x) :
    u ∈ dom (F.asEReal∗) := by
  -- A Fenchel--Young contact at `(x,u)` rules out the value `+∞` for `F* u`.
  rw [mem_dom_iff]
  exact lt_top_iff_ne_top.mpr
    (conjugate_value_ne_top_of_mem_subdifferential F hF.2.nonempty hu)

omit [CompleteSpace H] in
/-- Helper for Remark 16.46: a subgradient of a `Γ₀(H)` owner can only occur at a finite base
point of that owner. -/
theorem mem_effectiveDomain_of_mem_subdifferential_local
    {F : H → Set.Ioi (⊥ : EReal)} (hF : F ∈ Γ₀(H)) {x u : H}
    (hu : u ∈ (∂ F) x) :
    x ∈ effectiveDomain F := by
  rcases hF.2.nonempty with ⟨y, hy⟩
  -- Test the subgradient inequality at one finite point to rule out `F x = ⊤`.
  by_contra hx
  have hx_top : (F x : EReal) = ⊤ := by
    apply le_antisymm le_top
    exact not_lt.mp (by simpa [mem_effectiveDomain_iff] using hx)
  have hy_top : (F y : EReal) ≠ ⊤ := ne_of_lt (mem_effectiveDomain_iff.mp hy)
  have hxy : (⊤ : EReal) ≤ (F y : EReal) := by
    have hxy' : (⟪y - x, u⟫_ℝ : EReal) + (F x : EReal) ≤ (F y : EReal) :=
      (mem_subdifferential_iff (f := F) (x := x) (u := u)).1 hu y
    rw [hx_top] at hxy'
    simpa using hxy'
  exact hy_top (le_antisymm le_top hxy)

/-- Helper for Remark 16.46: Corollary 16.30 rewrites subgradients of a `Γ₀(H)` conjugate back to
subgradients of the original function. -/
theorem mem_subdifferential_gammaZeroConjugate_iff
    {F : H → Set.Ioi (⊥ : EReal)} (hF : F ∈ Γ₀(H)) {x u : H} :
    x ∈ (∂ (F∗[hF])) u ↔ u ∈ (∂ F) x := by
  -- The conjugate subdifferential is exactly the inverse graph of `∂ F`.
  rw [← inverse_subdifferential_eq_subdifferential_gammaZeroConjugate F hF]
  exact SetValuedOperator.mem_inverse_iff (∂ F) u x

/-- Helper for Remark 16.46: the conjugate of `f + g` is the biconjugate of the dual infimal
convolution `f^* □ g^*`. -/
theorem conjugate_pointwiseAdd_eq_biconjugate_infimalConvolution_conjugates_local
    (f g : H → Set.Ioi (⊥ : EReal)) (hf : f ∈ Γ₀(H)) (hg : g ∈ Γ₀(H)) :
    (f + g).asEReal∗ = (((f∗[hf]) □ (g∗[hg])) : H → EReal)∗∗ := by
  have hconj_f : (f∗[hf]).asEReal = f.asEReal∗ := by
    funext u
    simp [Function.asEReal]
  have hconj_g : (g∗[hg]).asEReal = g.asEReal∗ := by
    funext u
    simp [Function.asEReal]
  have hconj :
      ((((f∗[hf]) □ (g∗[hg])) : H → EReal)∗) = (f + g).asEReal := by
    calc
      ((((f∗[hf]) □ (g∗[hg])) : H → EReal)∗)
          = (f∗[hf]).asEReal∗ + (g∗[hg]).asEReal∗ := by
              exact conjugate_infimalConvolution_eq (f∗[hf]) (g∗[hg])
      _ = f.asEReal∗∗ + g.asEReal∗∗ := by rw [hconj_f, hconj_g]
      _ = f.asEReal + g.asEReal := by
            rw [biconjugate_eq_of_mem_gammaZero hf, biconjugate_eq_of_mem_gammaZero hg]
      _ = (f + g).asEReal := by
            funext x
            simp [Function.asEReal_apply]
  -- Conjugating the dual identity once more gives the advertised biconjugate formula.
  simpa using congrArg conjugate hconj.symm

/-- Helper for Remark 16.46: Proposition 15.1 rewrites the conjugate of `f + g` as the lower
semicontinuous convex envelope of `f^* □ g^*`. -/
theorem conjugate_pointwiseAdd_eq_lscConvexEnvelope_infimalConvolution_conjugates_local
    (f g : H → Set.Ioi (⊥ : EReal)) (hf : f ∈ Γ₀(H)) (hg : g ∈ Γ₀(H))
    (hdom : (effectiveDomain f ∩ effectiveDomain g).Nonempty) :
    (f + g).asEReal∗ =
      lowerSemicontinuousConvexEnvelope (((f∗[hf]) □ (g∗[hg])) : H → EReal) := by
  let F : H → EReal := (((f∗[hf]) □ (g∗[hg])) : H → EReal)
  have hconj : F∗ = (f + g).asEReal := by
    calc
      F∗ = (f∗[hf]).asEReal∗ + (g∗[hg]).asEReal∗ := by
            simpa [F] using conjugate_infimalConvolution_eq (f∗[hf]) (g∗[hg])
      _ = f.asEReal∗∗ + g.asEReal∗∗ := by
            simp
      _ = f.asEReal + g.asEReal := by
            rw [biconjugate_eq_of_mem_gammaZero hf, biconjugate_eq_of_mem_gammaZero hg]
      _ = (f + g).asEReal := by
            funext x
            simp [Function.asEReal_apply]
  have hdom_conj : (dom F∗).Nonempty := by
    -- A finite primal point of `f + g` gives a point in the conjugate domain of `F`.
    have hfg : f + g ∈ Γ₀(H) := pointwiseAdd_mem_gammaZero f g hf hg hdom
    rcases hfg.2.nonempty with ⟨u, hu⟩
    refine ⟨u, ?_⟩
    rw [hconj]
    simpa [effectiveDomain, dom] using hu
  -- Rewrite through the local biconjugate identity, then use the general Chapter 13 envelope API.
  calc
    (f + g).asEReal∗ = F∗∗ := by
      simpa [F] using
        conjugate_pointwiseAdd_eq_biconjugate_infimalConvolution_conjugates_local f g hf hg
    _ = lowerSemicontinuousConvexEnvelope F := by
          simpa [F] using
            biconjugate_eq_lowerSemicontinuousConvexEnvelope_of_dom_conjugate_nonempty
              F hdom_conj
    _ = lowerSemicontinuousConvexEnvelope (((f∗[hf]) □ (g∗[hg])) : H → EReal) := by
          rfl

omit [CompleteSpace H] in
/-- Helper for Remark 16.46: once the active dual equality is written with an exact split
`f^* y + g^* (u - y)`, the two component Fenchel--Young equalities separate and recover the
subgradients of `f` and `g` at the same primal point `x`. -/
theorem component_subgradients_of_exact_dual_split
    {f g : H → Set.Ioi (⊥ : EReal)}
    (hf : f ∈ Γ₀(H)) (hg : g ∈ Γ₀(H))
    {x u y : H}
    (hsplit :
      ((f x : EReal) + (g x : EReal)) +
          (f.asEReal∗ y + g.asEReal∗ (u - y)) =
        ((inner ℝ x u : ℝ) : EReal)) :
    y ∈ (∂ f) x ∧ u - y ∈ (∂ g) x := by
  -- The conjugate terms are never `-∞` because `Γ₀(H)` functions have nonempty effective domains.
  have hc_bot : f.asEReal∗ y ≠ ⊥ :=
    conjugate_ne_bot_of_effectiveDomain_nonempty hf.2.nonempty y
  have hd_bot : g.asEReal∗ (u - y) ≠ ⊥ :=
    conjugate_ne_bot_of_effectiveDomain_nonempty hg.2.nonempty (u - y)
  have hab_bot : (f x : EReal) + (g x : EReal) ≠ ⊥ := by
    refine ne_of_gt ?_
    exact EReal.bot_lt_add_iff.2 ⟨(f x).2, (g x).2⟩
  have hcd_bot : f.asEReal∗ y + g.asEReal∗ (u - y) ≠ ⊥ := by
    refine ne_of_gt ?_
    exact EReal.bot_lt_add_iff.2
      ⟨bot_lt_iff_ne_bot.mpr hc_bot, bot_lt_iff_ne_bot.mpr hd_bot⟩
  have hsum_top :
      ((f x : EReal) + (g x : EReal)) +
          (f.asEReal∗ y + g.asEReal∗ (u - y)) ≠ ⊤ := by
    intro htop
    exact EReal.coe_ne_top (inner ℝ x u : ℝ) (hsplit.symm.trans htop)
  have hsum_top_parts :=
    (EReal.add_ne_top_iff_ne_top₂ hab_bot hcd_bot).1 hsum_top
  have hab_top : (f x : EReal) + (g x : EReal) ≠ ⊤ := hsum_top_parts.1
  have hcd_top : f.asEReal∗ y + g.asEReal∗ (u - y) ≠ ⊤ := hsum_top_parts.2
  have hab_top_parts :=
    (EReal.add_ne_top_iff_ne_top₂ (ne_of_gt (f x).2) (ne_of_gt (g x).2)).1 hab_top
  have hcd_top_parts :=
    (EReal.add_ne_top_iff_ne_top₂ hc_bot hd_bot).1 hcd_top
  have ha_top : (f x : EReal) ≠ ⊤ := hab_top_parts.1
  have hb_top : (g x : EReal) ≠ ⊤ := hab_top_parts.2
  have hc_top : f.asEReal∗ y ≠ ⊤ := hcd_top_parts.1
  have hd_top : g.asEReal∗ (u - y) ≠ ⊤ := hcd_top_parts.2
  have hac_top : (f x : EReal) + f.asEReal∗ y ≠ ⊤ :=
    EReal.add_ne_top ha_top hc_top
  have hbd_top : (g x : EReal) + g.asEReal∗ (u - y) ≠ ⊤ :=
    EReal.add_ne_top hb_top hd_top
  have hac_bot : (f x : EReal) + f.asEReal∗ y ≠ ⊥ := by
    refine ne_of_gt ?_
    exact EReal.bot_lt_add_iff.2 ⟨(f x).2, bot_lt_iff_ne_bot.mpr hc_bot⟩
  have hbd_bot : (g x : EReal) + g.asEReal∗ (u - y) ≠ ⊥ := by
    refine ne_of_gt ?_
    exact EReal.bot_lt_add_iff.2 ⟨(g x).2, bot_lt_iff_ne_bot.mpr hd_bot⟩
  -- Fenchel--Young gives the component lower bounds.
  have hfy_f :
      ((inner ℝ x y : ℝ) : EReal) ≤
        (f x : EReal) + f.asEReal∗ y :=
    fenchel_young_inequality (isProper_of_mem_gammaZero hf) x y
  have hfy_g :
      ((inner ℝ x (u - y) : ℝ) : EReal) ≤
        (g x : EReal) + g.asEReal∗ (u - y) :=
    fenchel_young_inequality (isProper_of_mem_gammaZero hg) x (u - y)
  have hfy_f_toReal :
      inner ℝ x y ≤
        (f x : EReal).toReal + (f.asEReal∗ y).toReal := by
    have htmp :=
      EReal.toReal_le_toReal hfy_f (EReal.coe_ne_bot _) hac_top
    rw [EReal.toReal_add ha_top (ne_of_gt (f x).2) hc_top hc_bot] at htmp
    exact htmp
  have hfy_g_toReal :
      inner ℝ x (u - y) ≤
        (g x : EReal).toReal + (g.asEReal∗ (u - y)).toReal := by
    have htmp :=
      EReal.toReal_le_toReal hfy_g (EReal.coe_ne_bot _) hbd_top
    rw [EReal.toReal_add hb_top (ne_of_gt (g x).2) hd_top hd_bot] at htmp
    exact htmp
  -- Convert the displayed equality to `ℝ` so linear arithmetic can isolate each equality case.
  have hsplit_toReal :
      ((f x : EReal).toReal + (g x : EReal).toReal) +
          ((f.asEReal∗ y).toReal + (g.asEReal∗ (u - y)).toReal) =
        inner ℝ x u := by
    have htmp := congrArg EReal.toReal hsplit
    rw [EReal.toReal_add hab_top hab_bot hcd_top hcd_bot,
      EReal.toReal_add ha_top (ne_of_gt (f x).2) hb_top (ne_of_gt (g x).2),
      EReal.toReal_add hc_top hc_bot hd_top hd_bot] at htmp
    exact htmp
  have hpair_real :
      inner ℝ x y + inner ℝ x (u - y) = inner ℝ x u := by
    calc
      inner ℝ x y + inner ℝ x (u - y)
          = inner ℝ x (y + (u - y)) := by
              rw [← inner_add_right]
      _ = inner ℝ x u := by
            congr 1
            abel
  have hcomp_f_toReal :
      (f x : EReal).toReal + (f.asEReal∗ y).toReal = inner ℝ x y := by
    linarith [hfy_f_toReal, hfy_g_toReal, hsplit_toReal, hpair_real]
  have hcomp_g_toReal :
      (g x : EReal).toReal + (g.asEReal∗ (u - y)).toReal =
        inner ℝ x (u - y) := by
    linarith [hfy_f_toReal, hfy_g_toReal, hsplit_toReal, hpair_real]
  have hfy_f_eq :
      (f x : EReal) + f.asEReal∗ y =
        ((inner ℝ x y : ℝ) : EReal) := by
    apply (EReal.toReal_eq_toReal hac_top hac_bot (EReal.coe_ne_top _) (EReal.coe_ne_bot _)).mp
    rw [EReal.toReal_add ha_top (ne_of_gt (f x).2) hc_top hc_bot]
    exact hcomp_f_toReal
  have hfy_g_eq :
      (g x : EReal) + g.asEReal∗ (u - y) =
        ((inner ℝ x (u - y) : ℝ) : EReal) := by
    apply (EReal.toReal_eq_toReal hbd_top hbd_bot (EReal.coe_ne_top _) (EReal.coe_ne_bot _)).mp
    rw [EReal.toReal_add hb_top (ne_of_gt (g x).2) hd_top hd_bot]
    exact hcomp_g_toReal
  -- Read the two exact Fenchel--Young equalities back as subgradient memberships.
  constructor
  · exact
      (mem_subdifferential_iff_fenchel_young_eq f hf.2.nonempty x y).2 hfy_f_eq
  · exact
      (mem_subdifferential_iff_fenchel_young_eq g hg.2.nonempty x (u - y)).2 hfy_g_eq

omit [CompleteSpace H] in
/-- Helper for Remark 16.46: a pointwise attained split of `(f + g)^* u` already suffices to
split the active subgradient `u ∈ ∂ (f + g) x`; no global formula `(f + g)^* = f^* □ g^*` is
needed at this step. -/
theorem subgradientSplit_of_memSubdifferential_pointwiseAdd_of_pointwiseExactValue
    {f g : H → Set.Ioi (⊥ : EReal)}
    (hf : f ∈ Γ₀(H)) (hg : g ∈ Γ₀(H))
    (hdom : (effectiveDomain f ∩ effectiveDomain g).Nonempty)
    {x u y : H} (hu : u ∈ (∂ (f + g)) x)
    (hval :
      (f + g).asEReal∗ u =
        f.asEReal∗ y + g.asEReal∗ (u - y)) :
    u ∈ ((∂ f) + (∂ g)) x := by
  have hfg : f + g ∈ Γ₀(H) := pointwiseAdd_mem_gammaZero f g hf hg hdom
  have hsplit :
      ((f x : EReal) + (g x : EReal)) +
          (f.asEReal∗ y + g.asEReal∗ (u - y)) =
        ((inner ℝ x u : ℝ) : EReal) := by
    -- Corollary 16.30 gives the active Fenchel--Young equality for `u ∈ ∂ (f + g) x`, and the
    -- pointwise attained split rewrites only the conjugate term at `u`.
    have hfy :
        ((f x : EReal) + (g x : EReal)) + (f + g).asEReal∗ u =
          ((inner ℝ x u : ℝ) : EReal) := by
      simpa [pointwiseAdd_apply] using
        (mem_subdifferential_iff_fenchel_young_eq
          (f + g) hfg.2.nonempty x u).1 hu
    calc
      ((f x : EReal) + (g x : EReal)) +
          (f.asEReal∗ y + g.asEReal∗ (u - y))
          = ((f x : EReal) + (g x : EReal)) + (f + g).asEReal∗ u := by
              rw [hval]
      _ = ((inner ℝ x u : ℝ) : EReal) := hfy
  -- The attained four-term contact splits into the two component subgradients at `x`.
  rcases component_subgradients_of_exact_dual_split hf hg hsplit with ⟨hy_f, hy_g⟩
  exact Set.mem_add.2 ⟨y, hy_f, u - y, hy_g, by abel⟩

/-- Helper for Remark 16.46: once the dual equality `(f + g)^* = f^* □ g^*` is available, an
active exact witness for `f^* □ g^*` at `u` turns the Fenchel--Young equality for
`u ∈ ∂ (f + g) x` into the four-term contact needed to split the subgradient. -/
theorem activeFenchelYoungContact_of_mem_subdifferential_and_exactWitness
    {f g : H → Set.Ioi (⊥ : EReal)} (hf : f ∈ Γ₀(H)) (hg : g ∈ Γ₀(H))
    (hdom : (effectiveDomain f ∩ effectiveDomain g).Nonempty)
    {x u y : H} (hu : u ∈ (∂ (f + g)) x)
    (heq :
      (f + g).asEReal∗ =
        ((((f∗[hf]) □ (g∗[hg])) : H → EReal)))
    (hy :
      ((((f∗[hf]) □ (g∗[hg])) : H → EReal) u) =
        f.asEReal∗ y + g.asEReal∗ (u - y)) :
    ((f x : EReal) + (g x : EReal)) +
        (f.asEReal∗ y + g.asEReal∗ (u - y)) =
      ((inner ℝ x u : ℝ) : EReal) := by
  -- Package `f + g` into `Γ₀(H)` so Fenchel--Young applies at the active subgradient point.
  have hfg : f + g ∈ Γ₀(H) := pointwiseAdd_mem_gammaZero f g hf hg hdom
  have hfy :
      ((f x : EReal) + (g x : EReal)) + (f + g).asEReal∗ u =
        ((inner ℝ x u : ℝ) : EReal) := by
    simpa [pointwiseAdd_apply] using
      (mem_subdifferential_iff_fenchel_young_eq
        (f + g) hfg.2.nonempty x u).1 hu
  -- Rewrite the conjugate term through the dual formula and the exact witness.
  calc
    ((f x : EReal) + (g x : EReal)) + (f.asEReal∗ y + g.asEReal∗ (u - y))
        = ((f x : EReal) + (g x : EReal)) +
            ((((f∗[hf]) □ (g∗[hg])) : H → EReal) u) := by
              rw [hy]
    _ = ((f x : EReal) + (g x : EReal)) + (f + g).asEReal∗ u := by
          rw [← heq]
    _ = ((inner ℝ x u : ℝ) : EReal) := hfy

/-- Helper for Remark 16.46: the dual equality `(f + g)^* = f^* □ g^*` together with an active
exact split of `f^* □ g^*` at `u` yields the decomposition `u ∈ (∂ f) x + (∂ g) x`. -/
theorem subgradient_split_of_mem_subdifferential_pointwiseAdd_of_exact
    {f g : H → Set.Ioi (⊥ : EReal)} (hf : f ∈ Γ₀(H)) (hg : g ∈ Γ₀(H))
    (hdom : (effectiveDomain f ∩ effectiveDomain g).Nonempty)
    {x u : H} (hu : u ∈ (∂ (f + g)) x)
    (heq :
      (f + g).asEReal∗ =
        ((((f∗[hf]) □ (g∗[hg])) : H → EReal)))
    (hu_exact : infimalConvolution.ExactAt (f∗[hf]) (g∗[hg]) u) :
    u ∈ ((∂ f) + (∂ g)) x := by
  rcases hu_exact with ⟨y, hy⟩
  -- Rewrite the active Fenchel--Young equality using the exact split produced at `u`.
  have hsplit :
      ((f x : EReal) + (g x : EReal)) +
          (f.asEReal∗ y + g.asEReal∗ (u - y)) =
        ((inner ℝ x u : ℝ) : EReal) :=
    activeFenchelYoungContact_of_mem_subdifferential_and_exactWitness
      hf hg hdom hu heq hy
  -- The four-term contact splits into the two component subgradient memberships.
  rcases component_subgradients_of_exact_dual_split hf hg hsplit with ⟨hy_f, hy_g⟩
  have hu_split : y + (u - y) = u := by
    abel
  exact Set.mem_add.2 ⟨y, hy_f, u - y, hy_g, hu_split⟩

/-- Remark 16.46 (1): if `f, g ∈ Γ₀(H)` with intersecting effective domains and the exact dual
conjugate formula `(f + g)^* = f^* \boxdot g^*` holds, then `∂ (f + g) = ∂ f + ∂ g`.
This is the implication displayed as `(16.39)`; the source then paraphrases it by saying that
`f∗[hf] □ g∗[hg]` is exact on `dom (f + g)^*`. -/
theorem subdifferential_add_eq_add_of_infimalConvolution_exactOn_dom_conjugate
    (f g : H → Set.Ioi (⊥ : EReal)) (hf : f ∈ Γ₀(H)) (hg : g ∈ Γ₀(H))
    (hdom : (effectiveDomain f ∩ effectiveDomain g).Nonempty)
    (hformula : ExactDualInfimalConvolutionFormula hf hg (ContinuousLinearMap.id ℝ H)) :
    (∂ (f + g) : SetValuedOperator H H) = ∂ f + ∂ g := by
  have hdom_id :
      ((ContinuousLinearMap.id ℝ H) '' effectiveDomain f ∩ effectiveDomain g).Nonempty := by
    simpa using hdom
  have hid :
      ContinuousLinearMap.adjointImageSubdifferential (ContinuousLinearMap.id ℝ H) g = ∂ g := by
    ext x u
    simp [ContinuousLinearMap.adjointImageSubdifferential, ContinuousLinearMap.adjointImage]
  simpa [Function.comp, hid] using
    (subdifferential_add_comp_eq_add_adjoint_image_of_conjugate_formula
      hf hg (ContinuousLinearMap.id ℝ H) hdom_id hformula)

/-- Remark 16.46 (2): if `f, g ∈ Γ₀(H)` with intersecting effective domains and
`∂ (f + g) = ∂ f + ∂ g`, then `f∗[hf] □ g∗[hg]` is exact at every point of
`dom ∂ (f + g)^*`. This is the almost converse displayed as `(16.40)`. -/
theorem infimalConvolution_exactAt_on_subdifferentialDom_conjugate_of_subdifferential_add_eq_add
    (f g : H → Set.Ioi (⊥ : EReal)) (hf : f ∈ Γ₀(H)) (hg : g ∈ Γ₀(H))
    (hdom : (effectiveDomain f ∩ effectiveDomain g).Nonempty)
    (hsub : (∂ (f + g) : SetValuedOperator H H) = ∂ f + ∂ g) :
    ∀ ⦃u : H⦄,
      u ∈ SetValuedOperator.dom (∂ ((f + g).asEReal∗)) →
        infimalConvolution.ExactAt (f∗[hf]) (g∗[hg]) u := by
  -- Package `f + g` back into `Γ₀(H)` so Corollary 16.30 can move between primal and dual
  -- subgradients.
  have hfg : f + g ∈ Γ₀(H) := pointwiseAdd_mem_gammaZero f g hf hg hdom
  intro u hu
  rw [SetValuedOperator.mem_dom_iff] at hu
  rcases hu with ⟨x, hx⟩
  have hx_gamma : x ∈ (∂ ((f + g)∗[hfg])) u := by
    rw [mem_subdifferential_iff] at hx ⊢
    intro y
    exact hx y
  have hu_primal : u ∈ (∂ (f + g)) x := by
    exact (mem_subdifferential_gammaZeroConjugate_iff hfg).mp hx_gamma
  -- Rewrite the assumed sum rule at the active primal point and unpack the additive witness.
  have hu_split : u ∈ ((∂ f) + (∂ g)) x := by
    simpa [hsub] using hu_primal
  rcases Set.mem_add.mp hu_split with ⟨y, hy, z, hz, huz⟩
  have hz_eq : z = u - y := by
    calc
      z = (y + z) - y := by abel
      _ = u - y := by rw [huz]
  -- Transport both component subgradients across conjugation so that `x` becomes a common
  -- subgradient of the two conjugate summands at the exact split `u = y + (u - y)`.
  have hx_f : x ∈ (∂ (f∗[hf])) y := by
    exact (mem_subdifferential_gammaZeroConjugate_iff hf).2 hy
  have hx_g_raw : x ∈ (∂ (g∗[hg])) z := by
    exact (mem_subdifferential_gammaZeroConjugate_iff hg).2 hz
  have hx_g : x ∈ (∂ (g∗[hg])) (u - y) := by
    simpa [hz_eq] using hx_g_raw
  have hinter :
      ((∂ (f∗[hf])) y ∩ (∂ (g∗[hg])) (u - y)).Nonempty := by
    exact ⟨x, ⟨hx_f, hx_g⟩⟩
  -- Proposition 16.61 now reads the common dual subgradient as exactness of `f* □ g*` at `u`.
  exact
    infimalConvolution_exactAt_of_subdifferential_inter_nonempty
      (f∗[hf]) (g∗[hg]) u y
      (gammaZeroConjugate_mem_gammaZero hf)
      (gammaZeroConjugate_mem_gammaZero hg)
      hinter

local notation "ℝ²" => EuclideanSpace ℝ (Fin 2)

/-- Helper for Remark 16.46: infimal postcomposition along the identity map does not change the
underlying `EReal`-valued function. -/
theorem infimalPostcomposition_id_eq
    (f : H → Set.Ioi (⊥ : EReal)) :
    ((ContinuousLinearMap.id ℝ H) ▷ f) = (f : H → EReal) := by
  -- The identity fiber over `x` is the singleton `{x}`, so the defining infimum is just `f x`.
  funext x
  simp [ERealFunction.infimalPostcomposition]

/-- Helper for Remark 16.46: infimal postcomposition along the identity map also leaves a raw
`EReal`-valued owner unchanged. -/
theorem infimalPostcomposition_id_eq_ereal
    (φ : H → EReal) :
    ((ContinuousLinearMap.id ℝ H) ▷ φ) = φ := by
  -- The identity fiber over `x` is the singleton `{x}` even before packaging in `Γ₀(H)`.
  funext x
  simp [ERealFunction.infimalPostcomposition]

/-- Helper for Remark 16.46: every finite point is an exact identity-fiber witness for infimal
postcomposition. -/
theorem infimalPostcomposition_exactAt_id
    (f : H → Set.Ioi (⊥ : EReal)) {x : H} (hx : x ∈ effectiveDomain f) :
    infimalPostcomposition.ExactAt (ContinuousLinearMap.id ℝ H) f x := by
  -- Reuse the same point `x`; for the identity map the fiber equation and value equality are
  -- immediate.
  refine ⟨x, hx, rfl, ?_⟩
  rw [infimalPostcomposition_id_eq]

/-- Helper for Remark 16.46: the pointwise self-sum `f + f` is the positive-real scalar multiple
`2 • f`. -/
theorem pointwiseAdd_self_eq_twoPosReal_smul
    (f : H → Set.Ioi (⊥ : EReal)) :
    f + f = ((⟨(2 : ℝ), by norm_num⟩ : PosReal) • f) := by
  -- Compare both owners pointwise and rewrite the positive-real action on `]-∞,+∞]`.
  funext x
  apply Subtype.ext
  change (pointwiseAdd f f x : EReal) = (((⟨(2 : ℝ), by norm_num⟩ : PosReal) • f) x : EReal)
  rw [pointwiseAdd_apply, posReal_smul_apply]
  by_cases htop : (f x : EReal) = ⊤
  · simpa [htop] using
      (EReal.coe_mul_top_of_pos (by norm_num : 0 < (2 : ℝ)) :
        ((2 : ℝ) : EReal) * ⊤ = ⊤).symm
  · have hbot : (f x : EReal) ≠ ⊥ := ne_of_gt (f x).2
    have hcoe :
        (f x : EReal) = ((EReal.toReal (f x : EReal) : ℝ) : EReal) :=
      (EReal.coe_toReal htop hbot).symm
    rw [hcoe, hcoe, hcoe]
    exact_mod_cast (two_mul (EReal.toReal (f x : EReal))).symm

/-- Helper for Remark 16.46: the subdifferential of a self-sum is the sum of the two identical
subdifferentials. -/
theorem subdifferential_pointwiseAdd_self_eq_add_self
    (f : H → Set.Ioi (⊥ : EReal)) :
    (∂ (f + f) : SetValuedOperator H H) = ∂ f + ∂ f := by
  -- First rewrite `f + f` as the positive-real scaling `2 • f`.
  calc
    (∂ (f + f) : SetValuedOperator H H)
        = ∂ (((⟨(2 : ℝ), by norm_num⟩ : PosReal) • f) : H → Set.Ioi (⊥ : EReal)) := by
            rw [pointwiseAdd_self_eq_twoPosReal_smul]
    _ = (2 : ℝ) • (∂ f : SetValuedOperator H H) := by
          simpa using
            subdifferential_posReal_smul_eq_smul
              f (⟨(2 : ℝ), by norm_num⟩ : PosReal)
    _ = ∂ f + ∂ f := by
          -- Pointwise, convexity of each fiber turns `2 • (∂ f x)` into `(∂ f x) + (∂ f x)`.
          ext x u
          change u ∈ (2 : ℝ) • ((∂ f) x) ↔ u ∈ ((∂ f) x + (∂ f) x)
          constructor
          · intro hu
            rcases Set.mem_smul_set.mp hu with ⟨v, hv, rfl⟩
            exact Set.mem_add.2 ⟨v, hv, v, hv, by simp [two_smul]⟩
          · intro hu
            rcases Set.mem_add.mp hu with ⟨u₁, hu₁, u₂, hu₂, rfl⟩
            have hconv : Convex ℝ ((∂ f) x) := convex_subdifferential f x
            have hmid :
                (1 / 2 : ℝ) • u₁ + (1 - 1 / 2 : ℝ) • u₂ ∈ (∂ f) x :=
              hconv hu₁ hu₂ (by norm_num) (by norm_num) (by norm_num)
            refine Set.mem_smul_set.mpr ?_
            refine ⟨(1 / 2 : ℝ) • u₁ + (1 - 1 / 2 : ℝ) • u₂, hmid, ?_⟩
            calc
              (2 : ℝ) • ((1 / 2 : ℝ) • u₁ + (1 - 1 / 2 : ℝ) • u₂)
                  = ((2 : ℝ) * (1 / 2 : ℝ)) • u₁ +
                      ((2 : ℝ) * (1 - 1 / 2 : ℝ)) • u₂ := by
                        simp [smul_add, smul_smul]
              _ = (1 : ℝ) • u₁ + (1 : ℝ) • u₂ := by norm_num
              _ = u₁ + u₂ := by simp

/-- Helper for Remark 16.46: Corollary 16.30 identifies the range of `∂ (f∗[hf])` with the
domain of the primal subdifferential `∂ f`. -/
theorem range_subdifferential_gammaZeroConjugate_eq_dom_subdifferential
    {f : H → Set.Ioi (⊥ : EReal)} (hf : f ∈ Γ₀(H)) :
    (∂ (f∗[hf]) : SetValuedOperator H H).range = SetValuedOperator.dom (∂ f) := by
  -- Rewrite `∂ (f∗[hf])` as the inverse graph of `∂ f`, then use the owner range/domain API.
  rw [← inverse_subdifferential_eq_subdifferential_gammaZeroConjugate f hf]
  simpa using SetValuedOperator.range_inverse (∂ f : SetValuedOperator H H)

/-- Helper for Remark 16.46: if `0` is not in the range of `∂ f`, then it is not in the range of
`∂ f + ∂ f` either, because every subdifferential fiber is convex. -/
theorem zero_not_mem_range_add_self_of_zero_not_mem_range_subdifferential
    {f : H → Set.Ioi (⊥ : EReal)}
    (hzero : (0 : H) ∉ (∂ f : SetValuedOperator H H).range) :
    (0 : H) ∉ ((∂ f : SetValuedOperator H H) + ∂ f).range := by
  intro hzero_add
  rcases (SetValuedOperator.mem_range_iff
    ((∂ f : SetValuedOperator H H) + ∂ f) (0 : H)).1 hzero_add with ⟨x, hx⟩
  rcases Set.mem_add.mp hx with ⟨u, hu, v, hv, huv⟩
  have hconv : Convex ℝ ((∂ f) x) := by
    -- Subdifferential fibers are convex, so they contain the midpoint of any two elements.
    simpa using convex_subdifferential f x
  have hmid_raw :
      (1 / 2 : ℝ) • u + (1 - 1 / 2 : ℝ) • v ∈ (∂ f) x := by
    -- Average the two fiber elements whose sum is zero.
    exact hconv hu hv (by norm_num) (by norm_num) (by norm_num)
  have hmid : (0 : H) ∈ (∂ f) x := by
    -- The midpoint is zero because `u + v = 0`.
    have hcomb : (1 / 2 : ℝ) • u + (1 - 1 / 2 : ℝ) • v = (0 : H) := by
      calc
        (1 / 2 : ℝ) • u + (1 - 1 / 2 : ℝ) • v
            = (1 / 2 : ℝ) • u + (1 / 2 : ℝ) • v := by norm_num
        _ = (1 / 2 : ℝ) • (u + v) := by rw [smul_add]
        _ = 0 := by simp [huv]
    rw [← hcomb]
    exact hmid_raw
  have hzero_range : (0 : H) ∈ (∂ f : SetValuedOperator H H).range := by
    exact (SetValuedOperator.mem_range_iff (∂ f : SetValuedOperator H H) (0 : H)).2 ⟨x, hmid⟩
  exact hzero hzero_range

/-- Helper for Remark 16.46: the Remark 16.28 counterexample has `0` outside the range of the
subdifferential of its conjugate. -/
theorem zero_not_mem_range_remark1628ConjugateSubdifferential :
    (0 : ℝ²) ∉
      (∂ (oneSubSqrtAbsMaxCounterexample∗[oneSubSqrtAbsMaxCounterexample_mem_gammaZero]) :
        SetValuedOperator ℝ² ℝ²).range := by
  -- Transport the Remark 16.28 domain obstruction through Corollary 16.30.
  rw [range_subdifferential_gammaZeroConjugate_eq_dom_subdifferential
      oneSubSqrtAbsMaxCounterexample_mem_gammaZero]
  rw [subdifferentialDomain_oneSubSqrtAbsMaxCounterexample_eq]
  simp

/-- Helper for Remark 16.46: the two boundary points from Remark 16.28 lie in the range of the
subdifferential of the conjugate counterexample. -/
theorem boundaryEndpoints_mem_range_remark1628ConjugateSubdifferential :
    (!₂[(0 : ℝ), (-1 : ℝ)] :
        ℝ²) ∈
        (∂ (oneSubSqrtAbsMaxCounterexample∗[oneSubSqrtAbsMaxCounterexample_mem_gammaZero]) :
          SetValuedOperator ℝ² ℝ²).range ∧
      (!₂[(0 : ℝ), (1 : ℝ)] :
        ℝ²) ∈
        (∂ (oneSubSqrtAbsMaxCounterexample∗[oneSubSqrtAbsMaxCounterexample_mem_gammaZero]) :
          SetValuedOperator ℝ² ℝ²).range := by
  -- The same Corollary 16.30 rewrite turns the two geometric boundary points into domain points.
  constructor
  · rw [range_subdifferential_gammaZeroConjugate_eq_dom_subdifferential
        oneSubSqrtAbsMaxCounterexample_mem_gammaZero]
    rw [subdifferentialDomain_oneSubSqrtAbsMaxCounterexample_eq]
    simp
  · rw [range_subdifferential_gammaZeroConjugate_eq_dom_subdifferential
        oneSubSqrtAbsMaxCounterexample_mem_gammaZero]
    rw [subdifferentialDomain_oneSubSqrtAbsMaxCounterexample_eq]
    simp

/-- Helper for Remark 16.46: the self-sum of the Remark 16.28 counterexample has `0` in the
range of its subdifferential. -/
theorem zero_mem_range_subdifferential_pointwiseAdd_self_remark1628 :
    (0 : ℝ²) ∈
      (∂ (oneSubSqrtAbsMaxCounterexample + oneSubSqrtAbsMaxCounterexample) :
        SetValuedOperator ℝ² ℝ²).range := by
  let xMin : ℝ² := !₂[(1 : ℝ), (0 : ℝ)]
  have hx_zero : (oneSubSqrtAbsMaxCounterexample xMin : EReal) = 0 := by
    -- The point `!₂[1,0]` is a zero-value point of the counterexample.
    rw [oneSubSqrtAbsMaxCounterexample, properIoi_apply, oneSubSqrtAbsMaxValue,
      oneSubSqrtIciExtension]
    simp [xMin]
  have hnonneg :
      ∀ y : ℝ², (0 : EReal) ≤ (oneSubSqrtAbsMaxCounterexample y : EReal) := by
    intro y
    -- The absolute-value branch keeps the maximum nonnegative at every point.
    have habs :
        (0 : EReal) ≤ (((|y 1| : ℝ) : EReal)) := by
      positivity
    calc
      (0 : EReal) ≤ (((|y 1| : ℝ) : EReal)) := habs
      _ ≤ oneSubSqrtAbsMaxValue y := by
        simp [oneSubSqrtAbsMaxValue]
      _ = (oneSubSqrtAbsMaxCounterexample y : EReal) := by
        rw [oneSubSqrtAbsMaxCounterexample, properIoi_apply]
  have hzero_sub :
      (0 : ℝ²) ∈ (∂ oneSubSqrtAbsMaxCounterexample) xMin := by
    -- The zero vector is a subgradient at a global minimizer.
    rw [mem_subdifferential_iff]
    intro y
    have hinner_zero : ((inner ℝ (y - xMin) (0 : ℝ²) : ℝ) : EReal) = 0 := by
      simp
    have hx_le :
        (oneSubSqrtAbsMaxCounterexample xMin : EReal) ≤
          (oneSubSqrtAbsMaxCounterexample y : EReal) := by
      calc
        (oneSubSqrtAbsMaxCounterexample xMin : EReal) = 0 := hx_zero
        _ ≤ (oneSubSqrtAbsMaxCounterexample y : EReal) := hnonneg y
    rw [hinner_zero, zero_add]
    exact hx_le
  have hzero_sum :
      (0 : ℝ²) ∈
        ((∂ oneSubSqrtAbsMaxCounterexample) + ∂ oneSubSqrtAbsMaxCounterexample) xMin := by
    -- Reuse the same zero subgradient in both summands.
    exact Set.mem_add.2 ⟨0, hzero_sub, 0, hzero_sub, by simp⟩
  have hsum_sub :
      (0 : ℝ²) ∈
        (∂ (oneSubSqrtAbsMaxCounterexample + oneSubSqrtAbsMaxCounterexample)) xMin := by
    -- Rewrite the self-sum subdifferential by the canonical scaling identity already proved above.
    simpa [subdifferential_pointwiseAdd_self_eq_add_self oneSubSqrtAbsMaxCounterexample] using
      hzero_sum
  exact
    (SetValuedOperator.mem_range_iff
      (∂ (oneSubSqrtAbsMaxCounterexample + oneSubSqrtAbsMaxCounterexample) :
        SetValuedOperator ℝ² ℝ²) 0).2 ⟨xMin, hsum_sub⟩

/-- Helper for Remark 16.46: the zero vector is a subgradient of the Remark 16.28
counterexample at the minimizer `!₂[1,0]`. -/
theorem zero_mem_subdifferential_oneSubSqrtAbsMaxCounterexample_atMinimizer :
    (0 : ℝ²) ∈ (∂ oneSubSqrtAbsMaxCounterexample) !₂[(1 : ℝ), (0 : ℝ)] := by
  have hx_zero : (oneSubSqrtAbsMaxCounterexample !₂[(1 : ℝ), (0 : ℝ)] : EReal) = 0 := by
    -- The concrete base point is a zero-value minimizer of the counterexample.
    rw [oneSubSqrtAbsMaxCounterexample, properIoi_apply, oneSubSqrtAbsMaxValue,
      oneSubSqrtIciExtension]
    simp
  have hnonneg :
      ∀ y : ℝ², (0 : EReal) ≤ (oneSubSqrtAbsMaxCounterexample y : EReal) := by
    intro y
    -- The absolute-value branch keeps the defining maximum nonnegative.
    have habs :
        (0 : EReal) ≤ (((|y 1| : ℝ) : EReal)) := by
      positivity
    calc
      (0 : EReal) ≤ (((|y 1| : ℝ) : EReal)) := habs
      _ ≤ oneSubSqrtAbsMaxValue y := by
            simp [oneSubSqrtAbsMaxValue]
      _ = (oneSubSqrtAbsMaxCounterexample y : EReal) := by
            rw [oneSubSqrtAbsMaxCounterexample, properIoi_apply]
  -- At a global minimizer, the zero affine form satisfies every subgradient inequality.
  rw [mem_subdifferential_iff]
  intro y
  have hinner_zero : ((inner ℝ (y - !₂[(1 : ℝ), (0 : ℝ)]) (0 : ℝ²) : ℝ) : EReal) = 0 := by
    simp
  have hx_le :
      (oneSubSqrtAbsMaxCounterexample !₂[(1 : ℝ), (0 : ℝ)] : EReal) ≤
        (oneSubSqrtAbsMaxCounterexample y : EReal) := by
    calc
      (oneSubSqrtAbsMaxCounterexample !₂[(1 : ℝ), (0 : ℝ)] : EReal) = 0 := hx_zero
      _ ≤ (oneSubSqrtAbsMaxCounterexample y : EReal) := hnonneg y
  rw [hinner_zero, zero_add]
  exact hx_le

/-- Helper for Remark 16.46: the conjugate of the Remark 16.28 counterexample is finite at
the origin. -/
theorem zero_mem_dom_remark1628Conjugate :
    (0 : ℝ²) ∈ dom
      (oneSubSqrtAbsMaxCounterexample∗[oneSubSqrtAbsMaxCounterexample_mem_gammaZero] : ℝ² →
        EReal) := by
  -- The minimizer subgradient at `!₂[1,0]` yields a finite conjugate value at `0`.
  have hdom :
      (0 : ℝ²) ∈ dom (oneSubSqrtAbsMaxCounterexample.asEReal∗) :=
    mem_dom_conjugate_of_mem_subdifferential
      oneSubSqrtAbsMaxCounterexample_mem_gammaZero
      zero_mem_subdifferential_oneSubSqrtAbsMaxCounterexample_atMinimizer
  simpa [gammaZeroConjugate_apply] using hdom

/-- Helper for Remark 16.46: the conjugate of the self-sum from Remark 16.28 has a subgradient
at `0`. -/
theorem zero_mem_subdifferentialDom_pointwiseAdd_self_conjugate_remark1628 :
    (0 : ℝ²) ∈
      SetValuedOperator.dom
        (∂ (((oneSubSqrtAbsMaxCounterexample + oneSubSqrtAbsMaxCounterexample).asEReal∗) :
          ℝ² → EReal)) := by
  have hGG :
      oneSubSqrtAbsMaxCounterexample + oneSubSqrtAbsMaxCounterexample ∈ Γ₀(ℝ²) := by
    -- The self-sum stays in `Γ₀(ℝ²)` because the original counterexample has nonempty domain.
    simpa [Set.inter_self] using
      pointwiseAdd_mem_gammaZero oneSubSqrtAbsMaxCounterexample oneSubSqrtAbsMaxCounterexample
        oneSubSqrtAbsMaxCounterexample_mem_gammaZero
        oneSubSqrtAbsMaxCounterexample_mem_gammaZero
        (by simpa [Set.inter_self] using
          oneSubSqrtAbsMaxCounterexample_mem_gammaZero.2.nonempty)
  rcases (SetValuedOperator.mem_range_iff
    (∂ (oneSubSqrtAbsMaxCounterexample + oneSubSqrtAbsMaxCounterexample) :
      SetValuedOperator ℝ² ℝ²) (0 : ℝ²)).1
      zero_mem_range_subdifferential_pointwiseAdd_self_remark1628 with ⟨x, hx⟩
  -- Transport the active primal subgradient through Corollary 16.30.
  rw [SetValuedOperator.mem_dom_iff]
  refine ⟨x, ?_⟩
  -- Compare the raw conjugate owner with the packaged `Γ₀` conjugate before applying Corollary
  -- 16.30.
  change x ∈
    (∂ ((oneSubSqrtAbsMaxCounterexample + oneSubSqrtAbsMaxCounterexample)∗[hGG]))
      (0 : ℝ²)
  exact (mem_subdifferential_gammaZeroConjugate_iff hGG).2 hx

/-- Helper for Remark 16.46: specializing the exact dual formula to the identity map rewrites the
packaged owner `(f + g)^*` to the raw infimal convolution `f^* □ g^*`. -/
theorem exactDualInfimalConvolutionFormula_id_eq_rawConjugateInfimalConvolution
    {f g : H → Set.Ioi (⊥ : EReal)}
    (hf : f ∈ Γ₀(H)) (hg : g ∈ Γ₀(H))
    (hformula : ExactDualInfimalConvolutionFormula hf hg (ContinuousLinearMap.id ℝ H)) :
    (f + g).asEReal∗ = ((((f∗[hf]) □ (g∗[hg])) : H → EReal)) := by
  -- Normalize the private identity-map owner once, then reuse the raw equality.
  ext u
  have hu := congrFun hformula.eq u
  have hpost :
      ((((ContinuousLinearMap.id ℝ H).adjoint ▷ g.asEReal∗) : H → EReal)) = g.asEReal∗ := by
    simpa [ContinuousLinearMap.adjoint_id] using
      infimalPostcomposition_id_eq_ereal (φ := g.asEReal∗)
  -- Expose the private identity-map dual owner before simplifying it to the raw infimal
  -- convolution.
  change ((compositePrimalObjective f g (ContinuousLinearMap.id ℝ H))∗ u) =
      ((((f.asEReal∗) □ (((ContinuousLinearMap.id ℝ H).adjoint ▷ g.asEReal∗))) : H → EReal) u)
    at hu
  rw [hpost] at hu
  simpa [compositePrimalObjective, primalObjective, Function.comp,
    ContinuousLinearMap.adjoint_id,
    gammaZeroConjugate_apply] using hu

/-- Helper for Remark 16.46: a single pointwise gap between `(f + g)^*` and `f^* □ g^*`
already rules out the identity-map exact dual formula. -/
theorem notExactDualInfimalConvolutionFormulaId_of_conjugateGapAt
    {f g : H → Set.Ioi (⊥ : EReal)}
    (hf : f ∈ Γ₀(H)) (hg : g ∈ Γ₀(H)) {u : H}
    (hgap :
      (f + g).asEReal∗ u ≠ ((((f∗[hf]) □ (g∗[hg])) : H → EReal) u)) :
    ¬ ExactDualInfimalConvolutionFormula hf hg (ContinuousLinearMap.id ℝ H) := by
  intro hformula
  have heq :=
    exactDualInfimalConvolutionFormula_id_eq_rawConjugateInfimalConvolution hf hg hformula
  -- Evaluate the identity-map equality at the bad dual point `u` and contradict the gap.
  exact hgap (congrFun heq u)

/-- Helper for Remark 16.46: the Remark 16.28 self-infimal-convolution is finite at `0`. -/
theorem zero_mem_dom_infimalConvolution_remark1628ConjugateSelf :
    (0 : ℝ²) ∈ dom
      ((((oneSubSqrtAbsMaxCounterexample∗[oneSubSqrtAbsMaxCounterexample_mem_gammaZero]) □
        (oneSubSqrtAbsMaxCounterexample∗[oneSubSqrtAbsMaxCounterexample_mem_gammaZero])) :
          ℝ² → EReal)) := by
  let Gc :
      ℝ² → Set.Ioi (⊥ : EReal) :=
    oneSubSqrtAbsMaxCounterexample∗[oneSubSqrtAbsMaxCounterexample_mem_gammaZero]
  have hzero_dom : ((Gc (0 : ℝ²) : EReal)) < ⊤ := by
    -- The origin is already finite for the conjugate itself.
    simpa [Gc] using zero_mem_dom_remark1628Conjugate
  have hupper :
      ((((Gc □ Gc) : ℝ² → EReal) (0 : ℝ²))) ≤
        (Gc (0 : ℝ²) : EReal) + (Gc (0 : ℝ²) : EReal) := by
    -- Evaluate the infimal convolution at the split `y = 0`.
    rw [infimalConvolution_apply]
    simpa using
      (iInf_le (fun y : ℝ² ↦ (Gc y : EReal) + (Gc ((0 : ℝ²) - y) : EReal)) (0 : ℝ²))
  -- The candidate split has finite value, so the infimal convolution is finite as well.
  rw [mem_dom_iff]
  exact lt_of_le_of_lt hupper
    (lt_top_iff_ne_top.mpr (EReal.add_ne_top (ne_of_lt hzero_dom) (ne_of_lt hzero_dom)))

/-- Helper for Remark 16.46: under the assumed exact dual formula, the Remark 16.28
self-infimal-convolution has a subgradient at `0`. -/
theorem zero_mem_subdifferentialDom_infimalConvolution_remark1628ConjugateSelf_of_formula
    (hformula : ExactDualInfimalConvolutionFormula
      oneSubSqrtAbsMaxCounterexample_mem_gammaZero
      oneSubSqrtAbsMaxCounterexample_mem_gammaZero
      (ContinuousLinearMap.id ℝ ℝ²)) :
    (0 : ℝ²) ∈
      SetValuedOperator.dom
        (∂ ((((oneSubSqrtAbsMaxCounterexample∗[oneSubSqrtAbsMaxCounterexample_mem_gammaZero]) □
          (oneSubSqrtAbsMaxCounterexample∗[oneSubSqrtAbsMaxCounterexample_mem_gammaZero])) :
            ℝ² → EReal))) := by
  -- Rewrite the already proved point of `dom ∂((G + G)^*)` through the normalized raw identity.
  have heq :=
    exactDualInfimalConvolutionFormula_id_eq_rawConjugateInfimalConvolution
      oneSubSqrtAbsMaxCounterexample_mem_gammaZero
      oneSubSqrtAbsMaxCounterexample_mem_gammaZero hformula
  simpa [heq] using zero_mem_subdifferentialDom_pointwiseAdd_self_conjugate_remark1628

omit [CompleteSpace H] in
/-- Helper for Remark 16.46: if the same subgradient of a `Γ₀(H)` function is active at `x` and
`-x`, then it is also active at the midpoint `0`. -/
theorem mem_subdifferential_zero_of_mem_subdifferential_neg
    {f : H → Set.Ioi (⊥ : EReal)} (hf : f ∈ Γ₀(H)) {x u : H}
    (hx : u ∈ (∂ f) x) (hneg : u ∈ (∂ f) (-x)) :
    u ∈ (∂ f) (0 : H) := by
  have hx_dom : x ∈ SetValuedOperator.dom (∂ f) := by
    exact ⟨u, hx⟩
  have hneg_dom : -x ∈ SetValuedOperator.dom (∂ f) := by
    exact ⟨u, hneg⟩
  have hx_eff : x ∈ effectiveDomain f :=
    subdifferential_domain_subset_effectiveDomain f hf.2.nonempty hx_dom
  have hneg_eff : -x ∈ effectiveDomain f :=
    subdifferential_domain_subset_effectiveDomain f hf.2.nonempty hneg_dom
  have hconj_eq_x :=
    (mem_subdifferential_iff_fenchel_young_eq f hf.2.nonempty x u).1 hx
  have hconj_eq_neg :=
    (mem_subdifferential_iff_fenchel_young_eq f hf.2.nonempty (-x) u).1 hneg
  have hfx_top : (f x : EReal) ≠ ⊤ := ne_of_lt (mem_effectiveDomain_iff.mp hx_eff)
  have hfx_bot : (f x : EReal) ≠ ⊥ := ne_of_gt (f x).2
  have hfneg_top : (f (-x) : EReal) ≠ ⊤ := ne_of_lt (mem_effectiveDomain_iff.mp hneg_eff)
  have hfneg_bot : (f (-x) : EReal) ≠ ⊥ := ne_of_gt (f (-x)).2
  have hconj_top : f.asEReal∗ u ≠ ⊤ :=
    conjugate_value_ne_top_of_mem_subdifferential f hf.2.nonempty hx
  have hconj_bot : f.asEReal∗ u ≠ ⊥ :=
    conjugate_ne_bot_of_effectiveDomain_nonempty hf.2.nonempty u
  have hconj_eq_x_real :
      (f x : EReal).toReal + (f.asEReal∗ u).toReal = inner ℝ x u := by
    -- Convert the Fenchel--Young equality at `x` to `ℝ`.
    have htmp := congrArg EReal.toReal hconj_eq_x
    rw [EReal.toReal_add hfx_top hfx_bot hconj_top hconj_bot] at htmp
    exact htmp
  have hconj_eq_neg_real :
      (f (-x) : EReal).toReal + (f.asEReal∗ u).toReal = inner ℝ (-x) u := by
    -- Convert the symmetric Fenchel--Young equality at `-x` to `ℝ`.
    have htmp := congrArg EReal.toReal hconj_eq_neg
    rw [EReal.toReal_add hfneg_top hfneg_bot hconj_top hconj_bot] at htmp
    exact htmp
  have hconv_zero :
      (f (0 : H) : EReal) ≤
        ((1 / 2 : ℝ) : EReal) * (f x : EReal) +
          (1 - (1 / 2 : ℝ) : EReal) * (f (-x) : EReal) := by
    -- Jensen convexity at the symmetric pair `(x,-x)` evaluates the midpoint at `0`.
    have harg :
        ((2⁻¹ : ℝ) • x + -((1 - (2⁻¹ : ℝ)) • x)) = (0 : H) := by
      norm_num
    have htmp :=
      hf.2.ineq (x := x) hx_eff (y := -x) hneg_eff (α := (1 / 2 : ℝ)) (by norm_num)
        (by norm_num)
    simpa [smul_neg, harg] using htmp
  have hhalf : (1 - (1 / 2 : ℝ)) = (1 / 2 : ℝ) := by
      norm_num
  have hhalf_x_top : ((1 / 2 : ℝ) : EReal) * (f x : EReal) ≠ ⊤ := by
    rw [EReal.mul_ne_top]
    refine ⟨Or.inl (EReal.coe_ne_bot _), Or.inl ?_, Or.inl (EReal.coe_ne_top _), Or.inr hfx_top⟩
    positivity
  have hhalf_neg_top :
      (1 - (1 / 2 : ℝ) : EReal) * (f (-x) : EReal) ≠ ⊤ := by
    rw [EReal.mul_ne_top]
    refine ⟨Or.inl (EReal.coe_ne_bot _), Or.inl ?_, Or.inl (EReal.coe_ne_top _), Or.inr hfneg_top⟩
    exact_mod_cast (show 0 ≤ 1 - (1 / 2 : ℝ) by norm_num)
  have hweighted_top :
      ((1 / 2 : ℝ) : EReal) * (f x : EReal) +
          (1 - (1 / 2 : ℝ) : EReal) * (f (-x) : EReal) ≠ ⊤ :=
    EReal.add_ne_top hhalf_x_top hhalf_neg_top
  have hfzero_top : (f (0 : H) : EReal) ≠ ⊤ := by
    -- The convex upper bound keeps the midpoint finite.
    exact ne_of_lt (lt_of_le_of_lt hconv_zero (lt_of_le_of_ne le_top hweighted_top))
  have hfzero_bot : (f (0 : H) : EReal) ≠ ⊥ := ne_of_gt (f (0 : H)).2
  have hconv_zero_real :
      (f (0 : H) : EReal).toReal ≤
        ((f x : EReal).toReal + (f (-x) : EReal).toReal) / 2 := by
    -- Rewrite the convex midpoint bound to a scalar inequality.
    have hhalf_sub : (1 - (1 / 2 : ℝ) : EReal) = ((1 / 2 : ℝ) : EReal) := by
      exact_mod_cast (show (1 : ℝ) - (1 / 2 : ℝ) = (1 / 2 : ℝ) by norm_num)
    have htmp :=
      EReal.toReal_le_toReal hconv_zero hfzero_bot hweighted_top
    rw [hhalf_sub, ← EReal.coe_toReal hfx_top hfx_bot, ← EReal.coe_toReal hfneg_top hfneg_bot,
      ← EReal.coe_mul, ← EReal.coe_mul, ← EReal.coe_add] at htmp
    have htmp' :
        (f (0 : H) : EReal).toReal ≤
          (1 / 2 : ℝ) * (f x : EReal).toReal +
            (1 / 2 : ℝ) * (f (-x) : EReal).toReal := by
      exact_mod_cast htmp
    nlinarith
  have hfy_zero :
      ((0 : ℝ) : EReal) ≤ (f (0 : H) : EReal) + f.asEReal∗ u := by
    -- Fenchel--Young supplies the reverse inequality at the midpoint.
    simpa using fenchel_young_inequality (isProper_of_mem_gammaZero hf) (0 : H) u
  have hsum_zero_top : (f (0 : H) : EReal) + f.asEReal∗ u ≠ ⊤ :=
    EReal.add_ne_top hfzero_top hconj_top
  have hsum_zero_bot : (f (0 : H) : EReal) + f.asEReal∗ u ≠ ⊥ := by
    refine ne_of_gt ?_
    exact EReal.bot_lt_add_iff.2 ⟨(f (0 : H)).2, bot_lt_iff_ne_bot.mpr hconj_bot⟩
  have hfy_zero_real :
      0 ≤ (f (0 : H) : EReal).toReal + (f.asEReal∗ u).toReal := by
    -- Convert the Fenchel--Young lower bound at `0` to `ℝ`.
    have htmp := EReal.toReal_le_toReal hfy_zero (EReal.coe_ne_bot 0) hsum_zero_top
    rw [EReal.toReal_add hfzero_top hfzero_bot hconj_top hconj_bot] at htmp
    simpa using htmp
  have hsum_zero_real_le :
      (f (0 : H) : EReal).toReal + (f.asEReal∗ u).toReal ≤ 0 := by
    -- The two symmetric contact equalities force the midpoint contact inequality in the reverse
    -- direction.
    have hconj_eq_neg_real' :
        (f (-x) : EReal).toReal + (f.asEReal∗ u).toReal = -inner ℝ x u := by
      simpa using hconj_eq_neg_real
    linarith [hconv_zero_real, hconj_eq_x_real, hconj_eq_neg_real']
  have hconj_eq_zero :
      (f (0 : H) : EReal) + f.asEReal∗ u = ((0 : ℝ) : EReal) := by
    -- The lower and upper bounds match, so Fenchel--Young is exact at `0`.
    have hsum_zero_real_eq :
        (f (0 : H) : EReal).toReal + (f.asEReal∗ u).toReal = 0 :=
      le_antisymm hsum_zero_real_le hfy_zero_real
    apply
      (EReal.toReal_eq_toReal hsum_zero_top hsum_zero_bot (EReal.coe_ne_top 0)
        (EReal.coe_ne_bot 0)).mp
    rw [EReal.toReal_add hfzero_top hfzero_bot hconj_top hconj_bot]
    simpa using hsum_zero_real_eq
  exact
    (mem_subdifferential_iff_fenchel_young_eq f hf.2.nonempty (0 : H) u).2
      (by simpa using hconj_eq_zero)

/-- Helper for Remark 16.46: at the origin, the subdifferential of the support function of a
nonempty closed convex set is the set itself. -/
theorem subdifferential_supportFunction_eq_self_at_zero_of_nonempty_isClosed_convex_local
    (C : Set H) (hC_nonempty : C.Nonempty) (hC_closed : IsClosed C) (hC_convex : Convex ℝ C) :
    (∂ σ[C]) 0 = C := by
  have hC_gamma : ι[C] ∈ Γ₀(H) :=
    indicator_mem_gammaZero_of_nonempty_isClosed_convex hC_nonempty hC_closed hC_convex
  have hargmin : Argmin ((ι[C]).asEReal) = C := by
    -- The indicator attains its minimum value exactly on the underlying set.
    ext x
    constructor
    · intro hx
      rw [mem_argmin_iff, isMinOn_univ_iff] at hx
      by_contra hxC
      rcases hC_nonempty with ⟨y, hy⟩
      simpa [indicator_apply, hxC, hy] using hx y
    · intro hx
      rw [mem_argmin_iff, isMinOn_univ_iff]
      intro y
      by_cases hy : y ∈ C <;> simp [indicator_apply, hx, hy]
  -- Rewrite the support function as the conjugate of the indicator, then invoke Proposition 16.33
  -- on the zero dual point.
  calc
    (∂ σ[C]) 0 = (∂ (((ι[C]).asEReal)∗)) 0 := by
      rw [← conjugate_indicator_eq_supportFunction (C := C)]
    _ = Argmin ((ι[C]).asEReal) := by
      rw [argmin_eq_subdifferential_gammaZeroConjugate_zero (ι[C]) hC_gamma]
      ext x
      rfl
    _ = C := hargmin

/-- Helper for Remark 16.46: the concrete minimizer `!₂[1,0]` is a subgradient of the conjugate
of the Remark 16.28 self-sum at the dual point `0`. -/
theorem remark1628Minimizer_mem_subdifferential_pointwiseAdd_self_conjugate_at_zero :
    (!₂[(1 : ℝ), (0 : ℝ)] : ℝ²) ∈
      (∂ (((oneSubSqrtAbsMaxCounterexample + oneSubSqrtAbsMaxCounterexample).asEReal∗) :
        ℝ² → EReal)) (0 : ℝ²) := by
  let xMin : ℝ² := !₂[(1 : ℝ), (0 : ℝ)]
  have hGG :
      oneSubSqrtAbsMaxCounterexample + oneSubSqrtAbsMaxCounterexample ∈ Γ₀(ℝ²) := by
    -- The self-sum stays in `Γ₀(ℝ²)` because the original counterexample already does.
    simpa [Set.inter_self] using
      pointwiseAdd_mem_gammaZero oneSubSqrtAbsMaxCounterexample oneSubSqrtAbsMaxCounterexample
        oneSubSqrtAbsMaxCounterexample_mem_gammaZero
        oneSubSqrtAbsMaxCounterexample_mem_gammaZero
        (by simpa [Set.inter_self] using
          oneSubSqrtAbsMaxCounterexample_mem_gammaZero.2.nonempty)
  have hzero_sub :
      (0 : ℝ²) ∈
        (∂ (oneSubSqrtAbsMaxCounterexample + oneSubSqrtAbsMaxCounterexample)) xMin := by
    -- The zero subgradient at the primal minimizer survives the self-sum rewrite.
    have hzero_base :
        (0 : ℝ²) ∈ (∂ oneSubSqrtAbsMaxCounterexample) xMin := by
      simpa [xMin] using zero_mem_subdifferential_oneSubSqrtAbsMaxCounterexample_atMinimizer
    have hzero_add :
        (0 : ℝ²) ∈
          ((∂ oneSubSqrtAbsMaxCounterexample) + ∂ oneSubSqrtAbsMaxCounterexample) xMin := by
      exact Set.mem_add.2 ⟨0, hzero_base, 0, hzero_base, by simp⟩
    simpa [subdifferential_pointwiseAdd_self_eq_add_self oneSubSqrtAbsMaxCounterexample] using
      hzero_add
  -- Corollary 16.30 transports the explicit primal subgradient to the conjugate owner at `0`.
  change xMin ∈
    (∂ ((oneSubSqrtAbsMaxCounterexample + oneSubSqrtAbsMaxCounterexample)∗[hGG]))
      (0 : ℝ²)
  exact (mem_subdifferential_gammaZeroConjugate_iff hGG).2 hzero_sub

/-- Helper for Remark 16.46: universe-polymorphic two-element index set used to place the
explicit planar counterexample in `Type u`. -/
private abbrev LiftFin2 : Type u := ULift.{u, 0} (Fin 2)

/-- Helper for Remark 16.46: universe-polymorphic Euclidean plane `ℝ²` in `Type u`. -/
private abbrev R2Lift : Type u := EuclideanSpace ℝ LiftFin2.{u}

private def liftI0 : LiftFin2.{u} := ULift.up 0
private def liftI1 : LiftFin2.{u} := ULift.up 1

private def mkR2Lift (a b : ℝ) : R2Lift.{u} :=
  WithLp.toLp 2 (fun i : LiftFin2.{u} ↦ if i.down = 0 then a else b)

@[simp] private theorem mkR2Lift_apply_i0 (a b : ℝ) :
    mkR2Lift.{u} a b liftI0 = a :=
  rfl

@[simp] private theorem mkR2Lift_apply_i1 (a b : ℝ) :
    mkR2Lift.{u} a b liftI1 = b := by
  change (if (1 : Fin 2) = 0 then a else b) = b
  rw [if_neg (by decide)]

private theorem r2Lift_inner_eq (x y : R2Lift.{u}) :
    ⟪x, y⟫_ℝ = x liftI0 * y liftI0 + x liftI1 * y liftI1 := by
  calc
    ⟪x, y⟫_ℝ = ∑ i : LiftFin2.{u}, ⟪x i, y i⟫_ℝ := PiLp.inner_apply x y
    _ = ∑ j : Fin 2, ⟪x ⟨j⟩, y ⟨j⟩⟫_ℝ :=
        (Equiv.sum_comp ((Equiv.ulift : LiftFin2.{u} ≃ Fin 2).symm)
          (fun i : LiftFin2.{u} ↦ ⟪x i, y i⟫_ℝ)).symm
    _ = ⟪x liftI0, y liftI0⟫_ℝ + ⟪x liftI1, y liftI1⟫_ℝ := by
        rw [Fin.sum_univ_two]
        rfl
    _ = x liftI0 * y liftI0 + x liftI1 * y liftI1 := by
        simp only [RCLike.inner_apply, conj_trivial]
        ring

/-- Helper for Remark 16.46: closed convex hyperbolic epigraph `{ (x, y) | x > 0 ∧ x * y ≥ 1 }`. -/
private def hypSet : Set R2Lift.{u} :=
  {z | 0 < z liftI0 ∧ 1 ≤ z liftI0 * z liftI1}

private theorem hypSet_eq_nonneg :
    hypSet.{u} = {z | 0 ≤ z liftI0 ∧ 1 ≤ z liftI0 * z liftI1} := by
  ext z
  constructor
  · intro hz
    exact ⟨hz.1.le, hz.2⟩
  · intro hz
    refine ⟨lt_of_le_of_ne hz.1 ?_, hz.2⟩
    intro h0
    have hprod := hz.2
    rw [← h0, zero_mul] at hprod
    linarith

private theorem hypSet_isClosed : IsClosed hypSet.{u} := by
  rw [hypSet_eq_nonneg]
  have h0 : Continuous fun z : R2Lift.{u} ↦ z liftI0 :=
    PiLp.continuous_apply 2 (fun _ : LiftFin2.{u} ↦ ℝ) liftI0
  have h1 : Continuous fun z : R2Lift.{u} ↦ z liftI1 :=
    PiLp.continuous_apply 2 (fun _ : LiftFin2.{u} ↦ ℝ) liftI1
  exact (isClosed_le continuous_const h0).inter (isClosed_le continuous_const (h0.mul h1))

private theorem hypSet_snd_pos {z : R2Lift.{u}} (hz : z ∈ hypSet.{u}) :
    0 < z liftI1 := by
  by_contra h
  have hle : z liftI1 ≤ 0 := not_lt.mp h
  nlinarith [hz.1, hz.2]

private theorem hypSet_convex : Convex ℝ hypSet.{u} := by
  intro x hx y hy a b ha hb hab
  have hx0 : 0 < x liftI0 := hx.1
  have hy0 : 0 < y liftI0 := hy.1
  have hx1 : 1 ≤ x liftI0 * x liftI1 := hx.2
  have hy1 : 1 ≤ y liftI0 * y liftI1 := hy.2
  have hcoord0 : (a • x + b • y) liftI0 = a * x liftI0 + b * y liftI0 := by
    rw [PiLp.add_apply, PiLp.smul_apply, PiLp.smul_apply, smul_eq_mul, smul_eq_mul]
  have hcoord1 : (a • x + b • y) liftI1 = a * x liftI1 + b * y liftI1 := by
    rw [PiLp.add_apply, PiLp.smul_apply, PiLp.smul_apply, smul_eq_mul, smul_eq_mul]
  change 0 < (a • x + b • y) liftI0 ∧ 1 ≤ (a • x + b • y) liftI0 * (a • x + b • y) liftI1
  rw [hcoord0, hcoord1]
  constructor
  · by_cases ha0 : a = 0
    · have hb1 : b = 1 := by linarith
      rw [ha0, hb1]
      linarith
    · have ha_pos : 0 < a := lt_of_le_of_ne ha (Ne.symm ha0)
      nlinarith
  · have hcross : 2 ≤ x liftI0 * y liftI1 + y liftI0 * x liftI1 := by
      have hprod_pos : 0 < x liftI0 * y liftI0 := mul_pos hx0 hy0
      have h1 : x liftI0 ^ 2 ≤ x liftI0 ^ 2 * (y liftI0 * y liftI1) := by
        nlinarith [sq_nonneg (x liftI0)]
      have h2 : y liftI0 ^ 2 ≤ y liftI0 ^ 2 * (x liftI0 * x liftI1) := by
        nlinarith [sq_nonneg (y liftI0)]
      have hsq : 2 * (x liftI0 * y liftI0) ≤ x liftI0 ^ 2 + y liftI0 ^ 2 := by
        nlinarith [sq_nonneg (x liftI0 - y liftI0)]
      have hmul_eq :
          (x liftI0 * y liftI0) * (x liftI0 * y liftI1 + y liftI0 * x liftI1) =
            x liftI0 ^ 2 * (y liftI0 * y liftI1) + y liftI0 ^ 2 * (x liftI0 * x liftI1) := by
        ring
      nlinarith
    have ha2 : a ^ 2 ≤ a ^ 2 * (x liftI0 * x liftI1) := by nlinarith [sq_nonneg a]
    have hb2 : b ^ 2 ≤ b ^ 2 * (y liftI0 * y liftI1) := by nlinarith [sq_nonneg b]
    have hab2 : 2 * (a * b) ≤ (a * b) * (x liftI0 * y liftI1 + y liftI0 * x liftI1) := by
      nlinarith [mul_nonneg ha hb]
    have hexpand :
        (a * x liftI0 + b * y liftI0) * (a * x liftI1 + b * y liftI1) =
          a ^ 2 * (x liftI0 * x liftI1) + b ^ 2 * (y liftI0 * y liftI1) +
            (a * b) * (x liftI0 * y liftI1 + y liftI0 * x liftI1) := by
      ring
    have hsum1 : a ^ 2 + b ^ 2 + 2 * (a * b) = 1 := by
      calc
        a ^ 2 + b ^ 2 + 2 * (a * b) = (a + b) ^ 2 := by ring
        _ = 1 := by rw [hab]; norm_num
    linarith

open Classical in
/-- Helper for Remark 16.46: raw `EReal`-valued owner `-√y + ι_C(x, y)` on the hyperbolic region. -/
private def hypNegSqrtValue : R2Lift.{u} → EReal :=
  fun z ↦ if z ∈ hypSet.{u} then ((-Real.sqrt (z liftI1) : ℝ) : EReal) else ⊤

private theorem hypNegSqrtValue_isProper : IsProper hypNegSqrtValue.{u} := by
  refine ⟨?_, ?_⟩
  · intro z
    by_cases hz : z ∈ hypSet.{u}
    · rw [hypNegSqrtValue, if_pos hz]
      exact EReal.coe_ne_bot _
    · rw [hypNegSqrtValue, if_neg hz]
      simp
  · refine ⟨mkR2Lift 1 1, ?_⟩
    have h11 : mkR2Lift.{u} 1 1 ∈ hypSet.{u} := by
      change 0 < mkR2Lift.{u} 1 1 liftI0 ∧ 1 ≤ mkR2Lift.{u} 1 1 liftI0 * mkR2Lift.{u} 1 1 liftI1
      rw [mkR2Lift_apply_i0, mkR2Lift_apply_i1]
      norm_num
    change hypNegSqrtValue.{u} (mkR2Lift 1 1) < ⊤
    rw [hypNegSqrtValue, if_pos h11]
    exact EReal.coe_lt_top _

/-- Helper for Remark 16.46: packaged `Γ₀` owner `F(x, y) = -√y + ι_C(x, y)`. -/
private def hypNegSqrtOwner : R2Lift.{u} → Set.Ioi (⊥ : EReal) :=
  properIoi hypNegSqrtValue.{u} hypNegSqrtValue_isProper.{u}

private theorem hypNegSqrtOwner_apply (z : R2Lift.{u}) :
    (hypNegSqrtOwner.{u} z : EReal) = hypNegSqrtValue.{u} z :=
  rfl

private theorem mem_effectiveDomain_hypNegSqrtOwner_iff (z : R2Lift.{u}) :
    z ∈ effectiveDomain hypNegSqrtOwner.{u} ↔ z ∈ hypSet.{u} := by
  rw [mem_effectiveDomain_iff, hypNegSqrtOwner_apply, hypNegSqrtValue]
  by_cases hz : z ∈ hypSet.{u}
  · rw [if_pos hz]
    exact ⟨fun _ ↦ hz, fun _ ↦ EReal.coe_lt_top _⟩
  · rw [if_neg hz]
    exact ⟨fun h ↦ (lt_irrefl (⊤ : EReal) h).elim, fun h ↦ (hz h).elim⟩

private theorem hypNegSqrtOwner_mem_gammaZero :
    hypNegSqrtOwner.{u} ∈ Γ₀(R2Lift.{u}) := by
  rw [mem_gammaZero_iff]
  constructor
  · intro x r hr
    by_cases hx : x ∈ hypSet.{u}
    · let φ : R2Lift.{u} → EReal := fun z ↦ ((-Real.sqrt (z liftI1) : ℝ) : EReal)
      have hcont_coord : Continuous (fun z : R2Lift.{u} ↦ z liftI1) :=
        PiLp.continuous_apply 2 (fun _ : LiftFin2.{u} ↦ ℝ) liftI1
      have hcont_sqrt : Continuous (fun z : R2Lift.{u} ↦ Real.sqrt (z liftI1)) :=
        Real.continuous_sqrt.comp hcont_coord
      have hcont_neg : Continuous (fun z : R2Lift.{u} ↦ -Real.sqrt (z liftI1)) :=
        continuous_neg.comp hcont_sqrt
      have hcont : Continuous φ :=
        continuous_coe_real_ereal.comp hcont_neg
      have hr' : r < φ x := by
        change r < hypNegSqrtValue.{u} x at hr
        rw [hypNegSqrtValue, if_pos hx] at hr
        exact hr
      refine Filter.Eventually.mono ((isOpen_lt continuous_const hcont).mem_nhds hr') ?_
      intro z hz
      change r < hypNegSqrtValue.{u} z
      by_cases hzC : z ∈ hypSet.{u}
      · rw [hypNegSqrtValue, if_pos hzC]
        exact hz
      · rw [hypNegSqrtValue, if_neg hzC]
        exact lt_of_lt_of_le hz le_top
    · have hr' : r < (⊤ : EReal) := by
        change r < hypNegSqrtValue.{u} x at hr
        rw [hypNegSqrtValue, if_neg hx] at hr
        exact hr
      refine Filter.Eventually.mono (hypSet_isClosed.{u}.isOpen_compl.mem_nhds hx) ?_
      intro z hz
      change r < hypNegSqrtValue.{u} z
      rw [hypNegSqrtValue, if_neg hz]
      exact hr'
  · refine ⟨⟨mkR2Lift 1 1, ?_⟩, subset_rfl, ?_⟩
    · rw [mem_effectiveDomain_hypNegSqrtOwner_iff]
      change 0 < mkR2Lift.{u} 1 1 liftI0 ∧ 1 ≤ mkR2Lift.{u} 1 1 liftI0 * mkR2Lift.{u} 1 1 liftI1
      rw [mkR2Lift_apply_i0, mkR2Lift_apply_i1]
      norm_num
    · intro x hx y hy a ha0 ha1
      have hxC : x ∈ hypSet.{u} := (mem_effectiveDomain_hypNegSqrtOwner_iff x).mp hx
      have hyC : y ∈ hypSet.{u} := (mem_effectiveDomain_hypNegSqrtOwner_iff y).mp hy
      have hzC : a • x + (1 - a) • y ∈ hypSet.{u} :=
        hypSet_convex.{u} hxC hyC ha0.le (sub_nonneg.mpr ha1.le) (by ring)
      rw [hypNegSqrtOwner_apply, hypNegSqrtOwner_apply, hypNegSqrtOwner_apply]
      rw [hypNegSqrtValue, if_pos hzC, hypNegSqrtValue, if_pos hxC, hypNegSqrtValue, if_pos hyC]
      rw [show (1 : EReal) - (a : EReal) = ((1 - a : ℝ) : EReal) by
        rw [← EReal.coe_one, ← EReal.coe_sub]]
      rw [← EReal.coe_mul, ← EReal.coe_mul, ← EReal.coe_add, EReal.coe_le_coe_iff]
      have hcoord1 : (a • x + (1 - a) • y) liftI1 = a * x liftI1 + (1 - a) * y liftI1 := by
        rw [PiLp.add_apply, PiLp.smul_apply, PiLp.smul_apply, smul_eq_mul, smul_eq_mul]
      rw [hcoord1]
      have hx1_pos : 0 < x liftI1 := hypSet_snd_pos hxC
      have hy1_pos : 0 < y liftI1 := hypSet_snd_pos hyC
      have hz1_nonneg : 0 ≤ a * x liftI1 + (1 - a) * y liftI1 := by nlinarith
      have hsx : Real.sqrt (x liftI1) ^ 2 = x liftI1 := Real.sq_sqrt hx1_pos.le
      have hsy : Real.sqrt (y liftI1) ^ 2 = y liftI1 := Real.sq_sqrt hy1_pos.le
      have hsz : Real.sqrt (a * x liftI1 + (1 - a) * y liftI1) ^ 2 =
          a * x liftI1 + (1 - a) * y liftI1 := Real.sq_sqrt hz1_nonneg
      have hsq_le :
          (a * Real.sqrt (x liftI1) + (1 - a) * Real.sqrt (y liftI1)) ^ 2 ≤
            Real.sqrt (a * x liftI1 + (1 - a) * y liftI1) ^ 2 := by
        have hdiff :
            Real.sqrt (a * x liftI1 + (1 - a) * y liftI1) ^ 2 -
                (a * Real.sqrt (x liftI1) + (1 - a) * Real.sqrt (y liftI1)) ^ 2 =
              a * (1 - a) * (Real.sqrt (x liftI1) - Real.sqrt (y liftI1)) ^ 2 := by
          calc
            Real.sqrt (a * x liftI1 + (1 - a) * y liftI1) ^ 2 -
                (a * Real.sqrt (x liftI1) + (1 - a) * Real.sqrt (y liftI1)) ^ 2
                = (a * x liftI1 + (1 - a) * y liftI1) -
                    (a * Real.sqrt (x liftI1) + (1 - a) * Real.sqrt (y liftI1)) ^ 2 := by
                    rw [hsz]
            _ = (a * Real.sqrt (x liftI1) ^ 2 + (1 - a) * Real.sqrt (y liftI1) ^ 2) -
                    (a * Real.sqrt (x liftI1) + (1 - a) * Real.sqrt (y liftI1)) ^ 2 := by
                    rw [hsx, hsy]
            _ = a * (1 - a) * (Real.sqrt (x liftI1) - Real.sqrt (y liftI1)) ^ 2 := by ring
        have hnonneg :
            0 ≤ a * (1 - a) * (Real.sqrt (x liftI1) - Real.sqrt (y liftI1)) ^ 2 :=
          mul_nonneg (mul_nonneg ha0.le (sub_nonneg.mpr ha1.le))
            (sq_nonneg (Real.sqrt (x liftI1) - Real.sqrt (y liftI1)))
        linarith
      have hle :
          a * Real.sqrt (x liftI1) + (1 - a) * Real.sqrt (y liftI1) ≤
            Real.sqrt (a * x liftI1 + (1 - a) * y liftI1) := by
        by_contra hlt
        have hgt :
            Real.sqrt (a * x liftI1 + (1 - a) * y liftI1) <
              a * Real.sqrt (x liftI1) + (1 - a) * Real.sqrt (y liftI1) := not_le.mp hlt
        nlinarith [Real.sqrt_nonneg (a * x liftI1 + (1 - a) * y liftI1)]
      linarith

/-- Helper for Remark 16.46: the horizontal axis `{ (x, y) | y = 0 }` in `R2Lift`. -/
private def horizAxis : Set R2Lift.{u} :=
  {z | z liftI1 = 0}

private theorem indicator_eq_zero_of_mem {C : Set R2Lift.{u}} {x : R2Lift.{u}} (hx : x ∈ C) :
    (ι[C] x : EReal) = 0 := by
  simp [indicator_apply, hx]

private theorem indicator_eq_top_of_not_mem {C : Set R2Lift.{u}} {x : R2Lift.{u}} (hx : x ∉ C) :
    (ι[C] x : EReal) = ⊤ := by
  simp [indicator_apply, hx]

private theorem horizAxisIndicator_mem_gammaZero :
    (ι[horizAxis.{u}] : R2Lift.{u} → Set.Ioi (⊥ : EReal)) ∈ Γ₀(R2Lift.{u}) := by
  refine indicator_mem_gammaZero_of_nonempty_isClosed_convex ⟨0, rfl⟩ ?_ ?_
  · exact isClosed_eq (PiLp.continuous_apply 2 (fun _ : LiftFin2.{u} ↦ ℝ) liftI1) continuous_const
  · intro x hx y hy a b _ _ _
    have hx1 : x liftI1 = 0 := hx
    have hy1 : y liftI1 = 0 := hy
    change (a • x + b • y) liftI1 = 0
    rw [PiLp.add_apply, PiLp.smul_apply, PiLp.smul_apply, smul_eq_mul, smul_eq_mul, hx1, hy1]
    ring

private theorem horizAxisIndicator_conjugate_apply (z : R2Lift.{u}) :
    (ι[horizAxis.{u}] : R2Lift.{u} → Set.Ioi (⊥ : EReal)).asEReal∗ z =
      if z liftI0 = 0 then (0 : EReal) else ⊤ := by
  by_cases hz0 : z liftI0 = 0
  · rw [if_pos hz0, conjugate_apply]
    apply le_antisymm
    · refine iSup_le fun w ↦ ?_
      by_cases hw : w ∈ horizAxis.{u}
      · have hw1 : w liftI1 = 0 := hw
        have hinner : ⟪w, z⟫_ℝ = 0 := by
          rw [r2Lift_inner_eq, hz0, hw1]
          ring
        rw [Function.asEReal_apply, indicator_eq_zero_of_mem hw, hinner, EReal.coe_zero, sub_zero]
      · rw [Function.asEReal_apply, indicator_eq_top_of_not_mem hw, EReal.sub_top]
        exact bot_le
    · refine le_iSup_of_le (0 : R2Lift.{u}) ?_
      have h0 : (0 : R2Lift.{u}) ∈ horizAxis.{u} := rfl
      rw [Function.asEReal_apply, indicator_eq_zero_of_mem h0, inner_zero_left, EReal.coe_zero,
        sub_zero]
  · rw [if_neg hz0, conjugate_apply, EReal.eq_top_iff_forall_lt]
    intro M
    let w : R2Lift.{u} := mkR2Lift ((M + 1) / z liftI0) 0
    have hw : w ∈ horizAxis.{u} := mkR2Lift_apply_i1 _ _
    have hinner : ⟪w, z⟫_ℝ = M + 1 := by
      rw [r2Lift_inner_eq]
      dsimp only [w]
      rw [mkR2Lift_apply_i0, mkR2Lift_apply_i1, zero_mul, add_zero]
      exact div_mul_cancel₀ (M + 1) hz0
    have hlt : ((M : ℝ) : EReal) < ((M + 1 : ℝ) : EReal) :=
      EReal.coe_lt_coe_iff.mpr (by linarith)
    refine lt_of_lt_of_le hlt ?_
    refine le_iSup_of_le w ?_
    rw [Function.asEReal_apply, indicator_eq_zero_of_mem hw, hinner, sub_zero]

private theorem hypNegSqrtOwner_conjugate_apply_of_fst_zero_of_snd_neg
    {z : R2Lift.{u}} (hz0 : z liftI0 = 0) (hz1 : z liftI1 < 0) :
    hypNegSqrtOwner.{u}.asEReal∗ z = ((-1 / (4 * z liftI1) : ℝ) : EReal) := by
  rw [conjugate_apply]
  apply le_antisymm
  · refine iSup_le fun w ↦ ?_
    rw [Function.asEReal_apply, hypNegSqrtOwner_apply]
    by_cases hw : w ∈ hypSet.{u}
    · rw [hypNegSqrtValue, if_pos hw]
      have hw1 : 0 < w liftI1 := hypSet_snd_pos hw
      have hinner : ⟪w, z⟫_ℝ = w liftI1 * z liftI1 := by
        rw [r2Lift_inner_eq, hz0]
        ring
      rw [hinner, ← EReal.coe_sub, sub_neg_eq_add, EReal.coe_le_coe_iff]
      have hden_neg : 4 * z liftI1 < 0 := by linarith
      rw [le_div_iff_of_neg hden_neg]
      have hsq : Real.sqrt (w liftI1) ^ 2 = w liftI1 := Real.sq_sqrt hw1.le
      have hident :
          (w liftI1 * z liftI1 + Real.sqrt (w liftI1)) * (4 * z liftI1) + 1 =
            (2 * z liftI1 * Real.sqrt (w liftI1) + 1) ^ 2 := by
        calc
          (w liftI1 * z liftI1 + Real.sqrt (w liftI1)) * (4 * z liftI1) + 1
              = (Real.sqrt (w liftI1) ^ 2 * z liftI1 + Real.sqrt (w liftI1)) * (4 * z liftI1) + 1 := by
                  rw [hsq]
          _ = (2 * z liftI1 * Real.sqrt (w liftI1) + 1) ^ 2 := by ring
      linarith [sq_nonneg (2 * z liftI1 * Real.sqrt (w liftI1) + 1)]
    · rw [hypNegSqrtValue, if_neg hw, EReal.sub_top]
      exact bot_le
  · let w : R2Lift.{u} := mkR2Lift (4 * z liftI1 ^ 2) (1 / (4 * z liftI1 ^ 2))
    have hz1_ne : z liftI1 ≠ 0 := ne_of_lt hz1
    have h4sq_pos : 0 < 4 * z liftI1 ^ 2 := by positivity
    have hw : w ∈ hypSet.{u} := by
      change 0 < w liftI0 ∧ 1 ≤ w liftI0 * w liftI1
      dsimp only [w]
      rw [mkR2Lift_apply_i0, mkR2Lift_apply_i1]
      refine ⟨h4sq_pos, ?_⟩
      have hprod : (4 * z liftI1 ^ 2) * (1 / (4 * z liftI1 ^ 2)) = 1 := by
        field_simp
      linarith
    have hsqrt : Real.sqrt (1 / (4 * z liftI1 ^ 2)) = -1 / (2 * z liftI1) := by
      have hpos : 0 ≤ -1 / (2 * z liftI1) := by
        have hden : 2 * z liftI1 < 0 := by linarith
        exact div_nonneg_of_nonpos (by norm_num) hden.le
      rw [Real.sqrt_eq_iff_mul_self_eq (by positivity) hpos]
      field_simp
      ring
    refine le_iSup_of_le w ?_
    rw [Function.asEReal_apply, hypNegSqrtOwner_apply, hypNegSqrtValue, if_pos hw]
    have hinner : ⟪w, z⟫_ℝ = (1 / (4 * z liftI1 ^ 2)) * z liftI1 := by
      rw [r2Lift_inner_eq, hz0]
      dsimp only [w]
      rw [mkR2Lift_apply_i1]
      ring
    rw [hinner, ← EReal.coe_sub, sub_neg_eq_add]
    dsimp only [w]
    rw [mkR2Lift_apply_i1, hsqrt]
    have hval : (1 / (4 * z liftI1 ^ 2)) * z liftI1 + -1 / (2 * z liftI1) =
        -1 / (4 * z liftI1) := by
      field_simp
      ring
    rw [hval]

private theorem hypNegSqrtOwner_conjugate_apply_of_fst_zero_of_snd_nonneg
    {z : R2Lift.{u}} (hz0 : z liftI0 = 0) (hz1 : 0 ≤ z liftI1) :
    hypNegSqrtOwner.{u}.asEReal∗ z = ⊤ := by
  rw [conjugate_apply, EReal.eq_top_iff_forall_lt]
  intro M
  let t : ℝ := |M| + 1
  have ht_ge_one : 1 ≤ t := by
    dsimp [t]
    linarith [abs_nonneg M]
  have ht_nonneg : 0 ≤ t := by linarith
  let w : R2Lift.{u} := mkR2Lift 1 (t ^ 2)
  have hw : w ∈ hypSet.{u} := by
    change 0 < w liftI0 ∧ 1 ≤ w liftI0 * w liftI1
    dsimp only [w]
    rw [mkR2Lift_apply_i0, mkR2Lift_apply_i1, one_mul]
    exact ⟨by norm_num, by nlinarith⟩
  have hinner : ⟪w, z⟫_ℝ = t ^ 2 * z liftI1 := by
    rw [r2Lift_inner_eq, hz0]
    dsimp only [w]
    rw [mkR2Lift_apply_i1]
    ring
  have hlt : M < t ^ 2 * z liftI1 + t := by
    have hterm : 0 ≤ t ^ 2 * z liftI1 := mul_nonneg (sq_nonneg t) hz1
    dsimp [t]
    linarith [le_abs_self M]
  refine lt_of_lt_of_le (EReal.coe_lt_coe_iff.mpr hlt) ?_
  refine le_iSup_of_le w ?_
  rw [Function.asEReal_apply, hypNegSqrtOwner_apply, hypNegSqrtValue, if_pos hw, hinner]
  rw [← EReal.coe_sub, sub_neg_eq_add]
  dsimp only [w]
  rw [mkR2Lift_apply_i1, Real.sqrt_sq ht_nonneg]

private abbrev remark1646F : R2Lift.{u} → Set.Ioi (⊥ : EReal) :=
  hypNegSqrtOwner.{u}∗[hypNegSqrtOwner_mem_gammaZero.{u}]

private abbrev remark1646G : R2Lift.{u} → Set.Ioi (⊥ : EReal) :=
  (ι[horizAxis.{u}] : R2Lift.{u} → Set.Ioi (⊥ : EReal))∗[horizAxisIndicator_mem_gammaZero.{u}]

private theorem remark1646_primalSum_apply (z : R2Lift.{u}) :
    ((remark1646F.{u} + remark1646G.{u}) z : EReal) =
      if z liftI0 = 0 ∧ z liftI1 < 0 then ((-1 / (4 * z liftI1) : ℝ) : EReal) else ⊤ := by
  change (remark1646F.{u} z : EReal) + (remark1646G.{u} z : EReal) = _
  have hf_val : (remark1646F.{u} z : EReal) = hypNegSqrtOwner.{u}.asEReal∗ z := rfl
  have hg_val : (remark1646G.{u} z : EReal) =
      (ι[horizAxis.{u}] : R2Lift.{u} → Set.Ioi (⊥ : EReal)).asEReal∗ z := rfl
  rw [hf_val, hg_val, horizAxisIndicator_conjugate_apply]
  by_cases hz0 : z liftI0 = 0
  · rw [if_pos hz0, add_zero]
    by_cases hz1 : z liftI1 < 0
    · rw [if_pos ⟨hz0, hz1⟩]
      exact hypNegSqrtOwner_conjugate_apply_of_fst_zero_of_snd_neg hz0 hz1
    · rw [if_neg (fun h ↦ hz1 h.2)]
      exact hypNegSqrtOwner_conjugate_apply_of_fst_zero_of_snd_nonneg hz0 (not_lt.mp hz1)
  · rw [if_neg hz0, if_neg (fun h ↦ hz0 h.1)]
    have hf_ne_bot : hypNegSqrtOwner.{u}.asEReal∗ z ≠ ⊥ := ne_of_gt (remark1646F.{u} z).2
    exact EReal.add_top_of_ne_bot hf_ne_bot

private theorem remark1646_primalSum_conjugate_apply_of_neg
    {u : R2Lift.{u}} (hu1 : u liftI1 < 0) :
    (remark1646F.{u} + remark1646G.{u}).asEReal∗ u = ⊤ := by
  rw [conjugate_apply, EReal.eq_top_iff_forall_lt]
  intro M
  let t : ℝ := max 1 ((|M| + 2) / (-u liftI1))
  have ht_ge_one : 1 ≤ t := le_max_left _ _
  have ht_pos : 0 < t := by linarith
  have ht_ne : t ≠ 0 := ne_of_gt ht_pos
  have hneg_u1_pos : 0 < -u liftI1 := by linarith
  have ht_ge_ratio : (|M| + 2) / (-u liftI1) ≤ t := le_max_right _ _
  have htu : |M| + 2 ≤ t * (-u liftI1) := (div_le_iff₀ hneg_u1_pos).mp ht_ge_ratio
  have htu' : |M| + 2 ≤ -t * u liftI1 := by
    linarith [show -t * u liftI1 = t * (-u liftI1) by ring]
  let z : R2Lift.{u} := mkR2Lift 0 (-t)
  have hz_cond : z liftI0 = 0 ∧ z liftI1 < 0 := by
    dsimp only [z]
    rw [mkR2Lift_apply_i0, mkR2Lift_apply_i1]
    exact ⟨rfl, by linarith⟩
  have hinner : ⟪z, u⟫_ℝ = -t * u liftI1 := by
    rw [r2Lift_inner_eq]
    dsimp only [z]
    rw [mkR2Lift_apply_i0, mkR2Lift_apply_i1]
    ring
  have hrec : -1 / 4 ≤ -1 / (4 * t) := by
    have h4t : 4 ≤ 4 * t := by linarith
    rw [neg_div, neg_div, neg_le_neg_iff]
    exact one_div_le_one_div_of_le (by norm_num) h4t
  have hlt : M < -t * u liftI1 - (-1 / (4 * (-t))) := by
    have hEq : -t * u liftI1 - (-1 / (4 * (-t))) = -t * u liftI1 + (-1 / (4 * t)) := by
      field_simp
      ring
    rw [hEq]
    linarith [le_abs_self M]
  refine lt_of_lt_of_le (EReal.coe_lt_coe_iff.mpr hlt) ?_
  refine le_iSup_of_le z ?_
  rw [Function.asEReal_apply, remark1646_primalSum_apply z, if_pos hz_cond, hinner]
  dsimp only [z]
  rw [mkR2Lift_apply_i1, ← EReal.coe_sub]

private theorem remark1646_primalSum_conjugate_apply_of_zero
    {u : R2Lift.{u}} (hu1 : u liftI1 = 0) :
    (remark1646F.{u} + remark1646G.{u}).asEReal∗ u = 0 := by
  apply le_antisymm
  · rw [conjugate_apply]
    refine iSup_le fun z ↦ ?_
    rw [Function.asEReal_apply, remark1646_primalSum_apply z]
    by_cases hz : z liftI0 = 0 ∧ z liftI1 < 0
    · rw [if_pos hz]
      have hinner : ⟪z, u⟫_ℝ = 0 := by
        rw [r2Lift_inner_eq, hz.1, hu1]
        ring
      rw [hinner, ← EReal.coe_sub, ← EReal.coe_zero, EReal.coe_le_coe_iff]
      have hden : 4 * z liftI1 < 0 := by linarith [hz.2]
      have hpos : 0 < -1 / (4 * z liftI1) := div_pos_of_neg_of_neg (by norm_num) hden
      linarith
    · rw [if_neg hz, EReal.sub_top]
      exact bot_le
  · have hge_neg_eps :
        ∀ ε : ℝ, 0 < ε → ((-ε : ℝ) : EReal) ≤ (remark1646F.{u} + remark1646G.{u}).asEReal∗ u := by
      intro ε hε
      have hε_ne : ε ≠ 0 := ne_of_gt hε
      let z : R2Lift.{u} := mkR2Lift 0 (-1 / (4 * ε))
      have hz1_neg : -1 / (4 * ε) < 0 := div_neg_of_neg_of_pos (by norm_num) (by linarith)
      have hz_cond : z liftI0 = 0 ∧ z liftI1 < 0 := by
        dsimp only [z]
        rw [mkR2Lift_apply_i0, mkR2Lift_apply_i1]
        exact ⟨rfl, hz1_neg⟩
      have hinner : ⟪z, u⟫_ℝ = 0 := by
        rw [r2Lift_inner_eq, hu1]
        dsimp only [z]
        rw [mkR2Lift_apply_i0]
        ring
      rw [conjugate_apply]
      refine le_iSup_of_le z ?_
      rw [Function.asEReal_apply, remark1646_primalSum_apply z, if_pos hz_cond, hinner]
      dsimp only [z]
      rw [mkR2Lift_apply_i1, ← EReal.coe_sub, EReal.coe_le_coe_iff]
      have hden : 4 * (-1 / (4 * ε)) = -1 / ε := by
        field_simp
      have hval : 0 - -1 / (4 * (-1 / (4 * ε))) = -ε := by
        rw [hden]
        field_simp
        ring
      linarith
    by_contra hnot
    let v : EReal := (remark1646F.{u} + remark1646G.{u}).asEReal∗ u
    have hlt : v < (0 : EReal) := lt_of_not_ge hnot
    have hv_ne_top : v ≠ ⊤ := ne_top_of_lt hlt
    have hv_ne_bot : v ≠ ⊥ :=
      ne_of_gt (lt_of_lt_of_le (EReal.bot_lt_coe (-1 : ℝ)) (hge_neg_eps 1 (by norm_num)))
    have hv_eq : ((v.toReal : ℝ) : EReal) = v := EReal.coe_toReal hv_ne_top hv_ne_bot
    have hr_neg : v.toReal < 0 := by
      rw [← hv_eq, ← EReal.coe_zero, EReal.coe_lt_coe_iff] at hlt
      exact hlt
    have hhalf : ((-(-v.toReal / 2) : ℝ) : EReal) ≤ v := hge_neg_eps (-v.toReal / 2) (by linarith)
    have hhalf' : ((-(-v.toReal / 2) : ℝ) : EReal) ≤ ((v.toReal : ℝ) : EReal) := by
      rwa [hv_eq]
    rw [EReal.coe_le_coe_iff] at hhalf'
    linarith

private theorem remark1646_primalSum_conjugate_apply_of_pos
    {u : R2Lift.{u}} (hu1 : 0 < u liftI1) :
    (remark1646F.{u} + remark1646G.{u}).asEReal∗ u = ((-Real.sqrt (u liftI1) : ℝ) : EReal) := by
  rw [conjugate_apply]
  apply le_antisymm
  · refine iSup_le fun z ↦ ?_
    rw [Function.asEReal_apply, remark1646_primalSum_apply z]
    by_cases hz : z liftI0 = 0 ∧ z liftI1 < 0
    · rw [if_pos hz]
      have hinner : ⟪z, u⟫_ℝ = z liftI1 * u liftI1 := by
        rw [r2Lift_inner_eq, hz.1]
        ring
      rw [hinner, ← EReal.coe_sub, EReal.coe_le_coe_iff]
      let t : ℝ := -z liftI1
      have ht_pos : 0 < t := by dsimp [t]; linarith [hz.2]
      have ht_ne : t ≠ 0 := ne_of_gt ht_pos
      have hz1_ne : z liftI1 ≠ 0 := ne_of_lt hz.2
      have h4t_pos : 0 < 4 * t := by linarith
      have hsub_eq : z liftI1 * u liftI1 - -1 / (4 * z liftI1) = -(t * u liftI1 + 1 / (4 * t)) := by
        dsimp [t]
        field_simp
        ring
      rw [hsub_eq]
      have hbound : Real.sqrt (u liftI1) ≤ t * u liftI1 + 1 / (4 * t) := by
        have hsq : Real.sqrt (u liftI1) ^ 2 = u liftI1 := Real.sq_sqrt hu1.le
        have hmul : 4 * t * Real.sqrt (u liftI1) ≤ 4 * t * (t * u liftI1 + 1 / (4 * t)) := by
          have hrhs : 4 * t * (t * u liftI1 + 1 / (4 * t)) = 4 * t ^ 2 * u liftI1 + 1 := by
            field_simp
          rw [hrhs]
          have hident :
              4 * t ^ 2 * u liftI1 + 1 - 4 * t * Real.sqrt (u liftI1) =
                (2 * t * Real.sqrt (u liftI1) - 1) ^ 2 := by
            calc
              4 * t ^ 2 * u liftI1 + 1 - 4 * t * Real.sqrt (u liftI1)
                  = 4 * t ^ 2 * Real.sqrt (u liftI1) ^ 2 + 1 - 4 * t * Real.sqrt (u liftI1) := by
                      rw [hsq]
              _ = (2 * t * Real.sqrt (u liftI1) - 1) ^ 2 := by ring
          linarith [sq_nonneg (2 * t * Real.sqrt (u liftI1) - 1)]
        nlinarith
      linarith
    · rw [if_neg hz, EReal.sub_top]
      exact bot_le
  · have hsqrt_pos : 0 < Real.sqrt (u liftI1) := Real.sqrt_pos.mpr hu1
    have hsqrt_ne : Real.sqrt (u liftI1) ≠ 0 := ne_of_gt hsqrt_pos
    let z : R2Lift.{u} := mkR2Lift 0 (-1 / (2 * Real.sqrt (u liftI1)))
    have hz1_neg : -1 / (2 * Real.sqrt (u liftI1)) < 0 :=
      div_neg_of_neg_of_pos (by norm_num) (by linarith)
    have hz_cond : z liftI0 = 0 ∧ z liftI1 < 0 := by
      dsimp only [z]
      rw [mkR2Lift_apply_i0, mkR2Lift_apply_i1]
      exact ⟨rfl, hz1_neg⟩
    have hinner : ⟪z, u⟫_ℝ = (-1 / (2 * Real.sqrt (u liftI1))) * u liftI1 := by
      rw [r2Lift_inner_eq]
      dsimp only [z]
      rw [mkR2Lift_apply_i0, mkR2Lift_apply_i1]
      ring
    refine le_iSup_of_le z ?_
    rw [Function.asEReal_apply, remark1646_primalSum_apply z, if_pos hz_cond, hinner]
    dsimp only [z]
    rw [mkR2Lift_apply_i1, ← EReal.coe_sub]
    have hsq : Real.sqrt (u liftI1) ^ 2 = u liftI1 := Real.sq_sqrt hu1.le
    have h1 : (-1 / (2 * Real.sqrt (u liftI1))) * u liftI1 = -Real.sqrt (u liftI1) / 2 := by
      calc
        (-1 / (2 * Real.sqrt (u liftI1))) * u liftI1
            = (-1 / (2 * Real.sqrt (u liftI1))) * Real.sqrt (u liftI1) ^ 2 := by rw [hsq]
        _ = -Real.sqrt (u liftI1) / 2 := by
              field_simp
    have h2 : 4 * (-1 / (2 * Real.sqrt (u liftI1))) = -2 / Real.sqrt (u liftI1) := by
      field_simp
      ring
    have h3 : -1 / (4 * (-1 / (2 * Real.sqrt (u liftI1)))) = Real.sqrt (u liftI1) / 2 := by
      rw [h2]
      field_simp
    have hval :
        (-1 / (2 * Real.sqrt (u liftI1))) * u liftI1 -
            -1 / (4 * (-1 / (2 * Real.sqrt (u liftI1)))) =
          -Real.sqrt (u liftI1) := by
      rw [h1, h3]
      ring
    rw [hval]

/-- Helper for Remark 16.46: a replacement asymmetric witness should package the true missing
premise, namely a concrete `Γ₀` pair with intersecting domains, the Chapter 16 sum rule, and one
dual point where `(f + g)^*` differs from `f^* □ g^*`. -/
theorem existsRemark1646WitnessWithConjugateGap :
    ∃ (K : Type u) (_ : NormedAddCommGroup K) (_ : InnerProductSpace ℝ K)
      (_ : CompleteSpace K) (f g : K → Set.Ioi (⊥ : EReal))
      (hf : f ∈ Γ₀(K)) (hg : g ∈ Γ₀(K)) (u : K),
      (effectiveDomain f ∩ effectiveDomain g).Nonempty ∧
        ((∂ (f + g) : SetValuedOperator K K) = ∂ f + ∂ g) ∧
        u ∈ dom ((f + g).asEReal∗) ∧
        (f + g).asEReal∗ u ≠ ((((f∗[hf]) □ (g∗[hg])) : K → EReal) u) := by
  have hf : remark1646F.{u} ∈ Γ₀(R2Lift.{u}) :=
    gammaZeroConjugate_mem_gammaZero hypNegSqrtOwner_mem_gammaZero.{u}
  have hg : remark1646G.{u} ∈ Γ₀(R2Lift.{u}) :=
    gammaZeroConjugate_mem_gammaZero horizAxisIndicator_mem_gammaZero.{u}
  have hf_conj : remark1646F.{u}.asEReal∗ = hypNegSqrtOwner.{u}.asEReal := by
    have hfeq : remark1646F.{u}.asEReal = hypNegSqrtOwner.{u}.asEReal∗ :=
      funext fun x ↦ gammaZeroConjugate_apply hypNegSqrtOwner.{u} hypNegSqrtOwner_mem_gammaZero.{u} x
    rw [hfeq]
    exact biconjugate_eq_of_mem_gammaZero hypNegSqrtOwner_mem_gammaZero.{u}
  have hg_conj :
      remark1646G.{u}.asEReal∗ = (ι[horizAxis.{u}] : R2Lift.{u} → Set.Ioi (⊥ : EReal)).asEReal := by
    have hgeq :
        remark1646G.{u}.asEReal = (ι[horizAxis.{u}] : R2Lift.{u} → Set.Ioi (⊥ : EReal)).asEReal∗ :=
      funext fun x ↦
        gammaZeroConjugate_apply
          (ι[horizAxis.{u}] : R2Lift.{u} → Set.Ioi (⊥ : EReal))
          horizAxisIndicator_mem_gammaZero.{u} x
    rw [hgeq]
    exact biconjugate_eq_of_mem_gammaZero horizAxisIndicator_mem_gammaZero.{u}
  have hdom : (effectiveDomain remark1646F.{u} ∩ effectiveDomain remark1646G.{u}).Nonempty := by
    refine ⟨mkR2Lift 0 (-1), ?_, ?_⟩
    · rw [mem_effectiveDomain_iff]
      have hval : (remark1646F.{u} (mkR2Lift 0 (-1)) : EReal) = ((-1 / (4 * (-1 : ℝ)) : ℝ) : EReal) := by
        rw [gammaZeroConjugate_apply]
        have h := hypNegSqrtOwner_conjugate_apply_of_fst_zero_of_snd_neg
          (z := mkR2Lift.{u} 0 (-1)) (mkR2Lift_apply_i0 0 (-1))
          (by rw [mkR2Lift_apply_i1]; norm_num)
        rw [mkR2Lift_apply_i1] at h
        exact h
      rw [hval]
      exact EReal.coe_lt_top _
    · rw [mem_effectiveDomain_iff]
      have hval : (remark1646G.{u} (mkR2Lift 0 (-1)) : EReal) = (0 : EReal) := by
        rw [gammaZeroConjugate_apply]
        have h := horizAxisIndicator_conjugate_apply (mkR2Lift.{u} 0 (-1))
        rw [mkR2Lift_apply_i0, if_pos rfl] at h
        exact h
      rw [hval, ← EReal.coe_zero]
      exact EReal.coe_lt_top 0
  have hfg : remark1646F.{u} + remark1646G.{u} ∈ Γ₀(R2Lift.{u}) :=
    pointwiseAdd_mem_gammaZero remark1646F.{u} remark1646G.{u} hf hg hdom
  have hsub :
      (∂ (remark1646F.{u} + remark1646G.{u}) : SetValuedOperator R2Lift.{u} R2Lift.{u}) =
        ∂ remark1646F.{u} + ∂ remark1646G.{u} := by
    ext x u
    constructor
    · intro hu
      have hx_dom : x ∈ effectiveDomain (remark1646F.{u} + remark1646G.{u}) :=
        mem_effectiveDomain_of_mem_subdifferential_local hfg hu
      have hx_cond : x liftI0 = 0 ∧ x liftI1 < 0 := by
        by_contra hnot
        have htop : ((remark1646F.{u} + remark1646G.{u}) x : EReal) = ⊤ := by
          rw [remark1646_primalSum_apply x, if_neg hnot]
        rw [mem_effectiveDomain_iff, htop] at hx_dom
        exact lt_irrefl (⊤ : EReal) hx_dom
      have hu_dom : u ∈ dom ((remark1646F.{u} + remark1646G.{u}).asEReal∗) :=
        mem_dom_conjugate_of_mem_subdifferential hfg hu
      have hu1_nonneg : 0 ≤ u liftI1 := by
        by_contra hnot
        have htop : (remark1646F.{u} + remark1646G.{u}).asEReal∗ u = ⊤ :=
          remark1646_primalSum_conjugate_apply_of_neg (not_le.mp hnot)
        rw [mem_dom_iff, htop] at hu_dom
        exact lt_irrefl (⊤ : EReal) hu_dom
      have hu1_ne_zero : u liftI1 ≠ 0 := by
        intro hu1_zero
        have hfy :=
          (mem_subdifferential_iff_fenchel_young_eq
            (remark1646F.{u} + remark1646G.{u}) hfg.2.nonempty x u).1 hu
        rw [remark1646_primalSum_apply x, if_pos hx_cond,
          remark1646_primalSum_conjugate_apply_of_zero hu1_zero, add_zero] at hfy
        have hinner : ⟪x, u⟫_ℝ = 0 := by
          rw [r2Lift_inner_eq, hx_cond.1, hu1_zero]
          ring
        rw [hinner, EReal.coe_eq_coe_iff] at hfy
        have hden_ne : 4 * x liftI1 ≠ 0 := by linarith [hx_cond.2]
        have hneg1 : (-1 : ℝ) = 0 := (div_eq_zero_iff.mp hfy).resolve_right hden_ne
        norm_num at hneg1
      have hu1_pos : 0 < u liftI1 := lt_of_le_of_ne hu1_nonneg (Ne.symm hu1_ne_zero)
      let y : R2Lift.{u} := mkR2Lift (1 / u liftI1) (u liftI1)
      have hyC : y ∈ hypSet.{u} := by
        change 0 < y liftI0 ∧ 1 ≤ y liftI0 * y liftI1
        dsimp only [y]
        rw [mkR2Lift_apply_i0, mkR2Lift_apply_i1]
        refine ⟨div_pos one_pos hu1_pos, ?_⟩
        rw [one_div_mul_cancel hu1_ne_zero]
      have huyD : u - y ∈ horizAxis.{u} := by
        change (u - y) liftI1 = 0
        rw [PiLp.sub_apply]
        dsimp only [y]
        rw [mkR2Lift_apply_i1, sub_self]
      have hval :
          (remark1646F.{u} + remark1646G.{u}).asEReal∗ u =
            remark1646F.{u}.asEReal∗ y + remark1646G.{u}.asEReal∗ (u - y) := by
        rw [remark1646_primalSum_conjugate_apply_of_pos hu1_pos, hf_conj, hg_conj]
        rw [Function.asEReal_apply, Function.asEReal_apply]
        rw [hypNegSqrtOwner_apply, hypNegSqrtValue, if_pos hyC, indicator_eq_zero_of_mem huyD,
          add_zero]
        dsimp only [y]
        rw [mkR2Lift_apply_i1]
      exact subgradientSplit_of_memSubdifferential_pointwiseAdd_of_pointwiseExactValue
        hf hg hdom hu hval
    · intro hu
      rcases Set.mem_add.mp hu with ⟨v, hv, w, hw, rfl⟩
      rw [mem_subdifferential_iff] at hv hw ⊢
      intro y
      have hadd := add_le_add (hv y) (hw y)
      calc
        ((⟪y - x, v + w⟫_ℝ : ℝ) : EReal) + ((remark1646F.{u} + remark1646G.{u}) x : EReal)
            = (((⟪y - x, v⟫_ℝ : ℝ) : EReal) + ((⟪y - x, w⟫_ℝ : ℝ) : EReal)) +
                ((remark1646F.{u} x : EReal) + (remark1646G.{u} x : EReal)) := by
                  rw [inner_add_right, EReal.coe_add]
                  rfl
        _ = (((⟪y - x, v⟫_ℝ : ℝ) : EReal) + (remark1646F.{u} x : EReal)) +
              (((⟪y - x, w⟫_ℝ : ℝ) : EReal) + (remark1646G.{u} x : EReal)) := by
                rw [add_add_add_comm]
        _ ≤ (remark1646F.{u} y : EReal) + (remark1646G.{u} y : EReal) := hadd
        _ = ((remark1646F.{u} + remark1646G.{u}) y : EReal) := rfl
  have hzero_conj : (remark1646F.{u} + remark1646G.{u}).asEReal∗ (0 : R2Lift.{u}) = 0 :=
    remark1646_primalSum_conjugate_apply_of_zero rfl
  have hzero_dom : (0 : R2Lift.{u}) ∈ dom ((remark1646F.{u} + remark1646G.{u}).asEReal∗) := by
    rw [mem_dom_iff, hzero_conj, ← EReal.coe_zero]
    exact EReal.coe_lt_top 0
  have hzero_inf :
      ((((remark1646F.{u}∗[hf]) □ (remark1646G.{u}∗[hg])) : R2Lift.{u} → EReal) (0 : R2Lift.{u})) =
        ⊤ := by
    change
      (⨅ y : R2Lift.{u},
        ((remark1646F.{u}∗[hf] y : Set.Ioi (⊥ : EReal)) : EReal) +
          ((remark1646G.{u}∗[hg] ((0 : R2Lift.{u}) - y) : Set.Ioi (⊥ : EReal)) : EReal)) = ⊤
    refine iInf_eq_top.mpr fun y ↦ ?_
    have hfy :
        ((remark1646F.{u}∗[hf] y : Set.Ioi (⊥ : EReal)) : EReal) =
          (hypNegSqrtOwner.{u} y : EReal) := by
      rw [gammaZeroConjugate_apply, hf_conj]
    have hgy :
        ((remark1646G.{u}∗[hg] ((0 : R2Lift.{u}) - y) : Set.Ioi (⊥ : EReal)) : EReal) =
          (ι[horizAxis.{u}] (-y) : EReal) := by
      rw [zero_sub, gammaZeroConjugate_apply, hg_conj]
    rw [hfy, hgy]
    by_cases hyC : y ∈ hypSet.{u}
    · have hy1_pos : 0 < y liftI1 := hypSet_snd_pos hyC
      have hnyD : -y ∉ horizAxis.{u} := by
        change (-y) liftI1 ≠ 0
        rw [PiLp.neg_apply]
        linarith
      rw [indicator_eq_top_of_not_mem hnyD]
      exact EReal.add_top_of_ne_bot (ne_of_gt (hypNegSqrtOwner.{u} y).2)
    · rw [hypNegSqrtOwner_apply, hypNegSqrtValue, if_neg hyC]
      exact EReal.top_add_of_ne_bot
        (ne_of_gt ((ι[horizAxis.{u}] : R2Lift.{u} → Set.Ioi (⊥ : EReal)) (-y)).2)
  have hgap :
      (remark1646F.{u} + remark1646G.{u}).asEReal∗ (0 : R2Lift.{u}) ≠
        ((((remark1646F.{u}∗[hf]) □ (remark1646G.{u}∗[hg])) : R2Lift.{u} → EReal)
          (0 : R2Lift.{u})) := by
    rw [hzero_conj, hzero_inf, ← EReal.coe_zero]
    exact EReal.coe_ne_top 0
  exact ⟨R2Lift.{u}, inferInstance, inferInstance, inferInstance,
    remark1646F.{u}, remark1646G.{u}, hf, hg, 0, hdom, hsub, hzero_dom, hgap⟩

/-- Helper for Remark 16.46: package the final existential counterexample from the replacement
asymmetric witness family. -/
theorem existsAsymmetricCounterexampleDataFromRegularizedEpigraphPair :
    ∃ (K : Type u) (_ : NormedAddCommGroup K) (_ : InnerProductSpace ℝ K)
      (_ : CompleteSpace K) (f g : K → Set.Ioi (⊥ : EReal))
      (hf : f ∈ Γ₀(K)) (hg : g ∈ Γ₀(K)),
      (effectiveDomain f ∩ effectiveDomain g).Nonempty ∧
        ((∂ (f + g) : SetValuedOperator K K) = ∂ f + ∂ g) ∧
        ¬ ExactDualInfimalConvolutionFormula hf hg (ContinuousLinearMap.id ℝ K) := by
  -- The exported existential is now just a wrapper: once the replacement witness exposes a raw
  -- pointwise gap, the generic identity-map obstruction closes the nonexactness clause.
  rcases existsRemark1646WitnessWithConjugateGap with
    ⟨K, hN, hI, hC, f, g, hf, hg, u, hdom, hsubdiff, _hu_dom, hgap⟩
  letI := hN
  letI := hI
  letI := hC
  refine ⟨K, hN, hI, hC, f, g, hf, hg, hdom, hsubdiff, ?_⟩
  exact notExactDualInfimalConvolutionFormulaId_of_conjugateGapAt hf hg hgap

/-- Remark 16.46 (3): there is a Hilbert-space counterexample showing that
`∂ (f + g) = ∂ f + ∂ g` does not imply the exact dual conjugate formula
`(f + g)^* = f^* \boxdot g^*` in general. -/
theorem exists_counterexample_to_conjugate_formula_of_subdifferential_add_eq_add :
    ∃ (K : Type u) (_ : NormedAddCommGroup K) (_ : InnerProductSpace ℝ K)
      (_ : CompleteSpace K) (f g : K → Set.Ioi (⊥ : EReal))
      (hf : f ∈ Γ₀(K)) (hg : g ∈ Γ₀(K)),
      (effectiveDomain f ∩ effectiveDomain g).Nonempty ∧
        ((∂ (f + g) : SetValuedOperator K K) = ∂ f + ∂ g) ∧
        ¬ ExactDualInfimalConvolutionFormula hf hg (ContinuousLinearMap.id ℝ K) := by
  -- The target is reduced to one replacement witness-packaging helper after the
  -- exhausted Example 3.41 route was retired.
  exact existsAsymmetricCounterexampleDataFromRegularizedEpigraphPair

end SubdifferentialCalculus

end

end ERealFunction
