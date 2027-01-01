/-
Copyright (c) 2026 Chenyi Li, Benqi Liu, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSES/APACHE-2.0.txt.
Authors: Chenyi Li, Benqi Liu, Zaiwen Wen, Yin Liu
Adapted by Yin Liu. See AUTHORSHIP.md for the source notices.
-/

-- Adapted line-search uniqueness and a direct proof for both update rules.
import Book.Theorem_6
import Book.Theorem_10
import ReasLib.Optimization.BFGS.Extensions

noncomputable section
namespace BFGS.Ext
/-- Strict convexity makes exact line-search parameters unique on a nonzero ray. -/
private theorem exactLineSearch_parameter_eq
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {F : E → ℝ} (hstrict : StrictConvexOn ℝ Set.univ F)
    {z d : E} (hd : d ≠ 0) {a b : ℝ}
    (ha : LineSearch.IsExact F z d a) (hb : LineSearch.IsExact F z d b) : a = b := by
  -- Pull strict convexity back along the injective affine parametrization of the ray.
  let f : ℝ → ℝ := F ∘ AffineMap.lineMap z (z + d)
  have hEndpointsNe : z ≠ z + d := by
    intro hzd
    apply hd
    calc
      d = (z + d) - z := by abel
      _ = z - z := by rw [← hzd]
      _ = 0 := sub_self z
  have hLineInjective :
      Function.Injective (AffineMap.lineMap (k := ℝ) z (z + d)) := by
    exact AffineMap.lineMap_injective (V1 := E) (P1 := E) ℝ hEndpointsNe
  have hfStrict : StrictConvexOn ℝ Set.univ f := by
    refine ⟨convex_univ, ?_⟩
    intro r _ t _ hrt c e hc he hce
    have hImageNe : AffineMap.lineMap z (z + d) r ≠
        AffineMap.lineMap z (z + d) t := hLineInjective.ne hrt
    have h := hstrict.2 (Set.mem_univ _) (Set.mem_univ _) hImageNe hc he hce
    simpa only [f, Function.comp_apply, Convex.combo_affine_apply hce] using h
  have hLine (t : ℝ) : AffineMap.lineMap z (z + d) t = z + t • d := by
    rw [AffineMap.lineMap_apply_module']
    module
  have hfLine : f = fun t : ℝ ↦ F (z + t • d) := by
    funext t
    exact congrArg F (hLine t)
  have haData := (LineSearch.isExact_iff F z d a).mp ha
  have hbData := (LineSearch.isExact_iff F z d b).mp hb
  have haMin : IsMinOn f (Set.Ici 0) a := by
    rw [hfLine]
    exact haData.2
  have hbMin : IsMinOn f (Set.Ici 0) b := by
    rw [hfLine]
    exact hbData.2
  have hfRay : StrictConvexOn ℝ (Set.Ici 0) f := by
    refine ⟨convex_Ici 0, ?_⟩
    intro r _ t _ hrt c e hc he hce
    exact hfStrict.2 (Set.mem_univ _) (Set.mem_univ _) hrt hc he hce
  exact hfRay.eq_of_isMinOn haMin hbMin haData.1 hbData.1


variable {n : ℕ} {F : Space n → ℝ} {x : ℕ → Space n} {V : Submodule ℝ (Space n)}
local notation "A" => Matrix.toLpLin 2 2

theorem unique (r : Rule) (hc : StrictConvexOn ℝ Set.univ F)
    (hx : ExactRun r F x) {z : ℕ → Space n} (hz : ExactRun r F z) (h0 : z 0 = x 0) :
    z = x := by
  funext k
  induction k using Nat.strong_induction_on with
  | h k ih =>
    cases k with
    | zero => exact h0
    | succ k =>
      obtain ⟨a, ha, he⟩ := hx k
      obtain ⟨b, hb, hf⟩ := hz k
      have hd := causal r F (x := z) (z := x) (k := k) (fun i hi => ih i (by omega))
      rw [hd, ih k (by omega)] at hb hf
      rw [hf, he]
      by_cases h : direction r F x k = 0
      · simp [h]
      · rw [exactLineSearch_parameter_eq hc h ha hb]

variable (h : Geometry F x V) (hd : Differentiable ℝ F) (hc : StrictConvexOn ℝ Set.univ F)
include h hd hc

theorem curvature (k : ℕ) : 0 < inner ℝ (Y F x k) (S x k) :=
  BFGS.inner_gradient_sub_pos_of_strictConvexOn F hd hc (h.inj.ne (Nat.lt_succ_self k).ne)

theorem hist (r : Rule) (k j : ℕ) : Stable V (history r F x k j) := by
  induction j with
  | zero =>
    apply scalar_stable
    cases r with
    | convex => exact zero_lt_one
    | limited m hm γ hγ => exact hγ k
  | succ j ih =>
    rw [history]
    split
    · exact ih
    have hs : S x j ∈ V := V.sub_mem (h.points _) (h.points _)
    have hy : Y F x j ∈ V := V.sub_mem (h.grad _) (h.grad _)
    have hp : 0 < dotProduct (S x j).ofLp (Y F x j).ofLp := by
      simpa only [EuclideanSpace.inner_eq_star_dotProduct, star_trivial] using curvature h hd hc j
    cases r with
    | convex θ hθ => exact (broyden ih hs hy hp (hθ j)).1
    | limited => exact (dfp ih hy hs (by rw [dotProduct_comm]; exact hp)).1

set_option maxHeartbeats 1800000 in
theorem direction_scale (r : Rule) (k : ℕ) :
    ∃ a : ℝ, 0 < a ∧ S x k = a • direction r F x k := by
  cases k with
  | zero =>
    obtain ⟨b, hb, hs⟩ := initialStep F hd hc (h.inj.ne (by decide : (0 : ℕ) ≠ 1))
      (h.nz 0) h.first (h.orth 0)
    cases r with
    | convex θ hθ =>
      simp only [direction, history, seed, one_smul]
      refine ⟨b, hb, BFGS.eq_smul_searchDirection_of_toLpLin_eq_neg_smul
        (B := (1 : Mat n)) Matrix.PosDef.one ?_⟩
      rw [Matrix.toLpLin_one, LinearMap.id_apply]
      exact hs
    | limited m hm γ hγ =>
      refine ⟨b / γ 0, div_pos hb (hγ 0), ?_⟩
      simp only [S, direction, history, seed, map_smul, Matrix.toLpLin_one, LinearMap.smul_apply,
        LinearMap.id_apply, smul_neg, smul_smul, div_mul_cancel₀ _ (hγ 0).ne', hs, neg_smul]
  | succ k =>
    have hs : S x k ∈ V := V.sub_mem (h.points _) (h.points _)
    have hy : Y F x k ∈ V := V.sub_mem (h.grad _) (h.grad _)
    have hp : 0 < dotProduct (S x k).ofLp (Y F x k).ofLp := by
      simpa only [EuclideanSpace.inner_eq_star_dotProduct, star_trivial] using curvature h hd hc k
    have hn : S x k ≠ 0 := sub_ne_zero.mpr (h.inj.ne (Nat.lt_succ_self k).ne')
    have hny : Y F x k ≠ 0 := by
      intro hz
      have ht := curvature h hd hc k
      simp [hz] at ht
    have hg := h.grad (k + 1)
    have hs' : S x (k + 1) ∈ V := V.sub_mem (h.points _) (h.points _)
    have hn' : S x (k + 1) ≠ 0 := sub_ne_zero.mpr (h.inj.ne (Nat.lt_succ_self _).ne')
    have ho : inner ℝ (S x k) (gradient F (x (k + 1))) = 0 := by
      rw [real_inner_comm]; exact h.orth k
    have hy' : inner ℝ (Y F x k) (S x (k + 1)) = 0 := by
      obtain ⟨c, he⟩ := Submodule.mem_span_singleton.mp (h.parallel k)
      have hne : c ≠ 0 := by
        intro hz
        rw [hz, zero_smul] at he
        exact h.nz _ he.symm
      have hh : inner ℝ (c • Y F x k) (S x (k + 1)) = 0 := by
        rw [Y, he]; exact h.orth (k + 1)
      rw [real_inner_smul_left] at hh
      exact (mul_eq_zero.mp hh).resolve_left hne
    have hneg : inner ℝ (gradient F (x (k + 1))) (S x (k + 1)) < 0 := by
      have hu := curvature h hd hc (k + 1)
      rw [Y, inner_sub_left, show inner ℝ (gradient F (x (k + 1 + 1))) (S x (k + 1)) = 0 from h.orth _] at hu
      linarith
    have pos (B : Mat n) (hB : B.PosDef) (v : Vec n) (hv : v ≠ 0) :
        0 < inner ℝ (A B v) v := by
      simpa only [EuclideanSpace.inner_eq_star_dotProduct, star_trivial, Matrix.toLpLin_apply]
        using BFGS.quadraticDenominator_pos hB hv
    have hb := hist h hd hc r (k + 1) k
    have hm := hist h hd hc r (k + 1) (k + 1)
    have last : history r F x (k + 1) (k + 1) =
        update r k (history r F x (k + 1) k) (S x k) (Y F x k) := by
      rw [history, if_neg]
      cases r <;> simp only [start] <;> omega
    have sym := Matrix.isSymmetric_toEuclideanLin_iff.mpr hm.1.isHermitian
    cases r with
    | convex θ hθ =>
      let B := history (.convex θ hθ) F x (k + 1) (k + 1)
      have sec : A B (S x k) = Y F x k := by
        unfold B
        rw [last]
        exact (broyden hb hs hy hp (hθ k)).2
      have hz : inner ℝ (S x k) (A B (S x (k + 1))) = 0 :=
        (sym _ _).symm.trans (by change inner ℝ (A B (S x k)) (S x (k + 1)) = 0; rw [sec, hy'])
      obtain ⟨a, ha, he⟩ := BFGS.exists_neg_smul_of_common_orthogonal_of_finrank_eq_two V
        h.dim hs (hm.2 _ hs') hg hn hz ho (pos B hm.1 _ hn') hneg
      exact ⟨a, ha, BFGS.eq_smul_searchDirection_of_toLpLin_eq_neg_smul hm.1 he⟩
    | limited m hm' γ hγ =>
      let M := history (.limited m hm' γ hγ) F x (k + 1) (k + 1)
      have sec : A M (Y F x k) = S x k := by
        unfold M
        rw [last]
        exact (dfp hb hy hs (by rw [dotProduct_comm]; exact hp)).2
      have hz : inner ℝ (Y F x k) (A M (gradient F (x (k + 1)))) = 0 :=
        (sym _ _).symm.trans (by
          change inner ℝ (A M (Y F x k)) (gradient F (x (k + 1))) = 0
          rw [sec, ho])
      rw [real_inner_comm] at hneg
      obtain ⟨a, ha, he⟩ := BFGS.exists_neg_smul_of_common_orthogonal_of_finrank_eq_two V
        h.dim hy (hm.2 _ hg) hs' hny hz hy' (pos M hm.1 _ (h.nz _)) hneg
      refine ⟨a⁻¹, inv_pos.mpr ha, ?_⟩
      change S x (k + 1) = a⁻¹ • -(A M (gradient F (x (k + 1))))
      rw [he, neg_smul, neg_neg, inv_smul_smul₀ ha.ne']

theorem corollary12 (r : Rule) : ExactRun r F x ∧
    ∀ z, ExactRun r F z → z 0 = x 0 → z = x := by
  have hx : ExactRun r F x := by
    intro k
    obtain ⟨a, ha, he⟩ := direction_scale h hd hc r k
    have hi : x (k + 1) = x k + a • direction r F x k := by
      rw [← he, S]; abel
    refine ⟨a, BFGS.isExact_of_inner_gradient_eq_zero F hd hc.convexOn _ _ ha.le ?_, hi⟩
    rw [← hi]
    have hz := h.orth k
    rw [show x (k + 1) - x k = _ from he, real_inner_smul_right] at hz
    exact (mul_eq_zero.mp hz).resolve_left ha.ne'
  exact ⟨hx, fun _ hz h0 => unique r hc hx hz h0⟩

omit h hd hc in
theorem smooth_extension (n : ℕ) (hn : 2 ≤ n) (ε R : ℝ) (hε : 0 < ε) (hR : 0 < R)
    (ρ : ℝ → ℝ) (hw : Modulus ρ) :
    ∃ (F : Space n → ℝ) (x : ℕ → Space n), SmoothExample ε R ρ F x ∧
      ∀ r, ExactRun r F x ∧ ∀ z, ExactRun r F z → z 0 = x 0 → z = x := by
  obtain ⟨F, x, V, he, hg⟩ := smooth_construction n hn ε R hε hR ρ hw
  obtain ⟨c, hc, hsc⟩ := he.1.1
  exact ⟨F, x, he, corollary12 hg (he.2.1.differentiable (by simp)) (hsc.strictConvexOn hc)⟩

omit h hd hc in
theorem sextic_extension (R : ℝ) (hr : 0 < R)
    (ω : ℝ → ℝ) (hw : Modulus ω) :
    ∃ x, SexticRun R ω x ∧
      ∀ r, ExactRun r sextic x ∧ ∀ z, ExactRun r sextic z → z 0 = x 0 → z = x := by
  obtain ⟨x, hx, hg⟩ := sextic_construction R hr ω hw
  obtain ⟨c, hc, hsc⟩ := Sextic.objective.1
  exact ⟨x, hx, corollary12 hg Sextic.diff (hsc.strictConvexOn hc)⟩

end BFGS.Ext
