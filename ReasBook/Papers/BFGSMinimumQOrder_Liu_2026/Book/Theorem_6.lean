/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yin Liu
-/

import Book.Lemma_4
import Book.Lemma_5
import ReasLib.Optimization.BFGS.Embedding
import ReasLib.Optimization.BFGS.Realization
import ReasLib.Analysis.Convergence.LogModulus
import Mathlib.Analysis.Calculus.ContDiff.Defs

open Filter Topology Asymptotics QConvergence
open scoped ContDiff EuclideanSpace
noncomputable section
namespace BFGS

abbrev Space (n : ℕ) := EuclideanSpace ℝ (Fin n)

def Modulus (ρ : ℝ → ℝ) : Prop :=
  (∀ t, 0 < t → 0 < ρ t) ∧ Tendsto ρ (𝓝[>] 0) (𝓝 0)

def Run {n : ℕ} (F : Space n → ℝ) (x : ℕ → Space n) (R : ℝ) : Prop :=
  0 < ‖x 0‖ ∧ ‖x 0‖ < R ∧ (∀ k, x k ≠ 0) ∧
  (∃ B α, BFGS.IsTrajectory F 1 x B α) ∧ IsSuperlinear x 0

def Objective {n : ℕ} (F : Space n → ℝ) : Prop :=
  (∃ m > 0, StrongConvexOn Set.univ m F) ∧
  ∀ z, IsMinOn F Set.univ z ↔ z = 0

def SmoothExample {n : ℕ} (ε R : ℝ) (ρ : ℝ → ℝ) (F : Space n → ℝ)
    (x : ℕ → Space n) : Prop :=
  Objective F ∧ ContDiff ℝ ∞ F ∧
  (∃ c < ε, ∀ z, ‖fderiv ℝ (gradient F) z - ContinuousLinearMap.id ℝ (Space n)‖ ≤ c) ∧
  (∀ m : ℕ, iteratedFDeriv ℝ m F 0 =
    iteratedFDeriv ℝ m (fun z : Space n => ‖z‖ ^ 2 / 2) 0) ∧
  Run F x R ∧
  UnboundedOften (fun k => error x 0 (k + 1) / (error x 0 k * ρ (error x 0 k))) ∧
  ∀ p : ℝ, 1 < p → (fun k => error x 0 (k + 2)) =o[atTop] (fun k => error x 0 k ^ p)

/-- Statement of Theorem 6. The proof below also records the geometry for Corollary 12. -/
def Theorem6 : Prop :=
  ∀ (n : ℕ), 2 ≤ n → ∀ ε R : ℝ, 0 < ε → 0 < R →
    ∀ ρ, Modulus ρ → ∃ (F : Space n → ℝ) (x : ℕ → Space n), SmoothExample ε R ρ F x

structure Geometry {n : ℕ} (F : Space n → ℝ) (x : ℕ → Space n)
    (V : Submodule ℝ (Space n)) : Prop where
  dim : Module.finrank ℝ V = 2
  inj : Function.Injective x
  points : ∀ k, x k ∈ V
  grad : ∀ k, gradient F (x k) ∈ V
  nz : ∀ k, gradient F (x k) ≠ 0
  first : x 1 - x 0 ∈ Submodule.span ℝ {gradient F (x 0)}
  orth : ∀ k, inner ℝ (gradient F (x (k + 1))) (x (k + 1) - x k) = 0
  parallel : ∀ k, gradient F (x (k + 2)) ∈
    Submodule.span ℝ {gradient F (x (k + 1)) - gradient F (x k)}

theorem objective_of_lower {n : ℕ} {F : Space n → ℝ} (hf : ContDiff ℝ 2 F)
    (hz : gradient F 0 = 0) {m : ℝ} (hm : 0 < m)
    (hl : ∀ x v, m * ‖v‖ ^ 2 ≤ inner ℝ (fderiv ℝ (gradient F) x v) v) :
    Objective F := by
  refine ⟨⟨m, hm, hf.strongConvexOnOfHessianLowerBound F m hm hl⟩, ?_⟩
  have hb (y : Space n) : F 0 + m / 2 * ‖y‖ ^ 2 ≤ F y := by
    simpa [hz] using hf.firstOrderOfHessianLowerBound F m hm hl 0 y
  intro z
  constructor
  · intro h
    by_contra hn
    have hp : 0 < m / 2 * ‖z‖ ^ 2 := by have := norm_pos_iff.mpr hn; positivity
    have hu : F z ≤ F 0 := h (Set.mem_univ _)
    linarith [hb z]
  · rintro rfl y _
    exact le_trans (le_add_of_nonneg_right (by positivity)) (hb y)

theorem Geometry.realize {n : ℕ} {F : Space n → ℝ} {x : ℕ → Space n}
    {V : Submodule ℝ (Space n)} (h : Geometry F x V) (hf : Differentiable ℝ F)
    (hc : Objective F) : ∃ B α, BFGS.IsTrajectory F 1 x B α := by
  obtain ⟨m, hm, hc'⟩ := hc.1
  obtain ⟨B, α, hb, _⟩ := realization V F x h.dim hf hm hc' h.inj h.points h.grad h.nz
    h.first h.orth h.parallel
  exact ⟨B, α, hb⟩

theorem smooth_construction (n : ℕ) (hn : 2 ≤ n) (ε R : ℝ) (hε : 0 < ε) (hR : 0 < R)
    (ρ : ℝ → ℝ) (hw : Modulus ρ) :
    ∃ (F : Space n → ℝ) (X : ℕ → Space n) (V : Submodule ℝ (Space n)),
      SmoothExample ε R ρ F X ∧ Geometry F X V := by
  obtain ⟨C, hC, hI⟩ := smooth_interpolation n
  obtain ⟨η, hη, hu⟩ := exists_between (lt_min (by norm_num : (0 : ℝ) < 1 / 8)
    (div_pos (lt_min hε zero_lt_one) hC))
  have hc : C * η < min ε 1 := by
    rw [mul_comm]
    exact (lt_div_iff₀ hC).mp (lt_min_iff.mp hu).2
  have he := (lt_min_iff.mp hu).1
  obtain ⟨a, ha, ha'⟩ := exists_between
    (lt_min (show (0 : ℝ) < 1 / 2 by norm_num) (half_pos hR))
  obtain ⟨g, x, δ, p, _, h, hx, h0⟩ := lemma4 ha (lt_min_iff.mp ha').1 hη he hw.2
  let L := embed n hn
  let X := fun k => L (x k)
  let G := fun k => L (g k)
  let V := LinearMap.range L.toLinearMap
  have hX (k : ℕ) : ‖X k‖ = ‖x k‖ := L.norm_map _
  have hD (k : ℕ) : ‖G k - X k‖ ≤ δ k * ‖x k‖ := by
    unfold X G
    rw [← map_sub, L.norm_map, (h.errors k).2]
    exact mul_le_mul_of_nonneg_left (h.lower k) (h.pos k).le
  have hne (k : ℕ) : X k ≠ 0 := norm_pos_iff.mp (by rw [hX]; exact h.xpos k)
  have hgap (k : ℕ) : ‖X (k + 1)‖ < ‖X k‖ / 4 := by rw [hX, hX]; exact h.gap he k
  have hsmall (k : ℕ) : ‖G k - X k‖ ≤ η * ‖X k‖ := by
    rw [hX]
    exact (hD k).trans (mul_le_mul_of_nonneg_right (h.cap k) (norm_nonneg _))
  have hflat (q : ℕ) :
      (fun k => ‖G k - X k‖) =o[atTop] (fun k => ‖X k‖ ^ q) := by
    rw [isLittleO_iff]
    intro c hc'
    filter_upwards [(h.flat he hx q).bound hc'] with k hk
    simp only [Real.norm_eq_abs, abs_of_pos (h.pos k), Real.rpow_natCast] at hk
    rw [norm_norm, hX]
    exact (hD k).trans ((mul_le_of_le_one_right (h.pos k).le (h.below he hx k).le).trans hk)
  obtain ⟨F, _, hF, hg, hz, hjet, hb⟩ := hI X G η hη.le hne hgap hsmall hflat
  have hobj : Objective F := by
    apply objective_of_lower (hF.of_le (WithTop.coe_le_coe.mpr (show (2 : ℕ∞) ≤ ⊤ from le_top)))
      hz (sub_pos.mpr (lt_min_iff.mp hc).2)
    intro z v
    have hlow := (ContinuousLinearMap.inner_apply_bounds_of_norm_le _ _ (hb z) v).1
    rw [sub_apply, ContinuousLinearMap.id_apply, inner_sub_left,
      real_inner_self_eq_norm_sq] at hlow
    linarith
  have hgeom : Geometry F X V := by
    obtain ⟨hf, ho, hs⟩ := h.geometry
    constructor
    · unfold V
      rw [LinearMap.finrank_range_of_inj L.injective]
      simp
    · have hanti : StrictAnti (fun k => ‖X k‖) :=
        strictAnti_nat_of_succ_lt fun k => by linarith [hgap k, norm_nonneg (X k)]
      exact fun i j hij => hanti.injective (congrArg norm hij)
    · exact fun k => ⟨x k, rfl⟩
    · intro k
      rw [hg]
      exact ⟨g k, rfl⟩
    · intro k
      rw [hg]
      exact norm_pos_iff.mp (by unfold G; rw [L.norm_map]; exact norm_pos_iff.mpr (h.nonzero k))
    · rw [hg]
      obtain ⟨c, hc'⟩ := Submodule.mem_span_singleton.mp hf
      exact Submodule.mem_span_singleton.mpr ⟨c, by unfold G X; rw [← map_smul, hc', map_sub]⟩
    · intro k
      rw [hg]
      unfold G X
      rw [← map_sub, L.inner_map_map, ho]
    · intro k
      rw [hg, hg, hg]
      obtain ⟨c, hc'⟩ := Submodule.mem_span_singleton.mp (hs k)
      exact Submodule.mem_span_singleton.mpr ⟨c, by unfold G; rw [← map_sub, ← map_smul, hc']⟩
  obtain ⟨hratio, hfail, htwo⟩ := h.rates he hx hw.1
  have herr (k : ℕ) : error X 0 k = ‖x k‖ := by rw [error_apply, sub_zero, hX]
  refine ⟨F, X, V, ⟨hobj, hF, ⟨C * η, (lt_min_iff.mp hc).1, hb⟩, hjet,
    ⟨norm_pos_iff.mpr (hne 0), ?_, hne, hgeom.realize (hF.differentiable (by norm_num)) hobj, ?_⟩,
    ?_, ?_⟩, hgeom⟩
  · rw [hX]
    linarith [(lt_min_iff.mp ha').2]
  · rw [isSuperlinear_iff_ratio]
    refine ⟨?_, Eventually.of_forall hne, ?_⟩
    · rw [tendsto_zero_iff_norm_tendsto_zero]
      simpa only [hX] using h.zero_limit he
    · simpa only [herr] using hratio
  · simpa only [herr] using hfail
  · simpa only [herr] using htwo

theorem theorem6 : Theorem6 := by
  intro n hn ε R hε hR ρ hw
  obtain ⟨F, X, _, h, _⟩ := smooth_construction n hn ε R hε hR ρ hw
  exact ⟨F, X, h⟩

end BFGS
