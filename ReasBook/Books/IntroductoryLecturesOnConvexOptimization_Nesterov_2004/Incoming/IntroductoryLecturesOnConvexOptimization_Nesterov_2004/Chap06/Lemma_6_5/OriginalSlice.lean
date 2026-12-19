/-
Authors: Chenyi Li, Siyuan Shao, Yijie Wang, Feiming Wang, Weiran Shi, Yuhao Jiang, Zebo Liu, Wentao Long
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: optpku/ReasBook@f9674e6420188b5921fdbff7917aaf0e10cfa8a0:ReasBook/Books/IntroductoryLecturesOnConvexOptimization_Nesterov_2004/README.md (Contributors).
-/
import Incoming.IntroductoryLecturesOnConvexOptimization_Nesterov_2004.Chap06.Lemma_6_5

/-! # Why the old active-slice argument needs more than attainment -/

noncomputable section
namespace TwoPointSlice
open Set
open scoped WithTopConvexAnalysis

private def T : Set ℝ := {x | x = 1 ∨ x = -1}
private def R : ℝ →ₗ[ℝ] ℝ := LinearMap.id
private def payoff (x u : ℝ) := (inner ℝ (R u) (x - u) : WithTop ℝ)
private def p : T := ⟨1, Or.inl rfl⟩

private theorem nonpos {x u : ℝ} (hx : x ∈ T) (hu : u ∈ T) :
    inner ℝ (R u) (x-u) ≤ 0 := by
  rcases hx with rfl | rfl <;> rcases hu with rfl | rfl <;> norm_num [R, Real.inner_apply]

private theorem attained (w : T) : ∃ v : T,
    IsGreatest (Set.range fun u : T ↦ inner ℝ (R (u : ℝ)) ((w : ℝ) - (u : ℝ)))
      (inner ℝ (R (v : ℝ)) ((w : ℝ) - (v : ℝ))) := by
  refine ⟨w, ⟨w, rfl⟩, ?_⟩
  rintro _ ⟨u, rfl⟩
  simpa only [sub_self, inner_zero_right] using nonpos w.2 u.2

private theorem value {x : ℝ} (hx : x ∈ T) : pointwiseSupremumOn T payoff x = (0:ℝ) := by
  rw [pointwiseSupremumOn_apply]
  apply IsGreatest.csSup_eq
  refine ⟨⟨x, hx, by simp [payoff]⟩, ?_⟩
  rintro _ ⟨u, hu, rfl⟩
  exact WithTop.coe_le_coe.mpr (nonpos hx hu)

private theorem domain {x : ℝ} (hx : x ∈ T) :
    x ∈ pointwiseSupremumOnEffectiveDomain T T payoff := by
  refine ⟨hx, ?_⟩
  rw [mem_withTopEffectiveDomain_iff, value hx]
  simp

private theorem support :
    (0 : ℝ) ∈ constrainedSubdifferential
      (pointwiseSupremumOnEffectiveDomain T T payoff) (pointwiseSupremumOn T payoff) (p : ℝ) := by
  refine mem_constrainedSubdifferential_iff.mpr ⟨domain p.2, (domain p.2).2, ?_⟩
  intro y hy
  rw [value hy.1, value p.2]
  simp

/-- Both points attain the same supremum. At 1 only the slice with
slope 1 is active, and all its constrained supporting slopes are at least 1. -/
theorem not_zeroOwner_mem_convexHull_activeExplicitSliceConstrainedSubgradients
    : ¬ ∀ (Q : Set ℝ) (B : ℝ →ₗ[ℝ] ℝ)
    (_hψmax :
      ∀ w : Q, ∃ v : Q,
        IsGreatest
          (Set.range fun u : Q ↦ inner ℝ (B (u : ℝ)) ((w : ℝ) - (u : ℝ)))
          (inner ℝ (B (v : ℝ)) ((w : ℝ) - (v : ℝ))))
    (wStar : Q)
    (_hzeroOwner :
      (0 : ℝ) ∈
        constrainedSubdifferential
          (pointwiseSupremumOnEffectiveDomain Q Q
            (fun x' u ↦ (inner ℝ (B u) (x' - u) : WithTop ℝ)))
          (pointwiseSupremumOn Q
            (fun x' u ↦ (inner ℝ (B u) (x' - u) : WithTop ℝ)))
          (wStar : ℝ)),
    (0 : ℝ) ∈ convexHull ℝ
      {g | ∃ v : Q,
          IsGreatest
            (Set.range fun u : Q ↦ inner ℝ (B (u : ℝ)) ((wStar : ℝ) - (u : ℝ)))
            (inner ℝ (B (v : ℝ)) ((wStar : ℝ) - (v : ℝ))) ∧
          g ∈
            constrainedSubdifferential
              (pointwiseSupremumOnEffectiveDomain Q Q
                (fun x' u ↦ (inner ℝ (B u) (x' - u) : WithTop ℝ)))
              (fun x' ↦ (inner ℝ (B (v : ℝ)) (x' - (v : ℝ)) : WithTop ℝ))
              (wStar : ℝ)} := by
  intro h
  have zero := h T R attained p support
  suffices (0:ℝ) ∈ Ici 1 by norm_num at this
  refine convexHull_min ?_ (convex_Ici (𝕜 := ℝ) 1) zero
  rintro g ⟨v, hv, hg⟩
  have he : (v : ℝ) = 1 := by
    have hm := hv.2 (Set.mem_range_self p)
    rcases v.2 with h | h
    · exact h
    change inner ℝ (R (p : ℝ)) ((p : ℝ) - (p : ℝ)) ≤
      inner ℝ (R (v : ℝ)) ((p : ℝ) - (v : ℝ)) at hm
    norm_num [p, h, R, Real.inner_apply] at hm
  have hl := (mem_constrainedSubdifferential_iff.mp hg).2.2
    (domain (show (-1:ℝ) ∈ T from Or.inr rfl))
  rw [ge_iff_le, ← WithTop.coe_add, WithTop.coe_le_coe] at hl
  norm_num [he, p, R, Real.inner_apply] at hl
  exact mem_Ici.mpr (by linarith)

end TwoPointSlice
