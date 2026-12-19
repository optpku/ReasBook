/-
Authors: Chenyi Li, Wanli Ma, Zichen Wang
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: optpku/ReasBook@f9674e6420188b5921fdbff7917aaf0e10cfa8a0:ReasBook/Books/OptimizationTheoryAndMethods_SunYuan_2006/README.md (Contributors).
-/

import SunYuanOptimizationTheoryMethods.Chapter04.Theorem_4_3_3
import Mathlib.Analysis.InnerProductSpace.Calculus

/-!
# The lower Hessian bound on a disconnected sublevel in 4.3.3

For two distinct points a, b, the product of their squared distances has
two isolated global minima. The initial sublevel at a consists of just
these two points. Its Hessian is uniformly positive there. The PRP run
starting at a terminates with a vanishing gradient.
-/

noncomputable section

namespace SunYuan.TwoMinima

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]

def obj (a b x : E) := ‖x - a‖ ^ 2 * ‖x - b‖ ^ 2

omit [CompleteSpace E] in
theorem smooth (a b : E) : ContDiff ℝ 2 (obj a b) := by
  exact ((contDiff_id.sub contDiff_const).norm_sq (𝕜 := ℝ)).mul
    ((contDiff_id.sub contDiff_const).norm_sq (𝕜 := ℝ))

theorem grad (a b x : E) :
    HasGradientAt (obj a b)
      (‖x - a‖^2 • ((2:ℝ) • (x - b)) + ‖x - b‖^2 • ((2:ℝ) • (x - a))) x := by
  rw [hasGradientAt_iff_hasFDerivAt]
  have h := ((hasFDerivAt_id (𝕜 := ℝ) x).sub_const a).norm_sq.mul
    ((hasFDerivAt_id (𝕜 := ℝ) x).sub_const b).norm_sq
  convert! h using 1
  ext z
  simp [InnerProductSpace.toDual_apply_apply]

theorem hess (a b d : E) :
    (iteratedFDeriv ℝ 2 (obj a b) a) ![d,d] = (2 * ‖a - b‖^2) * ‖d‖^2 := by
  rw [iteratedFDerivDiag_eq_inner_fderivGradient_of_contDiffAt (smooth a b).contDiffAt]
  have he : gradient (obj a b) = fun x =>
      ‖x - a‖^2 • ((2:ℝ) • (x - b)) + ‖x - b‖^2 • ((2:ℝ) • (x - a)) :=
    funext fun x => (grad a b x).gradient
  have ha := (hasFDerivAt_id (𝕜 := ℝ) a).sub_const a
  have hb := (hasFDerivAt_id (𝕜 := ℝ) a).sub_const b
  have h := (ha.norm_sq.smul (hb.const_smul (2:ℝ))).add
    (hb.norm_sq.smul (ha.const_smul (2:ℝ)))
  rw [he]
  erw [h.fderiv]
  simp [real_inner_smul_right]
  ring

omit [CompleteSpace E] [InnerProductSpace ℝ E] in
theorem level (a b : E) :
    lowerLevelSetOn Set.univ (obj a b) a = {a,b} := by
  ext x
  have h : 0 ≤ obj a b x := by unfold obj; positivity
  change (x ∈ Set.univ ∧ obj a b x ≤ obj a b a) ↔ _
  rw [show obj a b a = 0 by simp [obj], show obj a b x ≤ 0 ↔ obj a b x = 0 from ⟨fun hl => le_antisymm hl h, le_of_eq⟩]
  simp [obj, sub_eq_zero]

theorem bound (a b : E) :
    HasLowerLevelHessianLowerBound Set.univ (obj a b) a (2 * ‖a - b‖ ^ 2) := by
  intro x hx d
  rw [level] at hx
  rcases hx with rfl | hx
  · exact (hess _ _ _).ge
  · rw [Set.mem_singleton_iff] at hx
    subst x
    rw [show obj a b = obj b a from funext fun _ => mul_comm _ _, hess, norm_sub_rev]

variable {n : ℕ}

def run (a b : ConjugateGradientPoint n) :
    PolakRibierePolyakConjugateGradientMethod n (obj a b) where
  x0 := a
  x _ := a
  g _ := 0
  d _ := 0
  α _ := 0
  x_zero := rfl
  hasGradientAt _ := by simpa using grad a b a
  β _ := 0
  direction_zero := by simp
  exactLineSearch _ h := (h rfl).elim
  iterate_eq _ h := (h rfl).elim
  beta_eq _ h := (h rfl).elim
  direction_eq _ h := (h rfl).elim

theorem counterexample (a b : ConjugateGradientPoint n) (hne : a ≠ b) :
    ∃ (f : ConjugateGradientPoint n → ℝ)
      (p : PolakRibierePolyakConjugateGradientMethod n f),
      ContDiff ℝ 2 f ∧ p.HasStationaryContinuation ∧
      Bornology.IsBounded (lowerLevelSetOn Set.univ f p.x0) ∧
      (∃ m > 0, HasLowerLevelHessianLowerBound Set.univ f p.x0 m) ∧
      ¬ ∃! z, IsMinOn f Set.univ z := by
  refine ⟨obj a b,run a b,smooth a b,fun _ _ => rfl,?_,⟨_,?_,bound a b⟩,?_⟩
  · change Bornology.IsBounded (lowerLevelSetOn Set.univ (obj a b) a)
    rw [level]
    exact (Set.toFinite _).isBounded
  · have hp := norm_pos_iff.mpr (sub_ne_zero.mpr hne)
    positivity
  · rintro ⟨z,_,hz⟩
    have ha : IsMinOn (obj a b) Set.univ a := by
      intro x _
      simp [obj]
      positivity
    have hb : IsMinOn (obj a b) Set.univ b := by
      intro x _
      simp [obj]
      positivity
    exact hne ((hz _ ha).trans (hz _ hb).symm)

end SunYuan.TwoMinima
