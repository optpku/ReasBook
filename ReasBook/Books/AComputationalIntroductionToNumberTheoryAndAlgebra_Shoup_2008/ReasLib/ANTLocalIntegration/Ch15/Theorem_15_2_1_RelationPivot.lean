/-
Authors: Yankun Wang
-/

module
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.ReasLib.ANTLocalIntegration.Ch15.Theorem_15_2_1
import Mathlib.Probability.Distributions.Uniform

/-! The conditional pivot argument in Shoup's proof of Lemma 15.2.

`relationPivotLaw μ c` first draws an arbitrary contribution `a` from `μ`,
then independently draws a fresh uniform residue `s` and returns `c * s + a`.
No uniformity or success property is assumed of `μ`. -/
@[expose] public section
noncomputable section

open scoped ENNReal

namespace ANTLocal.Ch15.SEDLTheorem.RelationPivot

private theorem uniform_map_equiv {A B : Type*} [Fintype A] [Fintype B]
    [Nonempty A] [Nonempty B] (e : A ≃ B) :
    (PMF.uniformOfFintype A).map e = PMF.uniformOfFintype B := by
  classical
  ext b
  rw [PMF.map_apply, tsum_fintype, Finset.sum_eq_single (e.symm b)]
  · simp [Fintype.card_congr e]
  · intro a _ ha
    rw [if_neg]
    exact fun h ↦ ha (by simpa only [e.symm_apply_apply] using congrArg e.symm h.symm)
  · simp

private def affineEquiv {K : Type*} [Field K] (c a : K) (hc : c ≠ 0) : K ≃ K where
  toFun s := c * s + a
  invFun z := c⁻¹ * (z - a)
  left_inv s := by
    dsimp
    rw [add_sub_cancel_right, ← mul_assoc, inv_mul_cancel₀ hc, one_mul]
  right_inv z := by
    dsimp
    rw [← mul_assoc, mul_inv_cancel₀ hc, one_mul, sub_add_cancel]

/-- A nonzero pivot coefficient turns a fresh uniform residue into a uniform
    affine combination, for every fixed contribution of the other relations. -/
theorem affine_uniform {K : Type*} [Field K] [Fintype K]
    (c a : K) (hc : c ≠ 0) :
    (PMF.uniformOfFintype K).map (fun s => c * s + a) =
      PMF.uniformOfFintype K :=
  uniform_map_equiv (affineEquiv c a hc)

/-- `a` aggregates all non-pivot terms; the pivot residue is sampled freshly. -/
def relationPivotLaw {K : Type*} [Field K] [Fintype K]
    (μ : PMF K) (c : K) : PMF K :=
  μ.bind fun a => (PMF.uniformOfFintype K).map (fun s => c * s + a)

/-- Total probability over the arbitrary non-pivot contribution preserves
    uniformity. This is the probabilistic content of Lemma 15.2 after fixing
    the smooth relation values and choosing a nonzero coefficient. -/
theorem relationPivotLaw_uniform {K : Type*} [Field K] [Fintype K]
    (μ : PMF K) (c : K) (hc : c ≠ 0) :
    relationPivotLaw μ c = PMF.uniformOfFintype K := by
  classical
  unfold relationPivotLaw
  simp_rw [affine_uniform _ _ hc]
  ext z
  simp

theorem relationPivotLaw_zero {K : Type*} [Field K] [Fintype K]
    (μ : PMF K) (c : K) (hc : c ≠ 0) :
    relationPivotLaw μ c 0 = (Fintype.card K : ℝ≥0∞)⁻¹ := by
  rw [relationPivotLaw_uniform μ c hc]
  simp [PMF.uniformOfFintype_apply]

/-- With a nonzero pivot modulo `q`, the conditional failure mass is exactly
    `1 / q`, independently of all other relation contributions. -/
theorem zmod_relationPivotLaw_zero (q : ℕ) [Fact q.Prime]
    (μ : PMF (ZMod q)) (c : ZMod q) (hc : c ≠ 0) :
    relationPivotLaw μ c 0 = (q : ℝ≥0∞)⁻¹ := by
  simpa only [ZMod.card] using
    (relationPivotLaw_zero (K := ZMod q) μ c hc)

end ANTLocal.Ch15.SEDLTheorem.RelationPivot
