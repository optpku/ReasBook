/-
Authors: Chenyi Li, Siyuan Shao, Yijie Wang, Feiming Wang, Weiran Shi, Yuhao Jiang, Zebo Liu, Wentao Long
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: optpku/ReasBook@f9674e6420188b5921fdbff7917aaf0e10cfa8a0:ReasBook/Books/IntroductoryLecturesOnConvexOptimization_Nesterov_2004/README.md (Contributors).
-/

import Incoming.IntroductoryLecturesOnConvexOptimization_Nesterov_2004.Compat
import Mathlib.Analysis.InnerProductSpace.ProdL2
import Incoming.IntroductoryLecturesOnConvexOptimization_Nesterov_2004.Chap03.Definition_3_3
import Incoming.IntroductoryLecturesOnConvexOptimization_Nesterov_2004.Chap05.Definition_5_3_2
import Incoming.IntroductoryLecturesOnConvexOptimization_Nesterov_2004.Chap05.Theorem_5_3_3

import ReasLib.Analysis.Convex.SelfConcordance.LorentzCone
import ReasLib.Analysis.Convex.SelfConcordance.Affine

open scoped Gradient

noncomputable section

universe u

export LorentzCone (secondOrderCone mem_secondOrderCone_iff mem_interior_secondOrderCone_iff
  secondOrderConeBarrier secondOrderConeBarrier_apply)

namespace SecondOrderCone

/- Source-facing notation for the second-order cone owner as a subset of `E × ℝ`. -/
scoped notation "K₂[" E "]" => (secondOrderCone E : Set (E × ℝ))

end SecondOrderCone

/- IntroductoryLecturesOnConvexOptimization_Nesterov_2004:Chap05/Lemma_5_4_3_3.lean
The negative logarithm of the Lorentz slack is a standard self-concordant barrier with
parameter `2`. Specializing `E` to `EuclideanSpace ℝ (Fin n)` gives the textbook
model on `ℝⁿ × ℝ`. -/
#check (_root_.LorentzCone.secondOrderConeBarrier_isSelfConcordantBarrierOnWith :
  ∀ {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E],
    ConvexAnalysis.IsSelfConcordantBarrierOnWith
      ((WithLp.ofLp : WithLp 2 (E × ℝ) → E × ℝ) ⁻¹'
        interior (LorentzCone.secondOrderCone E : Set (E × ℝ)))
      2 (LorentzCone.secondOrderConeBarrier ∘ WithLp.ofLp))

/-- A `C²` real-valued map on a real Hilbert space has differentiable gradient at the same
point, allowing the Hessian quadratic-form identity for second directional derivatives. -/
lemma differentiableAt_gradient_of_contDiffAt_two
    {E₁ : Type*} [NormedAddCommGroup E₁] [InnerProductSpace ℝ E₁] [CompleteSpace E₁]
    {g : E₁ → ℝ} {x : E₁} (hg : ContDiffAt ℝ 2 g x) :
    DifferentiableAt ℝ (∇ g) x :=
  hg.differentiableAt_gradient_of_two

variable {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]

/-- The logarithmic barrier of the second-order cone, expressed in the chapter's barrier class
on the L² product. -/
theorem secondOrderConeBarrier_isSelfConcordantBarrierOnWith :
    IsSelfConcordantBarrierOnWith
      ((WithLp.ofLp : WithLp 2 (E × ℝ) → E × ℝ) ⁻¹'
        interior (secondOrderCone E : Set (E × ℝ)))
      2 (secondOrderConeBarrier ∘ WithLp.ofLp) :=
  IsSelfConcordantBarrierOnWith.iff_canonical.mpr
    LorentzCone.secondOrderConeBarrier_isSelfConcordantBarrierOnWith

section

/- The raw-pair statement fixes the transported L² norm, inner product, and completeness on
`E × ℝ` itself. These local instances select that metric for the derivative operators in this
statement. Mathlib's transported structures retain the product topology and uniformity. -/
noncomputable local instance instLocalChap05_Lemma_5_4_3_31 : SeminormedAddCommGroup (E × ℝ) :=
  WithLp.seminormedAddCommGroupToProd 2 E ℝ

noncomputable local instance instLocalChap05_Lemma_5_4_3_32 : NormedAddCommGroup (E × ℝ) :=
  WithLp.normedAddCommGroupToProd 2 E ℝ

noncomputable local instance instLocalChap05_Lemma_5_4_3_33 : NormedSpace ℝ (E × ℝ) :=
  WithLp.normedSpaceSeminormedAddCommGroupToProd 2 E ℝ

noncomputable local instance instInnerProductSpaceChap05_Lemma_5_4_3_31 : InnerProductSpace ℝ (E × ℝ) where
  inner x y := inner ℝ (WithLp.toLp 2 x) (WithLp.toLp 2 y)
  norm_sq_eq_re_inner x := by
    rw [WithLp.norm_seminormedAddCommGroupToProd 2 E ℝ x]
    exact InnerProductSpace.norm_sq_eq_re_inner (WithLp.toLp 2 x)
  conj_inner_symm x y := by
    change inner ℝ (WithLp.toLp 2 y) (WithLp.toLp 2 x) =
      inner ℝ (WithLp.toLp 2 x) (WithLp.toLp 2 y)
    simpa using real_inner_comm (WithLp.toLp 2 x) (WithLp.toLp 2 y)
  add_left x y z := by
    change inner ℝ (WithLp.toLp 2 x + WithLp.toLp 2 y) (WithLp.toLp 2 z) =
      inner ℝ (WithLp.toLp 2 x) (WithLp.toLp 2 z) +
        inner ℝ (WithLp.toLp 2 y) (WithLp.toLp 2 z)
    exact inner_add_left (WithLp.toLp 2 x) (WithLp.toLp 2 y) (WithLp.toLp 2 z)
  smul_left x y r := by
    change inner ℝ (r • WithLp.toLp 2 x) (WithLp.toLp 2 y) =
      r * inner ℝ (WithLp.toLp 2 x) (WithLp.toLp 2 y)
    simpa using real_inner_smul_left (WithLp.toLp 2 x) (WithLp.toLp 2 y) r

noncomputable local instance instLocalChap05_Lemma_5_4_3_34 : CompleteSpace (E × ℝ) := inferInstance

/-- The logarithmic barrier of the second-order cone is a standard self-concordant barrier with
parameter `2` on raw pairs equipped with the transported L² geometry. -/
theorem raw_secondOrderConeBarrier_isSelfConcordantBarrierOnWith :
    IsSelfConcordantBarrierOnWith
      (E := E × ℝ)
      (interior (secondOrderCone E : Set (E × ℝ)))
      2
      secondOrderConeBarrier := by
  let g : (E × ℝ) →ᴬ[ℝ] WithLp 2 (E × ℝ) :=
    (WithLp.prodContinuousLinearEquiv 2 ℝ E ℝ).symm.toContinuousLinearMap.toContinuousAffineMap
  have hg (p : E × ℝ) : WithLp.ofLp (g p) = p := WithLp.ofLp_toLp 2 p
  have hdom :
      g ⁻¹' (WithLp.ofLp ⁻¹' interior (secondOrderCone E : Set (E × ℝ))) =
        interior (secondOrderCone E : Set (E × ℝ)) := by
    apply Set.ext
    intro p
    change WithLp.ofLp (g p) ∈ interior (secondOrderCone E : Set (E × ℝ)) ↔
      p ∈ interior (secondOrderCone E : Set (E × ℝ))
    rw [hg]
  have hfun :
      (secondOrderConeBarrier ∘ WithLp.ofLp) ∘ g = (secondOrderConeBarrier : E × ℝ → ℝ) := by
    funext p
    change secondOrderConeBarrier (WithLp.ofLp (g p)) = secondOrderConeBarrier p
    rw [hg]
  apply IsSelfConcordantBarrierOnWith.iff_canonical.mpr
  have hpull :=
    LorentzCone.secondOrderConeBarrier_isSelfConcordantBarrierOnWith.comp_continuousAffineMap g
  rwa [hdom, hfun] at hpull

end
