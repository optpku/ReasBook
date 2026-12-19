/-
Authors: Chenyi Li, Siyuan Shao, Yijie Wang, Feiming Wang, Weiran Shi, Yuhao Jiang, Zebo Liu, Wentao Long
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: optpku/ReasBook@f9674e6420188b5921fdbff7917aaf0e10cfa8a0:ReasBook/Books/IntroductoryLecturesOnConvexOptimization_Nesterov_2004/README.md (Contributors).
-/

import Incoming.IntroductoryLecturesOnConvexOptimization_Nesterov_2004.Chap06.Definition_6_1
import ReasLib.Analysis.Convex.Conjugate
import ReasLib.Optimization.Duality.Fenchel
import ReasLib.Optimization.EstimatingCertificate
import ReasLib.Optimization.Duality.WeightedPrimalDualGap

open scoped BigOperators
open ReasLib.Optimization

universe u v

/- IntroductoryLecturesOnConvexOptimization_Nesterov_2004:Chap06/Proposition_6_48.lean
Proposition 6.48 forms `ν_t` as the center of mass of the first `t` mapped iterates, with
weights `a (k + 1)`. The lower certificate `ℓ̂_t` is the infimum of the weighted affine
models on `Q`, with the regularizer inside each weighted term, divided by the shifted weight
sum. Its formula agrees with the estimating sequence and normalization in Definition 6.62.

The dual value at `ν` is the infimum over the primal space of the primal component plus the
pairing with `ν`, minus the Fenchel conjugate of `phi` from Definition 6.1 evaluated at
`innerₗ F ν`. This pairing also realizes the inner-product dual in Definition 3.1.2.1.
As in the weak-duality inequality of Proposition 6.4, the dual value at `ν_t` is bounded
above by the primal value at `xSeq t`. The certificate lower bound on that dual value and
the finite upper bound on the primal value minus the certificate give the closed gap
interval from zero to `Cv_t / shiftedWeightSum a t`.
-/
#check (@_root_.ReasLib.Optimization.Duality.averaged_fenchel_gap_mem_Icc :
  ∀ {E : Type u} {F : Type v}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    (Q : Set E) (f : E → ℝ) (gradF : E → E) (ψ : Q → ℝ)
    (barF : E → EReal) (phi : F → EReal) (u : E → F)
    (xSeq : ℕ → Q) (a : ℕ → ℝ) (t : ℕ) (Cv_t : ℝ)
    (hhatℓt :
      let νt := (Finset.range t).centerMass (fun k ↦ a (k + 1)) (fun k ↦ u (xSeq k : E))
      let dualObj : F → EReal := fun ν ↦
        sInf (Set.range fun x : E ↦ barF x + ((inner ℝ ν (u x) : ℝ) : EReal)) -
          fenchelConjugate phi (innerₗ F ν)
      (linearEstimatingAccuracyCertificate Q a f gradF ψ xSeq t : EReal) ≤ dualObj νt)
    (hcertificate :
      barF (xSeq t : E) + phi (u (xSeq t : E)) -
          (linearEstimatingAccuracyCertificate Q a f gradF ψ xSeq t : EReal) ≤
        ((Cv_t / shiftedWeightSum a t : ℝ) : EReal)),
    let νt := (Finset.range t).centerMass (fun k ↦ a (k + 1)) (fun k ↦ u (xSeq k : E))
    let dualObj : F → EReal := fun ν ↦
      sInf (Set.range fun x : E ↦ barF x + ((inner ℝ ν (u x) : ℝ) : EReal)) -
        fenchelConjugate phi (innerₗ F ν)
    barF (xSeq t : E) + phi (u (xSeq t : E)) - dualObj νt ∈
      Set.Icc 0 ((Cv_t / shiftedWeightSum a t : ℝ) : EReal))

variable {E : Type u} {F : Type v}
  [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F]

#check (fun (a : ℕ → ℝ) (t : ℕ) ↦
  (rfl : shiftedWeightSum a t = ∑ k ∈ Finset.range t, a (k + 1)))

#check (fun (Q : Set E) (a : ℕ → ℝ) (f : E → ℝ) (gradF : E → E) (ψ : Q → ℝ)
    (xSeq : ℕ → Q) (t : ℕ) ↦
  (rfl : linearEstimatingFunction Q a f gradF ψ xSeq t = fun x : Q ↦
    ∑ k ∈ Finset.range t,
      a (k + 1) *
        (f (xSeq k) + inner ℝ (gradF (xSeq k)) ((x : E) - (xSeq k : E)) + ψ x)))

#check (fun (Q : Set E) (a : ℕ → ℝ) (f : E → ℝ) (gradF : E → E) (ψ : Q → ℝ)
    (xSeq : ℕ → Q) (t : ℕ) ↦
  (rfl : linearEstimatingAccuracyCertificate Q a f gradF ψ xSeq t =
    sInf (Set.range (linearEstimatingFunction Q a f gradF ψ xSeq t)) / shiftedWeightSum a t))

#check (fun (phi : F → EReal) (ν y : F) ↦
  (_root_.sub_le_conjugate_function phi (innerₗ F ν) y :
    ((inner ℝ ν y : ℝ) : EReal) - phi y ≤ fenchelConjugate phi (innerₗ F ν)))

variable {X : Type u}

#check (fun (barF : X → EReal) (phi : F → EReal) (u : X → F) (ν : F) (x : X) ↦
  (_root_.fenchel_composite_dual_objective_le_primal barF phi u (innerₗ F ν) x :
    sInf (Set.range fun x' : X ↦ barF x' + ((inner ℝ ν (u x') : ℝ) : EReal)) -
        fenchelConjugate phi (innerₗ F ν) ≤
      barF x + phi (u x)))

#check (fun {primal ell dual : EReal} (hell : ell ≤ dual) ↦
  (EReal.sub_le_sub le_rfl hell : primal - dual ≤ primal - ell))
