/-
Authors: Chenyi Li, Siyuan Shao, Yijie Wang, Feiming Wang, Weiran Shi, Yuhao Jiang, Zebo Liu, Wentao Long
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: optpku/ReasBook@f9674e6420188b5921fdbff7917aaf0e10cfa8a0:ReasBook/Books/IntroductoryLecturesOnConvexOptimization_Nesterov_2004/README.md (Contributors).
-/

import Incoming.IntroductoryLecturesOnConvexOptimization_Nesterov_2004.Compat
import Incoming.IntroductoryLecturesOnConvexOptimization_Nesterov_2004.Chap03.Proposition_3_26
import Incoming.IntroductoryLecturesOnConvexOptimization_Nesterov_2004.Chap03.Definition_3_1_5
import ReasLib.Optimization.Duality.AffineLowerModel

open scoped BigOperators

universe uX uU

/-
Lemma 3.23 lies in the chapter's primal-dual residual / lower-value domain.

Sampled owner-style declarations:
- `IsLeast`, the canonical order owner for attained lower values;
- mathlib `Finset.centerMass`, the canonical owner for the sampled dual average;
- `gapFunctionCertificate` in `Chap03/Lemma_3_24`, the chapter owner for the sampled certificate;
- `sampledAffineMinorant` in `Chap03/Proposition_3_26`, the chapter owner for one sampled affine
  lower model;
- the affine-map sum `∑ k, α k • ℓ k : X →ᵃ[ℝ] ℝ` in `Chap03/Proposition_3_27`, the canonical
  owner for weighted sums of sampled affine minorants;
- `ReasLib.Optimization.Duality.decomposition_mem_Icc_and_gap_le`, the
  generic closed-interval estimate for the chain
  `0 ≤ (f(x_N) - f^*) + (φ^* - φ(\hat u_N)) ≤ f(x_N) - φ(\hat u_N) ≤ r_N`;
- `compact_convex_concave_minimax` in `Chap03/Theorem_3_37`, whose lower slice-value side uses the
  same canonical lower-value construction `u ↦ sInf ((fun x ↦ Ψ x u) '' P)`;
- `constrainedSubdifferential` in `Chap03/Definition_3_1_5`, applied to the canonical `WithTop ℝ`
  lift of each real-valued slice to express the relative subgradients of the affine lower model.

Best owner abstraction:
- source-facing: the textbook affine model `l_N` built from the sampled selections `u(y_k)` and
  `g(y_k)`, together with the resulting raw gap and interval estimate at the averaged dual point
- core/canonical: the lower slice-value owner
  `u ↦ sInf ((fun x ↦ Ψ x u) '' P)`
- bridge/view: the auxiliary sampled-family specialization of the canonical affine-map sum owner

Primitive data:
- the feasible primal and dual sets `P`, `S`
- the kernel `Ψ`
- the weights `α`, sample points `y`, the sampled-selection maps `u`, `g`
- the iterate `xN`, the attained affine-model minimum `modelMin`, and the residual bound `rN`

Derived API:
- the averaged sampled dual point `(Finset.univ).centerMass α (u ∘ y)`
- the textbook affine model
  `l_N = ∑ k, α k • sampledAffineMinorant (y k) (g (y k)) (Ψ (y k) (u (y k)))`
- the canonical lower slice value `u ↦ sInf ((fun x ↦ Ψ x u) '' P)`
- the auxiliary sampled-family bridge theorem obtained by replacing `u(y_k)` and `g(y_k)` by
  arbitrary sampled families
- the affine-model minimum witness `h_modelMin`
-/

/- IntroductoryLecturesOnConvexOptimization_Nesterov_2004:Chap03/Lemma_3_23.lean
The residual against the attained minimum of the textbook affine model bounds the
primal-dual gap at the center of mass of the sampled dual selections. -/
#check (_root_.ReasLib.Optimization.Duality.gap_le_residual_of_affine_model :
    ∀ {N : ℕ} {X : Type uX} [SeminormedAddCommGroup X] [InnerProductSpace ℝ X]
      {U : Type uU} [AddCommGroup U] [Module ℝ U]
      {P : Set X} {S : Set U} {f : X → ℝ} {Ψ : X → U → ℝ}
      {α : Fin (N + 1) → ℝ} {y : Fin (N + 1) → X} {xN : X}
      {modelMin rN : ℝ} {u : X → U} {g : X → X},
      (∀ k, 0 ≤ α k) →
      (∑ k, α k = 1) →
      (∀ k, u (y k) ∈ S) →
      (∀ k : Fin (N + 1),
        g (y k) ∈ constrainedSubdifferential P (fun z ↦ (Ψ z (u (y k)) : WithTop ℝ)) (y k)) →
      (∀ x ∈ P, ConcaveOn ℝ S (fun v ↦ Ψ x v)) →
      IsLeast
        ((∑ k, α k • sampledAffineMinorant (y k) (g (y k)) (Ψ (y k) (u (y k))) : X →ᵃ[ℝ] ℝ) '' P)
        modelMin →
      f xN - modelMin ≤ rN →
      f xN - sInf ((fun x ↦ Ψ x (Finset.univ.centerMass α (u ∘ y))) '' P) ≤ rN)

/- With the primal and dual comparison bounds and weak duality, the sum of the two
deviations lies in the closed interval from zero to the primal-dual gap. -/
#check (_root_.ReasLib.Optimization.Duality.decomposition_bounds_of_affine_model :
    ∀ {N : ℕ} {X : Type uX} [SeminormedAddCommGroup X] [InnerProductSpace ℝ X]
      {U : Type uU} [AddCommGroup U] [Module ℝ U]
      {P : Set X} {S : Set U} {f : X → ℝ} {Ψ : X → U → ℝ}
      {α : Fin (N + 1) → ℝ} {y : Fin (N + 1) → X} {xN : X}
      {modelMin rN fStar φStar : ℝ} {u : X → U} {g : X → X},
      (∀ k, 0 ≤ α k) →
      (∑ k, α k = 1) →
      (∀ k, u (y k) ∈ S) →
      (∀ k : Fin (N + 1),
        g (y k) ∈ constrainedSubdifferential P (fun z ↦ (Ψ z (u (y k)) : WithTop ℝ)) (y k)) →
      (∀ x ∈ P, ConcaveOn ℝ S (fun v ↦ Ψ x v)) →
      IsLeast
        ((∑ k, α k • sampledAffineMinorant (y k) (g (y k)) (Ψ (y k) (u (y k))) : X →ᵃ[ℝ] ℝ) '' P)
        modelMin →
      f xN - modelMin ≤ rN →
      fStar ≤ f xN →
      sInf ((fun x ↦ Ψ x (Finset.univ.centerMass α (u ∘ y))) '' P) ≤ φStar →
      φStar ≤ fStar →
      (f xN - fStar) + (φStar - sInf ((fun x ↦ Ψ x (Finset.univ.centerMass α (u ∘ y))) '' P)) ∈
          Set.Icc 0 (f xN - sInf ((fun x ↦ Ψ x (Finset.univ.centerMass α (u ∘ y))) '' P)) ∧
        f xN - sInf ((fun x ↦ Ψ x (Finset.univ.centerMass α (u ∘ y))) '' P) ≤ rN)
