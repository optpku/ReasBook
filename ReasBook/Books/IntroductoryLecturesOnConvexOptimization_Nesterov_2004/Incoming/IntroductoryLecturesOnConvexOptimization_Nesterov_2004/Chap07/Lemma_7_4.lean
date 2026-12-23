/-
Authors: Chenyi Li, Siyuan Shao, Yijie Wang, Feiming Wang, Weiran Shi, Yuhao Jiang, Zebo Liu, Wentao Long
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: optpku/ReasBook@f9674e6420188b5921fdbff7917aaf0e10cfa8a0:ReasBook/Books/IntroductoryLecturesOnConvexOptimization_Nesterov_2004/README.md (Contributors).
-/

import Incoming.IntroductoryLecturesOnConvexOptimization_Nesterov_2004.Compat
import Incoming.IntroductoryLecturesOnConvexOptimization_Nesterov_2004.Chap03.Lemma_3_2_7
import Incoming.IntroductoryLecturesOnConvexOptimization_Nesterov_2004.Chap03.Lemma_3_3
import Incoming.IntroductoryLecturesOnConvexOptimization_Nesterov_2004.Chap03.Lemma_3_20
import Incoming.IntroductoryLecturesOnConvexOptimization_Nesterov_2004.Chap03.Theorem_3_17
import Incoming.IntroductoryLecturesOnConvexOptimization_Nesterov_2004.Chap07.Definition_7_23
import Incoming.IntroductoryLecturesOnConvexOptimization_Nesterov_2004.Chap07.Definition_7_26
import Incoming.IntroductoryLecturesOnConvexOptimization_Nesterov_2004.Chap07.Proposition_7_8
import ReasLib.Analysis.Convex.Compactness
import ReasLib.Analysis.Convex.Ellipsoid.Rounding
import ReasLib.Analysis.Convex.Ellipsoid.RoundingDeterminant
import ReasLib.Analysis.Convex.Ellipsoid.Support
import ReasLib.Analysis.Matrix.EuclideanAction

open Matrix
open scoped EllipsoidNotation PositiveDefMatrixNorm SupportFunction

/- Nesterov's Lemma 7.4 interpolates the shape matrix as `G(α) = (1 - α) G + α ggᵀ`.
For `α ∈ [0, 1)`, its unit ellipsoid lies in the convex hull of `E(G, 0)` and `±g`.
Writing `σ = ‖g‖_{G,*}² / n - 1`, the determinant ratio has logarithm
`log (1 + α (n (1 + σ) - 1)) + (n - 1) log (1 - α)`. For `n ≥ 2` and `σ > 0`,
the maximizer is `σ / (n (1 + σ) - 1)`. The optimal value is bounded below by
`log (1 + σ) - σ / (1 + σ)` and by `σ² / ((1 + σ) (2 + σ))`.
The determinant-ratio formula in positive dimension is equation (7.u208) in the formalized source.
-/

/-- The rank-one interpolation `G(α) = (1 - α) G + α ggᵀ`. -/
noncomputable abbrev rankOneUpdatedMatrix {n : ℕ}
    (G : Matrix (Fin n) (Fin n) ℝ) (g : EuclideanSpace ℝ (Fin n)) (α : ℝ) :
    Matrix (Fin n) (Fin n) ℝ :=
  centralSymmetricRoundingUpdatedMatrix G g α

#check (@_root_.centralSymmetricRoundingUpdatedMatrix :
  ∀ {n : ℕ},
    Matrix (Fin n) (Fin n) ℝ → EuclideanSpace ℝ (Fin n) → ℝ → Matrix (Fin n) (Fin n) ℝ)

#check (@_root_.centralSymmetricRoundingUpdatedMatrix_eq :
  ∀ {n : ℕ} (G : Matrix (Fin n) (Fin n) ℝ) (g : EuclideanSpace ℝ (Fin n)) (α : ℝ),
    rankOneUpdatedMatrix G g α = (1 - α) • G + α • Matrix.vecMulVec g g)

#check (@_root_.centralSymmetricRoundingUpdatedMatrix_zero :
  ∀ {n : ℕ} (G : Matrix (Fin n) (Fin n) ℝ) (g : EuclideanSpace ℝ (Fin n)),
    rankOneUpdatedMatrix G g 0 = G)

#check (@_root_.rankOneUpdateAugmentedHull :
  ∀ {n : ℕ},
    Matrix (Fin n) (Fin n) ℝ → EuclideanSpace ℝ (Fin n) → Set (EuclideanSpace ℝ (Fin n)))

#check (@_root_.rankOneUpdateAugmentedHull_def :
  ∀ {n : ℕ} (G : Matrix (Fin n) (Fin n) ℝ) (g : EuclideanSpace ℝ (Fin n)),
    rankOneUpdateAugmentedHull G g =
      convexHull ℝ (E(G, (0 : EuclideanSpace ℝ (Fin n))) ∪ ({g, -g} : Set (EuclideanSpace ℝ (Fin n)))))

#check (@_root_.rankOneUpdateSigma :
  ∀ {n : ℕ} (G : Matrix (Fin n) (Fin n) ℝ) (hG : G.PosDef) (g : EuclideanSpace ℝ (Fin n)),
    ℝ)

#check (@_root_.rankOneUpdateSigma_def :
  ∀ {n : ℕ} (G : Matrix (Fin n) (Fin n) ℝ) (hG : G.PosDef) (g : EuclideanSpace ℝ (Fin n)),
    rankOneUpdateSigma G hG g =
      (‖g‖[⟨G, hG⟩,*] ^ (2 : ℕ)) / n - 1)

#check (@_root_.rankOneUpdatePotential :
  ∀ {n : ℕ} (G : Matrix (Fin n) (Fin n) ℝ) (hG : G.PosDef) (g : EuclideanSpace ℝ (Fin n)) (α : ℝ),
    ℝ)

#check (@_root_.rankOneUpdatePotential_def :
  ∀ {n : ℕ} (G : Matrix (Fin n) (Fin n) ℝ) (hG : G.PosDef) (g : EuclideanSpace ℝ (Fin n)) (α : ℝ),
    rankOneUpdatePotential G hG g α =
      Real.log (1 + α * ((n : ℝ) * (1 + rankOneUpdateSigma G hG g) - 1)) +
        ((n : ℝ) - 1) * Real.log (1 - α))

#check (@_root_.rankOneUpdateOptimalAlpha :
  ∀ {n : ℕ} (G : Matrix (Fin n) (Fin n) ℝ) (hG : G.PosDef) (g : EuclideanSpace ℝ (Fin n)),
    ℝ)

#check (@_root_.rankOneUpdateOptimalAlpha_def :
  ∀ {n : ℕ} (G : Matrix (Fin n) (Fin n) ℝ) (hG : G.PosDef) (g : EuclideanSpace ℝ (Fin n)),
    rankOneUpdateOptimalAlpha G hG g =
      rankOneUpdateSigma G hG g /
        ((n : ℝ) * (1 + rankOneUpdateSigma G hG g) - 1))

#check (@_root_.rankOneUpdateOptimalAlpha_mem_Ico :
  ∀ {n : ℕ} (G : Matrix (Fin n) (Fin n) ℝ) (hG : G.PosDef) (g : EuclideanSpace ℝ (Fin n)) (hn : 2 ≤ n)
    (hσ : 0 < rankOneUpdateSigma G hG g),
    rankOneUpdateOptimalAlpha G hG g ∈ Set.Ico (0 : ℝ) 1)

#check (@_root_.centralSymmetricRoundingUpdatedMatrix_posDef :
  ∀ {n : ℕ} (G : Matrix (Fin n) (Fin n) ℝ) (hG : G.PosDef) (g : EuclideanSpace ℝ (Fin n)) {α : ℝ}
    (hα : α ∈ Set.Ico (0 : ℝ) 1),
    (rankOneUpdatedMatrix G g α).PosDef)

#check (@_root_.positiveDefMatrixNorm_sq_eq_inner :
  ∀ {n : ℕ} (G : {A : Matrix (Fin n) (Fin n) ℝ // A.PosDef}) (x : EuclideanSpace ℝ (Fin n)),
    ‖x‖[G] ^ (2 : ℕ) =
      inner ℝ ((Matrix.toEuclideanLin G.1) x) x)

#check (@_root_.Matrix.vecMulVec_quadratic :
  ∀ {n : ℕ} (g z : EuclideanSpace ℝ (Fin n)),
    inner ℝ ((Matrix.vecMulVec g g).toEuclideanLin z) z = (inner ℝ g z) ^ (2 : ℕ))

#check (@_root_.Matrix.det_one_add_rankOneCorrection :
  ∀ {n : ℕ} (G : Matrix (Fin n) (Fin n) ℝ) (g : EuclideanSpace ℝ (Fin n)) (c : ℝ),
    (1 + Matrix.replicateRow (Fin 1) g.ofLp * G⁻¹ *
        Matrix.replicateCol (Fin 1) ((c • g).ofLp)).det =
      1 + c * inner ℝ g ((Matrix.toEuclideanLin G⁻¹) g))

#check (@_root_.rankOneUpdatedMatrix_detRatio_of_pos :
  ∀ {n : ℕ} (G : Matrix (Fin n) (Fin n) ℝ) (hG : G.PosDef) (g : EuclideanSpace ℝ (Fin n)) {α : ℝ}
    (hn : 0 < n) (hα : α ∈ Set.Ico (0 : ℝ) 1),
    Matrix.det (rankOneUpdatedMatrix G g α) / Matrix.det G =
      (1 - α) ^ (n - 1) *
        (1 + α * (((n : ℝ) * (1 + rankOneUpdateSigma G hG g)) - 1)))

#check (@_root_.Real.neg_log_one_sub_le_div :
  ∀ {α : ℝ} (hα : α ∈ Set.Ico (0 : ℝ) 1),
    -Real.log (1 - α) ≤ α / (1 - α))

#check (@_root_.Real.log_one_add_sub_div_ge_sq_div :
  ∀ {σ : ℝ} (hσ : 0 ≤ σ),
    σ ^ (2 : ℕ) / ((1 + σ) * (2 + σ)) ≤
      Real.log (1 + σ) - σ / (1 + σ))

section

variable {n : ℕ}

#check (_root_.IsCompact.convexJoin (E := EuclideanSpace ℝ (Fin n)) :
  ∀ {s t : Set (EuclideanSpace ℝ (Fin n))} (hs : IsCompact s) (ht : IsCompact t),
    IsCompact (convexJoin ℝ s t))

#check (_root_.SupportFunction.primal_pair_neg_eq_abs_inner (E := EuclideanSpace ℝ (Fin n)) :
  ∀ (g x : EuclideanSpace ℝ (Fin n)),
    ξ[({g, -g} : Set (EuclideanSpace ℝ (Fin n)))] x = ((|inner ℝ g x| : ℝ) : EReal))

end

#check (@_root_.affineEllipsoid_isCompact_of_posDef :
  ∀ {n : ℕ} (G : Matrix (Fin n) (Fin n) ℝ) (hG : G.PosDef) (v : EuclideanSpace ℝ (Fin n)),
    IsCompact (E(G, v)))

#check (@_root_.affineEllipsoid_convex_of_posDef :
  ∀ {n : ℕ} (G : Matrix (Fin n) (Fin n) ℝ) (hG : G.PosDef),
    Convex ℝ (E(G, (0 : EuclideanSpace ℝ (Fin n)))))

#check (@_root_.rankOneUpdateAugmentedHull_isCompact :
  ∀ {n : ℕ} (G : Matrix (Fin n) (Fin n) ℝ) (hG : G.PosDef) (g : EuclideanSpace ℝ (Fin n)),
    IsCompact (rankOneUpdateAugmentedHull G g))

#check (@_root_.SupportFunction.primal_affineEllipsoid_zero_eq_norm :
  ∀ {n : ℕ} (H : Matrix (Fin n) (Fin n) ℝ) (hH : H.PosDef) (x : EuclideanSpace ℝ (Fin n)),
    ξ[E(H, (0 : EuclideanSpace ℝ (Fin n)))] x = (((‖x‖[⟨H, hH⟩] : ℝ)) : EReal))

#check (@_root_.SupportFunction.primal_rankOneUpdateAugmentedHull_eq_max :
  ∀ {n : ℕ} (G : Matrix (Fin n) (Fin n) ℝ) (hG : G.PosDef) (g x : EuclideanSpace ℝ (Fin n)),
    ξ[rankOneUpdateAugmentedHull G g] x =
      max ((((‖x‖[⟨G, hG⟩] : ℝ)) : EReal))
        ((((|inner ℝ g x| : ℝ)) : EReal)))

#check (@_root_.centralSymmetricRoundingUpdatedMatrix_toEuclideanLin :
  ∀ {n : ℕ} (G : Matrix (Fin n) (Fin n) ℝ) (g x : EuclideanSpace ℝ (Fin n)) (α : ℝ),
    (rankOneUpdatedMatrix G g α).toEuclideanLin x =
      (1 - α) • (G.toEuclideanLin x) + α • ((Matrix.vecMulVec g g).toEuclideanLin x))

#check (@_root_.centralSymmetricRoundingUpdatedMatrix_primalNorm_sq :
  ∀ {n : ℕ} (G : Matrix (Fin n) (Fin n) ℝ) (hG : G.PosDef) (g x : EuclideanSpace ℝ (Fin n)) {α : ℝ}
    (hα : α ∈ Set.Ico (0 : ℝ) 1),
    ‖x‖[⟨rankOneUpdatedMatrix G g α, centralSymmetricRoundingUpdatedMatrix_posDef G hG g hα⟩] ^
        (2 : ℕ) =
      (1 - α) * ‖x‖[⟨G, hG⟩] ^ (2 : ℕ) + α * (inner ℝ g x) ^ (2 : ℕ))

#check (@_root_.centralSymmetricRoundingUpdatedMatrix_primalNorm_le_max :
  ∀ {n : ℕ} (G : Matrix (Fin n) (Fin n) ℝ) (hG : G.PosDef) (g x : EuclideanSpace ℝ (Fin n)) {α : ℝ}
    (hα : α ∈ Set.Ico (0 : ℝ) 1),
    ‖x‖[⟨rankOneUpdatedMatrix G g α, centralSymmetricRoundingUpdatedMatrix_posDef G hG g hα⟩] ≤
      max ‖x‖[⟨G, hG⟩] |inner ℝ g x|)

#check (@_root_.rankOneUpdatedMatrix_affineEllipsoid_subset_augmentedHull :
  ∀ {n : ℕ} (G : Matrix (Fin n) (Fin n) ℝ) (hG : G.PosDef) (g : EuclideanSpace ℝ (Fin n)) {α : ℝ}
    (hα : α ∈ Set.Ico (0 : ℝ) 1),
    E(rankOneUpdatedMatrix G g α, (0 : EuclideanSpace ℝ (Fin n))) ⊆
      rankOneUpdateAugmentedHull G g)

#check (@_root_.rankOneUpdatePotential_eq_log_det_ratio :
  ∀ {n : ℕ} (G : Matrix (Fin n) (Fin n) ℝ) (hG : G.PosDef) (g : EuclideanSpace ℝ (Fin n)) {α : ℝ}
    (hα : α ∈ Set.Ico (0 : ℝ) 1),
    rankOneUpdatePotential G hG g α =
      Real.log (Matrix.det (rankOneUpdatedMatrix G g α) / Matrix.det G))

#check (@_root_.rankOneUpdatePotential_isMaxOn_optimalAlpha :
  ∀ {n : ℕ} (G : Matrix (Fin n) (Fin n) ℝ) (hG : G.PosDef) (g : EuclideanSpace ℝ (Fin n)) (hn : 2 ≤ n)
    (hσ : 0 < rankOneUpdateSigma G hG g),
    IsMaxOn (rankOneUpdatePotential G hG g) (Set.Ico (0 : ℝ) 1)
      (rankOneUpdateOptimalAlpha G hG g))

#check (@_root_.rankOneUpdatePotential_at_optimalAlpha :
  ∀ {n : ℕ} (G : Matrix (Fin n) (Fin n) ℝ) (hG : G.PosDef) (g : EuclideanSpace ℝ (Fin n)) (hn : 2 ≤ n)
    (hσ : 0 < rankOneUpdateSigma G hG g),
    rankOneUpdatePotential G hG g (rankOneUpdateOptimalAlpha G hG g) =
      Real.log (1 + rankOneUpdateSigma G hG g) +
        ((n : ℝ) - 1) *
          Real.log
            (((n : ℝ) - 1) * (1 + rankOneUpdateSigma G hG g) /
              ((n : ℝ) * (1 + rankOneUpdateSigma G hG g) - 1)))

#check (@_root_.rankOneUpdatePotential_optimalAlpha_lower_bound_log :
  ∀ {n : ℕ} (G : Matrix (Fin n) (Fin n) ℝ) (hG : G.PosDef) (g : EuclideanSpace ℝ (Fin n)) (hn : 2 ≤ n)
    (hσ : 0 < rankOneUpdateSigma G hG g),
    Real.log (1 + rankOneUpdateSigma G hG g) -
        rankOneUpdateSigma G hG g / (1 + rankOneUpdateSigma G hG g) ≤
      rankOneUpdatePotential G hG g (rankOneUpdateOptimalAlpha G hG g))

/- IntroductoryLecturesOnConvexOptimization_Nesterov_2004:Chap07/Lemma_7_4.lean
The rational lower bound on the optimal logarithmic determinant potential. -/
#check (@_root_.rankOneUpdatePotential_optimalAlpha_lower_bound_rational :
  ∀ {n : ℕ} (G : Matrix (Fin n) (Fin n) ℝ) (hG : G.PosDef) (g : EuclideanSpace ℝ (Fin n)) (hn : 2 ≤ n)
    (hσ : 0 < rankOneUpdateSigma G hG g),
    (rankOneUpdateSigma G hG g ^ (2 : ℕ)) /
        ((1 + rankOneUpdateSigma G hG g) * (2 + rankOneUpdateSigma G hG g)) ≤
      rankOneUpdatePotential G hG g (rankOneUpdateOptimalAlpha G hG g))
