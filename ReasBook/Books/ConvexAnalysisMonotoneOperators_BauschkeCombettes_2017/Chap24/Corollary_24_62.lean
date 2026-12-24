/-
Authors: Yifan Bai, Zichen Wang, Zaiwen Wen
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: optpku/ReasBook@27b1884b425e21534fa998f6ea571f578671cc34:ReasBook/Books/ConvexAnalysisMonotoneOperators_BauschkeCombettes_2017/README.md (Contributors).
-/

import ConvexAnalysisMonotoneOperators_BauschkeCombettes_2017.Chap12.ScaledProximityOperator
import ConvexAnalysisMonotoneOperators_BauschkeCombettes_2017.Chap13.Corollary_13_38
import ConvexAnalysisMonotoneOperators_BauschkeCombettes_2017.Chap16.Proposition_16_6
import ConvexAnalysisMonotoneOperators_BauschkeCombettes_2017.Chap16.Proposition_16_44
import ConvexAnalysisMonotoneOperators_BauschkeCombettes_2017.Chap16.Theorem_16_56
import ConvexAnalysisMonotoneOperators_BauschkeCombettes_2017.Chap24.Corollary_24_61
import ConvexAnalysisMonotoneOperators_BauschkeCombettes_2017.Chap24.Proposition_24_58

open ERealFunction
open scoped InnerProductSpace Pointwise

section

variable {N : ℕ}
variable (φ : EuclideanSpace ℝ (Fin N) → Set.Ioi (⊥ : EReal))
variable (hφ : φ ∈ Γ₀(EuclideanSpace ℝ (Fin N)))
variable (hφsymm : CoordinatePermutationInvariant φ)

/-- If `φ ∈ Γ₀(ℝ^N)` is symmetric, then its packaged Fenchel conjugate `φ∗[hφ]` is symmetric as a
`]-∞,+∞]`-valued function as well. -/
theorem gammaZeroConjugate_coordinatePermutationInvariant
    (φ : EuclideanSpace ℝ (Fin N) → Set.Ioi (⊥ : EReal))
    (hφ : φ ∈ Γ₀(EuclideanSpace ℝ (Fin N)))
    (hφsymm : CoordinatePermutationInvariant φ)
    :
    CoordinatePermutationInvariant (φ∗[hφ]) := by
  intro σ x
  apply Subtype.ext
  simpa [gammaZeroConjugate_apply] using
    ERealFunction.conjugate_coordinatePermutationInvariant hφsymm σ x

/-- The canonical packaged spectral pullback of the Fenchel conjugate `φ∗[hφ]`. -/
noncomputable abbrev properSymmetricMatrixSpectralPullbackConjugate
    (φ : EuclideanSpace ℝ (Fin N) → Set.Ioi (⊥ : EReal))
    (hφ : φ ∈ Γ₀(EuclideanSpace ℝ (Fin N)))
    (hφsymm : CoordinatePermutationInvariant φ) :
    SquareMatrixSpace N → Set.Ioi (⊥ : EReal) :=
  properSymmetricMatrixSpectralPullback
    (φ∗[hφ])
    (gammaZeroConjugate_mem_gammaZero hφ).2.nonempty
    (gammaZeroConjugate_coordinatePermutationInvariant φ hφ hφsymm)

/-- The canonical packaged spectral pullback of `φ∗[hφ]` belongs to `Γ₀(S^N)`. -/
theorem properSymmetricMatrixSpectralPullbackConjugate_mem_gammaZero
    (φ : EuclideanSpace ℝ (Fin N) → Set.Ioi (⊥ : EReal))
    (hφ : φ ∈ Γ₀(EuclideanSpace ℝ (Fin N)))
    (hφsymm : CoordinatePermutationInvariant φ) :
    properSymmetricMatrixSpectralPullbackConjugate φ hφ hφsymm ∈ Γ₀(SquareMatrixSpace N) :=
  properSymmetricMatrixSpectralPullback_mem_gammaZero
    (φ∗[hφ])
    (gammaZeroConjugate_mem_gammaZero hφ).2.nonempty
    (gammaZeroConjugate_coordinatePermutationInvariant φ hφ hφsymm)
    (gammaZeroConjugate_mem_gammaZero hφ)

/-- Helper for Corollary 24.62: a subgradient `p` of the spectral pullback of `φ∗` at `q` is
attached to a symmetric matrix `q`, because the pullback is `⊤` off the symmetric locus. -/
private theorem isHermitian_of_mem_subdifferential_spectralPullbackConjugate
    (φ : EuclideanSpace ℝ (Fin N) → Set.Ioi (⊥ : EReal))
    (hφ : φ ∈ Γ₀(EuclideanSpace ℝ (Fin N)))
    (hφsymm : CoordinatePermutationInvariant φ) {p q : SquareMatrixSpace N}
    (h : p ∈ (∂ (properSymmetricMatrixSpectralPullbackConjugate φ hφ hφsymm)) q) :
    (euclideanToMatrix q).IsHermitian := by
  by_contra hq
  have htop : (properSymmetricMatrixSpectralPullbackConjugate φ hφ hφsymm q : EReal) = ⊤ :=
    symmetricMatrixSpectralPullback_apply_of_not_isHermitian _ hq
  obtain ⟨y, hy⟩ :=
    (properSymmetricMatrixSpectralPullbackConjugate_mem_gammaZero φ hφ hφsymm).2.nonempty
  -- The subgradient inequality at a point of finite value would bound `⊤` by a finite number.
  have hle : ((⟪y - q, p⟫_ℝ : ℝ) : EReal) +
        (properSymmetricMatrixSpectralPullbackConjugate φ hφ hφsymm q : EReal) ≤
      (properSymmetricMatrixSpectralPullbackConjugate φ hφ hφsymm y : EReal) :=
    (mem_subdifferential_iff _ q p).1 h y
  rw [htop, EReal.add_top_of_ne_bot (EReal.coe_ne_bot _)] at hle
  exact absurd (mem_effectiveDomain_iff.1 hy) (not_lt.2 hle)

/-- Helper for Corollary 24.62: between symmetric matrices, the subdifferentials of the spectral
pullbacks of `φ∗` and of `φ` are inverse to each other. -/
private theorem mem_subdifferential_spectralPullback_of_mem_subdifferential_conjugate
    (φ : EuclideanSpace ℝ (Fin N) → Set.Ioi (⊥ : EReal))
    (hφ : φ ∈ Γ₀(EuclideanSpace ℝ (Fin N)))
    (hφsymm : CoordinatePermutationInvariant φ) {p q : SquareMatrixSpace N}
    (hp : (euclideanToMatrix p).IsHermitian)
    (h : p ∈ (∂ (properSymmetricMatrixSpectralPullbackConjugate φ hφ hφsymm)) q) :
    q ∈ (∂ (properSymmetricMatrixSpectralPullback φ hφ.2.nonempty hφsymm)) p := by
  have hq := isHermitian_of_mem_subdifferential_spectralPullbackConjugate φ hφ hφsymm h
  have hF := properSymmetricMatrixSpectralPullback_mem_gammaZero φ hφ.2.nonempty hφsymm hφ
  have hG := properSymmetricMatrixSpectralPullbackConjugate_mem_gammaZero φ hφ hφsymm
  have hconj : (φ∗[hφ]).asEReal = conjugate φ.asEReal :=
    funext fun u ↦ gammaZeroConjugate_apply φ hφ u
  -- On symmetric matrices, Proposition 24.60 computes both conjugates.
  have hGq : (properSymmetricMatrixSpectralPullbackConjugate φ hφ hφsymm q : EReal) =
      conjugate (properSymmetricMatrixSpectralPullback φ hφ.2.nonempty hφsymm).asEReal q := by
    have h60 := conjugate_symmetricMatrixSpectralPullback_apply_eq_conjugate_apply_eigenvalues
      φ hφsymm (euclideanToMatrix q) hq
    rw [matrixToEuclidean_euclideanToMatrix] at h60
    refine Eq.trans ?_ h60.symm
    exact (symmetricMatrixSpectralPullback_apply_of_isHermitian _ hq).trans
      (gammaZeroConjugate_apply φ hφ _)
  have hGp : conjugate (properSymmetricMatrixSpectralPullbackConjugate φ hφ hφsymm).asEReal p =
      (properSymmetricMatrixSpectralPullback φ hφ.2.nonempty hφsymm p : EReal) := by
    have h60 := conjugate_symmetricMatrixSpectralPullback_apply_eq_conjugate_apply_eigenvalues
      (φ∗[hφ]) (gammaZeroConjugate_coordinatePermutationInvariant φ hφ hφsymm)
      (euclideanToMatrix p) hp
    rw [matrixToEuclidean_euclideanToMatrix, hconj, biconjugate_eq_of_mem_gammaZero hφ] at h60
    exact h60.trans (symmetricMatrixSpectralPullback_apply_of_isHermitian φ hp).symm
  -- Read the two Fenchel--Young equalities as the same identity.
  have hFY := (mem_subdifferential_iff_fenchel_young_eq_of_nonempty_effectiveDomain
    _ hG.2.nonempty q p).1 h
  refine (mem_subdifferential_iff_fenchel_young_eq_of_nonempty_effectiveDomain
    _ hF.2.nonempty p q).2 ?_
  rw [hGq, hGp] at hFY
  rw [add_comm, hFY, real_inner_comm]

/-- Corollary 24.62: if `φ ∈ Γ₀(ℝ^N)` is symmetric, if `γ ∈ ℝ_{++}`, and if `A` is a real
symmetric `N × N` matrix, then the proximity operator of the spectral pullback `φ ∘ λ`, expressed
on the ambient Euclidean matrix model `SquareMatrixSpace N`, satisfies Moreau's decomposition
with the spectral pullback of the Fenchel conjugate `φ*`. The symmetry of `A` cannot be dropped in
the ambient model: both proximity operators take symmetric values, so the displayed identity fails
for every matrix `A` that is not symmetric. -/
theorem symmetricMatrixSpectralPullback_prox_eq_sub_scaledProx_conjugate
    (φ : EuclideanSpace ℝ (Fin N) → Set.Ioi (⊥ : EReal))
    (hφ : φ ∈ Γ₀(EuclideanSpace ℝ (Fin N)))
    (hφsymm : CoordinatePermutationInvariant φ)
    (γ : PosReal) (A : Matrix (Fin N) (Fin N) ℝ) (hA : A.IsHermitian) :
    Prox[
      γ,
      properSymmetricMatrixSpectralPullback φ hφ.2.nonempty hφsymm,
      properSymmetricMatrixSpectralPullback_mem_gammaZero φ hφ.2.nonempty hφsymm hφ
    ] (matrixToEuclidean A) =
      matrixToEuclidean A -
        (γ : ℝ) • Prox[
          (γ⁻¹ : PosReal),
          properSymmetricMatrixSpectralPullbackConjugate φ hφ hφsymm,
          properSymmetricMatrixSpectralPullbackConjugate_mem_gammaZero φ hφ hφsymm
        ]
          ((γ : ℝ)⁻¹ • matrixToEuclidean A) := by
  have hγ : (γ : ℝ) ≠ 0 := γ.2.ne'
  have hF := properSymmetricMatrixSpectralPullback_mem_gammaZero φ hφ.2.nonempty hφsymm hφ
  have hG := properSymmetricMatrixSpectralPullbackConjugate_mem_gammaZero φ hφ hφsymm
  generalize hq : Prox[(γ⁻¹ : PosReal), properSymmetricMatrixSpectralPullbackConjugate φ hφ hφsymm,
    properSymmetricMatrixSpectralPullbackConjugate_mem_gammaZero φ hφ hφsymm]
      ((γ : ℝ)⁻¹ • matrixToEuclidean A) = q
  -- The first-order condition for `q` says that `A - γ q` is a subgradient of the conjugate owner.
  have hsub : matrixToEuclidean A - (γ : ℝ) • q ∈
      (∂ (properSymmetricMatrixSpectralPullbackConjugate φ hφ hφsymm)) q := by
    have h := (eq_proximityOperator_iff_sub_mem_subdifferential
      (smul_mem_gammaZero _ hG γ⁻¹) ((γ : ℝ)⁻¹ • matrixToEuclidean A) q).1 hq.symm
    rw [subdifferential_posReal_smul_eq_smul] at h
    change _ ∈ ((γ : ℝ)⁻¹) • ((∂ (properSymmetricMatrixSpectralPullbackConjugate φ hφ hφsymm)) q)
      at h
    rw [Set.mem_smul_set_iff_inv_smul_mem₀ (inv_ne_zero hγ), inv_inv, smul_sub, smul_smul,
      mul_inv_cancel₀ hγ, one_smul] at h
    exact h
  have hqH := isHermitian_of_mem_subdifferential_spectralPullbackConjugate φ hφ hφsymm hsub
  have hpH : (euclideanToMatrix (matrixToEuclidean A - (γ : ℝ) • q)).IsHermitian := by
    have hmat : euclideanToMatrix (matrixToEuclidean A - (γ : ℝ) • q) =
        A - (γ : ℝ) • euclideanToMatrix q := by
      ext i j
      simp
    rw [hmat]
    exact hA.sub (hqH.smul (IsSelfAdjoint.all _))
  -- Invert the subdifferential and read the first-order condition for `A - γ q`.
  symm
  refine (eq_proximityOperator_iff_sub_mem_subdifferential
    (smul_mem_gammaZero _ hF γ) (matrixToEuclidean A) _).2 ?_
  rw [subdifferential_posReal_smul_eq_smul, sub_sub_cancel]
  exact Set.smul_mem_smul_set
    (mem_subdifferential_spectralPullback_of_mem_subdifferential_conjugate φ hφ hφsymm hpH hsub)

end
