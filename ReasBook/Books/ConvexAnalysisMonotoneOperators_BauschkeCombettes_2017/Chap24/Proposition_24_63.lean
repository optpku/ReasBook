/-
Authors: Yifan Bai, Zichen Wang, Zaiwen Wen
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: optpku/ReasBook@27b1884b425e21534fa998f6ea571f578671cc34:ReasBook/Books/ConvexAnalysisMonotoneOperators_BauschkeCombettes_2017/README.md (Contributors).
-/

import ConvexAnalysisMonotoneOperators_BauschkeCombettes_2017.Chap13.Proposition_13_15
import ConvexAnalysisMonotoneOperators_BauschkeCombettes_2017.Chap16.Proposition_16_4
import ConvexAnalysisMonotoneOperators_BauschkeCombettes_2017.Chap16.Theorem_16_56
import ConvexAnalysisMonotoneOperators_BauschkeCombettes_2017.Chap17.Proposition_17_45
import ConvexAnalysisMonotoneOperators_BauschkeCombettes_2017.Chap24.Corollary_24_61
import ConvexAnalysisMonotoneOperators_BauschkeCombettes_2017.Chap24.Corollary_24_62
import ConvexAnalysisMonotoneOperators_BauschkeCombettes_2017.Chap24.Fact_24_59

open Matrix
open scoped ERealFunction Gradient InnerProductSpace

noncomputable section

section

variable {N : ℕ}
variable (φ : EuclideanSpace ℝ (Fin N) → Set.Ioi (⊥ : EReal))

/-- Proposition 24.63 (1): for a symmetric `φ ∈ Γ₀(ℝ^N)` and real symmetric matrices `A` and
`B`, the spectral pullback and its conjugate satisfy the source Fenchel--Young equality at `A` and
`B`, together with the corresponding eigenvalue pairing bound. -/
theorem spectral_pullback_eq_add_conjugate_and_eigenvalue_pairing_le
    (hφ : φ ∈ Γ₀(EuclideanSpace ℝ (Fin N)))
    (hφsymm : CoordinatePermutationInvariant φ)
    (A B : Matrix (Fin N) (Fin N) ℝ) (hA : A.IsHermitian) (hB : B.IsHermitian) :
    (symmetricMatrixSpectralPullback φ (matrixToEuclidean A) : EReal) +
        ERealFunction.conjugate (symmetricMatrixSpectralPullback φ) (matrixToEuclidean B) =
      (φ (symmetricMatrixEigenvalues hA) : EReal) +
        ERealFunction.conjugate (Function.asEReal φ) (symmetricMatrixEigenvalues hB) ∧
      ((⟪symmetricMatrixEigenvalues hA, symmetricMatrixEigenvalues hB⟫_ℝ : ℝ) : EReal) ≤
        (φ (symmetricMatrixEigenvalues hA) : EReal) +
          ERealFunction.conjugate (Function.asEReal φ) (symmetricMatrixEigenvalues hB) := by
  refine ⟨?_, ERealFunction.fenchel_young_inequality
    (ERealFunction.isProper_of_mem_gammaZero hφ) _ _⟩
  rw [symmetricMatrixSpectralPullback_matrixToEuclidean_apply φ A hA,
    conjugate_symmetricMatrixSpectralPullback_apply_eq_conjugate_apply_eigenvalues φ hφsymm B hB]

/-- Companion to Proposition 24.63 (1): the spectral pullback and its conjugate evaluate at
Hermitian matrices by the corresponding eigenvalue formulas. -/
theorem spectral_pullback_eq_add_conjugate
    (hφsymm : CoordinatePermutationInvariant φ)
    (A B : Matrix (Fin N) (Fin N) ℝ) (hA : A.IsHermitian) (hB : B.IsHermitian) :
    (symmetricMatrixSpectralPullback φ (matrixToEuclidean A) : EReal) +
        ERealFunction.conjugate (symmetricMatrixSpectralPullback φ) (matrixToEuclidean B) =
      (φ (symmetricMatrixEigenvalues hA) : EReal) +
        ERealFunction.conjugate (Function.asEReal φ) (symmetricMatrixEigenvalues hB) := by
  rw [symmetricMatrixSpectralPullback_matrixToEuclidean_apply φ A hA,
    conjugate_symmetricMatrixSpectralPullback_apply_eq_conjugate_apply_eigenvalues φ hφsymm B hB]

/-- Companion to Proposition 24.63 (1): the ordered eigenvalue pairing satisfies the
Fenchel--Young bound attached to `φ` and its conjugate. -/
theorem eigenvalue_pairing_le_add_conjugate
    (hφ : φ ∈ Γ₀(EuclideanSpace ℝ (Fin N)))
    (A B : Matrix (Fin N) (Fin N) ℝ) (hA : A.IsHermitian) (hB : B.IsHermitian) :
    ((⟪symmetricMatrixEigenvalues hA, symmetricMatrixEigenvalues hB⟫_ℝ : ℝ) : EReal) ≤
      (φ (symmetricMatrixEigenvalues hA) : EReal) +
        ERealFunction.conjugate (Function.asEReal φ) (symmetricMatrixEigenvalues hB) :=
  ERealFunction.fenchel_young_inequality (ERealFunction.isProper_of_mem_gammaZero hφ) _ _

/- Proposition 24.63 (2): the Theobald trace bound is exactly the current-repository owner
`theobald_trace_le_eigenvalues_dotProduct`. -/
#check theobald_trace_le_eigenvalues_dotProduct

/-- Helper for Proposition 24.63: for a symmetric left factor, the ambient pairing is the trace
pairing. -/
private theorem inner_matrixToEuclidean_eq_trace_mul {A : Matrix (Fin N) (Fin N) ℝ}
    (hA : A.IsHermitian) (B : Matrix (Fin N) (Fin N) ℝ) :
    ⟪matrixToEuclidean A, matrixToEuclidean B⟫_ℝ = Matrix.trace (A * B) := by
  rw [PiLp.inner_apply, Fintype.sum_prod_type_right, Matrix.trace]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [Matrix.diag_apply, Matrix.mul_apply]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have hsymm : A i j = A j i := by simpa using hA.apply j i
  simp [hsymm, mul_comm]

/-- Helper for Proposition 24.63: the Euclidean pairing of two ordered eigenvalue vectors. -/
private theorem inner_symmetricMatrixEigenvalues {A B : Matrix (Fin N) (Fin N) ℝ}
    (hA : A.IsHermitian) (hB : B.IsHermitian) :
    ⟪symmetricMatrixEigenvalues hA, symmetricMatrixEigenvalues hB⟫_ℝ =
      dotProduct hA.eigenvalues hB.eigenvalues := by
  rw [PiLp.inner_apply, dotProduct]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  simp [mul_comm]

/-- Helper for Proposition 24.63: the coordinates of the ordered eigenvalue vector. -/
private theorem equiv_symmetricMatrixEigenvalues {A : Matrix (Fin N) (Fin N) ℝ}
    (hA : A.IsHermitian) :
    (EuclideanSpace.equiv (Fin N) ℝ) (symmetricMatrixEigenvalues hA) = hA.eigenvalues :=
  ContinuousLinearEquiv.apply_symm_apply _ _

/-- Helper for Proposition 24.63: the packaged spectral pullback has the same subgradients as the
extended-real one. -/
private theorem mem_subdifferential_properSpectralPullback_iff
    (hproper : (ERealFunction.effectiveDomain φ).Nonempty)
    (hφsymm : CoordinatePermutationInvariant φ) {x b : SquareMatrixSpace N} :
    b ∈ (∂ (properSymmetricMatrixSpectralPullback φ hproper hφsymm)) x ↔
      b ∈ (∂ (symmetricMatrixSpectralPullback φ)) x :=
  Iff.rfl

/-- Helper for Proposition 24.63: between symmetric matrices, the subdifferential of the spectral
pullback is described by the Fenchel--Young equality in terms of the eigenvalues. -/
private theorem mem_subdifferential_spectralPullback_iff_contact
    (hφ : φ ∈ Γ₀(EuclideanSpace ℝ (Fin N)))
    (hφsymm : CoordinatePermutationInvariant φ)
    (A B : Matrix (Fin N) (Fin N) ℝ) (hA : A.IsHermitian) (hB : B.IsHermitian) :
    matrixToEuclidean B ∈ (∂ (symmetricMatrixSpectralPullback φ)) (matrixToEuclidean A) ↔
      (φ (symmetricMatrixEigenvalues hA) : EReal) +
          ERealFunction.conjugate (Function.asEReal φ) (symmetricMatrixEigenvalues hB) =
        ((⟪matrixToEuclidean A, matrixToEuclidean B⟫_ℝ : ℝ) : EReal) := by
  have hF := properSymmetricMatrixSpectralPullback_mem_gammaZero φ hφ.2.nonempty hφsymm hφ
  rw [← spectral_pullback_eq_add_conjugate φ hφsymm A B hA hB]
  exact ERealFunction.mem_subdifferential_iff_fenchel_young_eq_of_nonempty_effectiveDomain
    _ hF.2.nonempty (matrixToEuclidean A) (matrixToEuclidean B)

/-- Conjugation by an orthogonal matrix sends subgradients of `φ` to subgradients of its spectral
pullback. -/
theorem orthogonalDiagonal_mem_subdifferential_spectralPullback
    (hφ : φ ∈ Γ₀(EuclideanSpace ℝ (Fin N)))
    (hφsymm : CoordinatePermutationInvariant φ)
    (U : Matrix.orthogonalGroup (Fin N) ℝ) {p d : EuclideanSpace ℝ (Fin N)} (hd : d ∈ (∂ φ) p) :
    matrixToEuclidean ((U : Matrix (Fin N) (Fin N) ℝ) *
        Matrix.diagonal ((EuclideanSpace.equiv (Fin N) ℝ) d) *
        (U : Matrix (Fin N) (Fin N) ℝ)ᵀ) ∈
      (∂ (properSymmetricMatrixSpectralPullback φ hφ.2.nonempty hφsymm))
        (matrixToEuclidean ((U : Matrix (Fin N) (Fin N) ℝ) *
          Matrix.diagonal ((EuclideanSpace.equiv (Fin N) ℝ) p) *
          (U : Matrix (Fin N) (Fin N) ℝ)ᵀ)) := by
  have hF := properSymmetricMatrixSpectralPullback_mem_gammaZero φ hφ.2.nonempty hφsymm hφ
  have hD := orthogonalDiagonal_isHermitian U ((EuclideanSpace.equiv (Fin N) ℝ) d)
  refine (ERealFunction.mem_subdifferential_iff_fenchel_young_eq_of_nonempty_effectiveDomain
    _ hF.2.nonempty _ _).2 ?_
  -- The value and the pairing only depend on the diagonal data.
  have hvalue := symmetricMatrixSpectralPullback_orthogonalDiagonal_apply φ hφsymm U p
  have hpair := orthogonalDiagonal_pairing_eq_inner U ((EuclideanSpace.equiv (Fin N) ℝ) p)
    ((EuclideanSpace.equiv (Fin N) ℝ) d)
  -- So does the conjugate, by Proposition 24.60 and the symmetry of `φ∗`.
  have hconj := (conjugate_symmetricMatrixSpectralPullback_apply_eq_conjugate_apply_eigenvalues
    φ hφsymm _ hD).trans <|
      (ERealFunction.gammaZeroConjugate_apply φ hφ _).symm.trans <|
        (symmetricMatrixSpectralPullback_matrixToEuclidean_apply (φ∗[hφ]) _ hD).symm.trans <|
          (symmetricMatrixSpectralPullback_orthogonalDiagonal_apply (φ∗[hφ])
            (gammaZeroConjugate_coordinatePermutationInvariant φ hφ hφsymm) U d).trans
              (ERealFunction.gammaZeroConjugate_apply φ hφ d)
  have hFY := (ERealFunction.mem_subdifferential_iff_fenchel_young_eq_of_nonempty_effectiveDomain
    _ hφ.2.nonempty p d).1 hd
  calc
    _ = (φ p : EReal) + ERealFunction.conjugate φ.asEReal d := congrArg₂ (· + ·) hvalue hconj
    _ = ((⟪p, d⟫_ℝ : ℝ) : EReal) := hFY
    _ = _ := by
      refine congrArg (fun r : ℝ ↦ (r : EReal)) ?_
      simpa using hpair.symm

/-- Proposition 24.63 (3): for a symmetric `φ ∈ Γ₀(ℝ^N)` and real symmetric matrices `A` and
`B`, `B` is a subgradient of the spectral pullback at `A` exactly when the eigenvalue vector of
`B` is a subgradient of `φ` at the eigenvalue vector of `A` and one orthogonal matrix diagonalizes
both matrices with those canonical eigenvalue lists. -/
theorem mem_subdifferential_symmetricMatrixSpectralPullback_iff
    (hφ : φ ∈ Γ₀(EuclideanSpace ℝ (Fin N)))
    (hφsymm : CoordinatePermutationInvariant φ)
    (A B : Matrix (Fin N) (Fin N) ℝ) (hA : A.IsHermitian) (hB : B.IsHermitian) :
    matrixToEuclidean B ∈ (∂ (symmetricMatrixSpectralPullback φ)) (matrixToEuclidean A) ↔
      symmetricMatrixEigenvalues hB ∈ (∂ φ) (symmetricMatrixEigenvalues hA) ∧
        ∃ U : Matrix.orthogonalGroup (Fin N) ℝ,
          A = (U : Matrix (Fin N) (Fin N) ℝ) * Matrix.diagonal hA.eigenvalues *
                (U : Matrix (Fin N) (Fin N) ℝ)ᵀ ∧
            B = (U : Matrix (Fin N) (Fin N) ℝ) * Matrix.diagonal hB.eigenvalues *
                  (U : Matrix (Fin N) (Fin N) ℝ)ᵀ := by
  have hbound := eigenvalue_pairing_le_add_conjugate φ hφ A B hA hB
  have hdot := inner_symmetricMatrixEigenvalues hA hB
  have htrace := inner_matrixToEuclidean_eq_trace_mul hA B
  have htheobald := theobald_trace_le_eigenvalues_dotProduct hA hB
  rw [mem_subdifferential_spectralPullback_iff_contact φ hφ hφsymm A B hA hB,
    ← theobald_trace_eq_eigenvalues_dotProduct_iff hA hB,
    ERealFunction.mem_subdifferential_iff_fenchel_young_eq_of_nonempty_effectiveDomain
      _ hφ.2.nonempty (symmetricMatrixEigenvalues hA)]
  constructor
  · -- Contact squeezes the trace pairing between Theobald's and Young's inequalities.
    intro h
    rw [h, EReal.coe_le_coe_iff] at hbound
    have heq : Matrix.trace (A * B) = dotProduct hA.eigenvalues hB.eigenvalues :=
      le_antisymm htheobald (by rwa [← hdot, ← htrace])
    exact ⟨by rw [h, htrace, heq, ← hdot], heq⟩
  · rintro ⟨h, heq⟩
    rw [h, htrace, heq, ← hdot]

/-- Proposition 24.63 (4): for a symmetric `φ ∈ Γ₀(ℝ^N)` and a real symmetric matrix `A`, the
symmetric subgradients of the spectral pullback at `A`, transported back to matrices, are exactly
the orthogonal conjugates of diagonal matrices built from subgradients of `φ` at the eigenvalue
vector of `A`, using an orthogonal diagonalization of `A` itself. The restriction to symmetric
matrices is needed in the ambient model: the pullback is `⊤` off the symmetric locus, so adding a
skew-symmetric matrix to a subgradient gives another one. -/
theorem image_subdifferential_symmetricMatrixSpectralPullback_eq
    (hφ : φ ∈ Γ₀(EuclideanSpace ℝ (Fin N)))
    (hφsymm : CoordinatePermutationInvariant φ)
    (A : Matrix (Fin N) (Fin N) ℝ) (hA : A.IsHermitian) :
    euclideanToMatrix '' ((∂ (symmetricMatrixSpectralPullback φ)) (matrixToEuclidean A)) ∩
        {B : Matrix (Fin N) (Fin N) ℝ | B.IsHermitian} =
      {B : Matrix (Fin N) (Fin N) ℝ |
        ∃ U : Matrix.orthogonalGroup (Fin N) ℝ,
          ∃ y ∈ (∂ φ) (symmetricMatrixEigenvalues hA),
            A = (U : Matrix (Fin N) (Fin N) ℝ) * Matrix.diagonal hA.eigenvalues *
                  (U : Matrix (Fin N) (Fin N) ℝ)ᵀ ∧
              B = (U : Matrix (Fin N) (Fin N) ℝ) *
                    Matrix.diagonal ((EuclideanSpace.equiv (Fin N) ℝ) y) *
                    (U : Matrix (Fin N) (Fin N) ℝ)ᵀ} := by
  ext B
  constructor
  · rintro ⟨⟨b, hb, rfl⟩, hB⟩
    have hmem : matrixToEuclidean (euclideanToMatrix b) ∈
        (∂ (symmetricMatrixSpectralPullback φ)) (matrixToEuclidean A) := by
      rwa [matrixToEuclidean_euclideanToMatrix]
    obtain ⟨hsub, U, hAU, hBU⟩ :=
      (mem_subdifferential_symmetricMatrixSpectralPullback_iff φ hφ hφsymm A _ hA hB).1 hmem
    exact ⟨U, symmetricMatrixEigenvalues hB, hsub, hAU, hBU⟩
  · rintro ⟨U, y, hy, hAU, hBU⟩
    have hB : B.IsHermitian := by
      rw [hBU]
      exact orthogonalDiagonal_isHermitian U _
    refine ⟨⟨matrixToEuclidean B, ?_, euclideanToMatrix_matrixToEuclidean B⟩, hB⟩
    have hmem := orthogonalDiagonal_mem_subdifferential_spectralPullback φ hφ hφsymm U hy
    rw [equiv_symmetricMatrixEigenvalues, ← hBU, ← hAU] at hmem
    exact (mem_subdifferential_properSpectralPullback_iff φ hφ.2.nonempty hφsymm).1 hmem

/-- Helper for Proposition 24.63: the symmetric locus is a linear subspace. -/
private def symmetricSubspace (N : ℕ) : Submodule ℝ (SquareMatrixSpace N) where
  carrier := symmetricMatrixLocus N
  zero_mem' := by
    change (euclideanToMatrix (0 : SquareMatrixSpace N)).IsHermitian
    have h : euclideanToMatrix (0 : SquareMatrixSpace N) = 0 := by
      ext i j
      simp
    rw [h]
    exact Matrix.isHermitian_zero
  add_mem' := by
    intro a b ha hb
    change (euclideanToMatrix (a + b)).IsHermitian
    have h : euclideanToMatrix (a + b) = euclideanToMatrix a + euclideanToMatrix b := by
      ext i j
      simp
    rw [h]
    exact Matrix.IsHermitian.add ha hb
  smul_mem' := by
    intro c a ha
    change (euclideanToMatrix (c • a)).IsHermitian
    have h : euclideanToMatrix (c • a) = c • euclideanToMatrix a := by
      ext i j
      simp
    rw [h]
    exact Matrix.IsHermitian.smul ha (IsSelfAdjoint.all c)

/-- Helper for Proposition 24.63: restricting a function in `Γ₀(H)` to a subspace that meets its
domain gives a function in `Γ₀` of that subspace. -/
private theorem restrict_mem_gammaZero {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (K : Submodule ℝ H) {F : H → Set.Ioi (⊥ : EReal)} (hF : F ∈ Γ₀(H)) {x₀ : K}
    (hx₀ : (x₀ : H) ∈ ERealFunction.effectiveDomain F) : (fun x : K ↦ F x) ∈ Γ₀(K) := by
  rw [ERealFunction.mem_gammaZero_iff] at hF ⊢
  exact ⟨hF.1.comp continuous_subtype_val, ⟨x₀, hx₀⟩, subset_rfl,
    fun x hx y hy a ha0 ha1 ↦ hF.2.2.2 (x := (x : H)) hx (y := (y : H)) hy ha0 ha1⟩

/-- Helper for Proposition 24.63: a gradient of the restriction to a subspace is a gradient within
that subspace. -/
private theorem hasGradientWithinAt_of_hasGradientAt_restrict {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H] (K : Submodule ℝ H) [CompleteSpace K] {h : H → ℝ}
    {x g : K} (hgrad : HasGradientAt (fun y : K ↦ h y) g x) :
    HasGradientWithinAt h (g : H) (K : Set H) (x : H) := by
  rw [hasGradientWithinAt_iff_isLittleO, nhdsWithin_eq_map_subtype_coe x.2,
    Asymptotics.isLittleO_map]
  exact Asymptotics.isLittleO_norm_right.1 (hasGradientAt_iff_isLittleO.1 hgrad).norm_right

/-- Helper for Proposition 24.63: the gradient formula when the eigenvalue vector is interior to the
domain of `φ`. -/
private theorem hasGradientWithinAt_spectralPullback_of_mem_interior
    (hφ : φ ∈ Γ₀(EuclideanSpace ℝ (Fin N)))
    (hφsymm : CoordinatePermutationInvariant φ)
    (A : Matrix (Fin N) (Fin N) ℝ) (hA : A.IsHermitian)
    (hint : symmetricMatrixEigenvalues hA ∈ interior (ERealFunction.effectiveDomain φ))
    {g : EuclideanSpace ℝ (Fin N)}
    (hsingleton : (∂ φ) (symmetricMatrixEigenvalues hA) = {g})
    (U : Matrix.orthogonalGroup (Fin N) ℝ)
    (hU : A = (U : Matrix (Fin N) (Fin N) ℝ) * Matrix.diagonal hA.eigenvalues *
      (U : Matrix (Fin N) (Fin N) ℝ)ᵀ) :
    HasGradientWithinAt
      (fun x : SquareMatrixSpace N ↦ (symmetricMatrixSpectralPullback φ x).toReal)
      (matrixToEuclidean ((U : Matrix (Fin N) (Fin N) ℝ) *
        Matrix.diagonal ((EuclideanSpace.equiv (Fin N) ℝ) g) * (U : Matrix (Fin N) (Fin N) ℝ)ᵀ))
      (symmetricMatrixLocus N) (matrixToEuclidean A) := by
  have hF := properSymmetricMatrixSpectralPullback_mem_gammaZero φ hφ.2.nonempty hφsymm hφ
  have hG := orthogonalDiagonal_isHermitian U ((EuclideanSpace.equiv (Fin N) ℝ) g)
  -- The candidate `G` is a symmetric subgradient of the pullback at `A`.
  have hGsub : matrixToEuclidean ((U : Matrix (Fin N) (Fin N) ℝ) *
      Matrix.diagonal ((EuclideanSpace.equiv (Fin N) ℝ) g) * (U : Matrix (Fin N) (Fin N) ℝ)ᵀ) ∈
      (∂ (properSymmetricMatrixSpectralPullback φ hφ.2.nonempty hφsymm)) (matrixToEuclidean A) := by
    have h := orthogonalDiagonal_mem_subdifferential_spectralPullback φ hφ hφsymm U
      (p := symmetricMatrixEigenvalues hA) (d := g) (hsingleton ▸ Set.mem_singleton g)
    rwa [equiv_symmetricMatrixEigenvalues, ← hU] at h
  generalize (U : Matrix (Fin N) (Fin N) ℝ) *
    Matrix.diagonal ((EuclideanSpace.equiv (Fin N) ℝ) g) * (U : Matrix (Fin N) (Fin N) ℝ)ᵀ = G
      at hG hGsub ⊢
  -- Every symmetric subgradient has the norm of `g`.
  have hnorm : ∀ b ∈ (∂ (properSymmetricMatrixSpectralPullback φ hφ.2.nonempty hφsymm))
      (matrixToEuclidean A), (euclideanToMatrix b).IsHermitian → ‖b‖ = ‖g‖ := by
    intro b hb hbH
    have hmem : matrixToEuclidean (euclideanToMatrix b) ∈
        (∂ (symmetricMatrixSpectralPullback φ)) (matrixToEuclidean A) := by
      rw [matrixToEuclidean_euclideanToMatrix]
      exact (mem_subdifferential_properSpectralPullback_iff φ hφ.2.nonempty hφsymm).1 hb
    have heig := ((mem_subdifferential_symmetricMatrixSpectralPullback_iff φ hφ hφsymm A _ hA
      hbH).1 hmem).1
    rw [hsingleton, Set.mem_singleton_iff] at heig
    have h := norm_symmetricMatrixEigenvalues hbH
    rw [heig, matrixToEuclidean_euclideanToMatrix] at h
    exact h.symm
  -- Restrict the pullback to the subspace of symmetric matrices.
  have hAmem : matrixToEuclidean A ∈ symmetricSubspace N := by
    change (euclideanToMatrix (matrixToEuclidean A)).IsHermitian
    rwa [euclideanToMatrix_matrixToEuclidean]
  have hGmem : matrixToEuclidean G ∈ symmetricSubspace N := by
    change (euclideanToMatrix (matrixToEuclidean G)).IsHermitian
    rwa [euclideanToMatrix_matrixToEuclidean]
  have hdom : matrixToEuclidean A ∈ ERealFunction.effectiveDomain
      (properSymmetricMatrixSpectralPullback φ hφ.2.nonempty hφsymm) := by
    rw [ERealFunction.mem_effectiveDomain_iff, properSymmetricMatrixSpectralPullback_apply,
      symmetricMatrixSpectralPullback_matrixToEuclidean_apply φ A hA]
    exact ERealFunction.mem_effectiveDomain_iff.1 (interior_subset hint)
  have hf := restrict_mem_gammaZero (symmetricSubspace N) hF (x₀ := ⟨matrixToEuclidean A, hAmem⟩)
    hdom
  -- There the subdifferential at `A` is the singleton `{G}`.
  have hsub : (∂ (fun x : symmetricSubspace N ↦
      properSymmetricMatrixSpectralPullback φ hφ.2.nonempty hφsymm x))
        (⟨matrixToEuclidean A, hAmem⟩ : symmetricSubspace N) =
      {(⟨matrixToEuclidean G, hGmem⟩ : symmetricSubspace N)} := by
    ext b
    rw [Set.mem_singleton_iff]
    constructor
    · intro hb
      have hbF : (b : SquareMatrixSpace N) ∈
          (∂ (properSymmetricMatrixSpectralPullback φ hφ.2.nonempty hφsymm))
            (matrixToEuclidean A) := by
        rw [ERealFunction.mem_subdifferential_iff] at hb ⊢
        intro y
        by_cases hy : (euclideanToMatrix y).IsHermitian
        · exact hb ⟨y, hy⟩
        · have htop : (properSymmetricMatrixSpectralPullback φ hφ.2.nonempty hφsymm y : EReal) =
              ⊤ := symmetricMatrixSpectralPullback_apply_of_not_isHermitian φ hy
          change _ ≤ (properSymmetricMatrixSpectralPullback φ hφ.2.nonempty hφsymm y : EReal)
          rw [htop]
          exact le_top
      -- The midpoint of `b` and `G` is again a symmetric subgradient, so its norm is `‖g‖` too.
      have hmid := ERealFunction.convex_subdifferential
        (properSymmetricMatrixSpectralPullback φ hφ.2.nonempty hφsymm) (matrixToEuclidean A)
        hbF hGsub (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)
      have hmidmem : (1 / 2 : ℝ) • (b : SquareMatrixSpace N) + (1 / 2 : ℝ) • matrixToEuclidean G ∈
          symmetricSubspace N :=
        (symmetricSubspace N).add_mem ((symmetricSubspace N).smul_mem _ b.2)
          ((symmetricSubspace N).smul_mem _ hGmem)
      have h1 := hnorm _ hbF b.2
      have h2 := hnorm _ hGsub hGmem
      have h3 := hnorm _ hmid hmidmem
      rw [← smul_add, norm_smul, Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2)] at h3
      have hpar := parallelogram_law_with_norm ℝ (b : SquareMatrixSpace N) (matrixToEuclidean G)
      have h4 : ‖(b : SquareMatrixSpace N) + matrixToEuclidean G‖ = 2 * ‖g‖ := by linarith
      rw [h1, h2, h4] at hpar
      have h5 : ‖(b : SquareMatrixSpace N) - matrixToEuclidean G‖ = 0 := by nlinarith
      exact Subtype.ext (sub_eq_zero.1 (norm_eq_zero.1 h5))
    · rintro rfl
      rw [ERealFunction.mem_subdifferential_iff] at hGsub ⊢
      exact fun y ↦ hGsub y
  have hgrad :=
    ((ERealFunction.subdifferential_eq_singleton_iff_hasGradientAt_of_mem_gammaZero hf _).1 hsub).2
  exact hasGradientWithinAt_of_hasGradientAt_restrict (symmetricSubspace N)
    (h := fun x ↦ (symmetricMatrixSpectralPullback φ x).toReal) hgrad

/-- Helper for Proposition 24.63: if the gradient of `φ` at the eigenvalue vector is `0`, then the
spectral pullback has gradient `0` within the symmetric matrices, because the ordered eigenvalue map
is `1`-Lipschitz. -/
private theorem hasGradientWithinAt_spectralPullback_zero
    (A : Matrix (Fin N) (Fin N) ℝ) (hA : A.IsHermitian)
    (hgrad : HasGradientAt (fun x : EuclideanSpace ℝ (Fin N) ↦ (φ x : EReal).toReal) 0
      (symmetricMatrixEigenvalues hA)) :
    HasGradientWithinAt
      (fun x : SquareMatrixSpace N ↦ (symmetricMatrixSpectralPullback φ x).toReal) 0
      (symmetricMatrixLocus N) (matrixToEuclidean A) := by
  classical
  obtain ⟨Λ, hΛ⟩ : ∃ Λ : SquareMatrixSpace N → EuclideanSpace ℝ (Fin N), ∀ x, Λ x =
      if h : (euclideanToMatrix x).IsHermitian then symmetricMatrixEigenvalues h
      else symmetricMatrixEigenvalues hA := ⟨_, fun _ ↦ rfl⟩
  have hbound : ∀ x, ‖Λ x - symmetricMatrixEigenvalues hA‖ ≤ ‖x - matrixToEuclidean A‖ := by
    intro x
    rw [hΛ]
    split_ifs with h
    · have hle := norm_symmetricMatrixEigenvalues_sub_le h hA
      rwa [matrixToEuclidean_euclideanToMatrix] at hle
    · rw [sub_self, norm_zero]
      exact norm_nonneg _
  have htendsto : Filter.Tendsto Λ
      (nhdsWithin (matrixToEuclidean A) (symmetricMatrixLocus N))
      (nhds (symmetricMatrixEigenvalues hA)) := by
    refine tendsto_iff_norm_sub_tendsto_zero.2 (squeeze_zero (fun _ ↦ norm_nonneg _) hbound ?_)
    exact (tendsto_iff_norm_sub_tendsto_zero.1 Filter.tendsto_id).mono_left nhdsWithin_le_nhds
  -- Compose the first-order expansion of `φ` with the eigenvalue map.
  rw [hasGradientWithinAt_iff_isLittleO]
  have hcomp := ((hasGradientAt_iff_isLittleO.1 hgrad).comp_tendsto htendsto).trans_isBigO
    (Asymptotics.IsBigO.of_bound 1 (Filter.Eventually.of_forall fun x ↦ by
      rw [one_mul]
      exact hbound x) : (fun x ↦ Λ x - symmetricMatrixEigenvalues hA) =O[_]
        fun x ↦ x - matrixToEuclidean A)
  refine hcomp.congr' ?_ Filter.EventuallyEq.rfl
  filter_upwards [self_mem_nhdsWithin] with x hx
  have hx' : (euclideanToMatrix x).IsHermitian := hx
  simp only [Function.comp_apply, inner_zero_left, sub_zero]
  rw [hΛ, dif_pos hx', symmetricMatrixSpectralPullback_apply_of_isHermitian φ hx',
    symmetricMatrixSpectralPullback_matrixToEuclidean_apply φ A hA]

/-- Companion to Proposition 24.63 (5): every orthogonal diagonalization of a symmetric matrix
realizes the gradient of the spectral pullback within the symmetric matrices by conjugating the
diagonal matrix of coordinate gradients of `φ`. -/
theorem hasGradientWithinAt_symmetricMatrixSpectralPullback
    (hφ : φ ∈ Γ₀(EuclideanSpace ℝ (Fin N)))
    (hφsymm : CoordinatePermutationInvariant φ)
    (A : Matrix (Fin N) (Fin N) ℝ) (hA : A.IsHermitian)
    (hφdiff : DifferentiableAt ℝ
      (fun x : EuclideanSpace ℝ (Fin N) ↦ (φ x : EReal).toReal)
      (symmetricMatrixEigenvalues hA))
    (U : Matrix.orthogonalGroup (Fin N) ℝ)
    (hU : A = (U : Matrix (Fin N) (Fin N) ℝ) * Matrix.diagonal hA.eigenvalues *
      (U : Matrix (Fin N) (Fin N) ℝ)ᵀ) :
    HasGradientWithinAt
      (fun x : SquareMatrixSpace N ↦ (symmetricMatrixSpectralPullback φ x).toReal)
      (matrixToEuclidean
        ((U : Matrix (Fin N) (Fin N) ℝ) *
            Matrix.diagonal
              ((EuclideanSpace.equiv (Fin N) ℝ)
                (∇ (fun x : EuclideanSpace ℝ (Fin N) ↦ (φ x : EReal).toReal)
                  (symmetricMatrixEigenvalues hA))) *
            (U : Matrix (Fin N) (Fin N) ℝ)ᵀ))
      (symmetricMatrixLocus N) (matrixToEuclidean A) := by
  by_cases hint : symmetricMatrixEigenvalues hA ∈ interior (ERealFunction.effectiveDomain φ)
  · exact hasGradientWithinAt_spectralPullback_of_mem_interior φ hφ hφsymm A hA hint
      ((ERealFunction.subdifferential_eq_singleton_iff_hasGradientAt_of_mem_gammaZero hφ _).2
        ⟨hint, hφdiff.hasGradientAt⟩) U hU
  · -- Away from the interior of the domain the gradient vanishes.
    have hzero := ERealFunction.gradient_toReal_eq_zero_of_not_mem_interior_effectiveDomain hφ hint
      hφdiff
    have hgrad := hφdiff.hasGradientAt
    rw [hzero] at hgrad ⊢
    have hmatrix : matrixToEuclidean ((U : Matrix (Fin N) (Fin N) ℝ) *
        Matrix.diagonal ((EuclideanSpace.equiv (Fin N) ℝ) 0) *
          (U : Matrix (Fin N) (Fin N) ℝ)ᵀ) = 0 := by
      ext p
      simp
    rw [hmatrix]
    exact hasGradientWithinAt_spectralPullback_zero φ A hA hgrad

/-- Proposition 24.63 (5): for a symmetric `φ ∈ Γ₀(ℝ^N)` and a real symmetric matrix `A`, the
spectral pullback is differentiable at `A` within the symmetric matrices exactly when `φ` is
differentiable at the eigenvalue vector of `A`; in that case, every orthogonal diagonalization of
`A` yields the source gradient formula `(24.124)`. Differentiability is taken within the symmetric
matrices because the finite representative of the pullback is `0` off that locus. -/
theorem differentiableWithinAt_symmetricMatrixSpectralPullback_iff_and_hasGradientWithinAt
    (hφ : φ ∈ Γ₀(EuclideanSpace ℝ (Fin N)))
    (hφsymm : CoordinatePermutationInvariant φ)
    (A : Matrix (Fin N) (Fin N) ℝ) (hA : A.IsHermitian) :
    (DifferentiableWithinAt ℝ
        (fun x : SquareMatrixSpace N ↦ (symmetricMatrixSpectralPullback φ x).toReal)
        (symmetricMatrixLocus N) (matrixToEuclidean A) ↔
      DifferentiableAt ℝ
        (fun x : EuclideanSpace ℝ (Fin N) ↦ (φ x : EReal).toReal)
        (symmetricMatrixEigenvalues hA)) ∧
      (DifferentiableAt ℝ
          (fun x : EuclideanSpace ℝ (Fin N) ↦ (φ x : EReal).toReal)
          (symmetricMatrixEigenvalues hA) →
        ∀ U : Matrix.orthogonalGroup (Fin N) ℝ,
          A = (U : Matrix (Fin N) (Fin N) ℝ) * Matrix.diagonal hA.eigenvalues *
                (U : Matrix (Fin N) (Fin N) ℝ)ᵀ →
            HasGradientWithinAt
              (fun x : SquareMatrixSpace N ↦ (symmetricMatrixSpectralPullback φ x).toReal)
              (matrixToEuclidean
                ((U : Matrix (Fin N) (Fin N) ℝ) *
                    Matrix.diagonal
                      ((EuclideanSpace.equiv (Fin N) ℝ)
                        (∇ (fun x : EuclideanSpace ℝ (Fin N) ↦ (φ x : EReal).toReal)
                          (symmetricMatrixEigenvalues hA))) *
                    (U : Matrix (Fin N) (Fin N) ℝ)ᵀ))
              (symmetricMatrixLocus N) (matrixToEuclidean A)) := by
  refine ⟨⟨fun hdiff ↦ ?_, fun hdiff ↦ ?_⟩,
    hasGradientWithinAt_symmetricMatrixSpectralPullback φ hφ hφsymm A hA⟩
  · -- Compose with the linear map `y ↦ U (Diag y) Uᵀ` into the symmetric matrices.
    obtain ⟨U, hU⟩ := exists_orthogonal_diagonalization hA
    let L : EuclideanSpace ℝ (Fin N) →ₗ[ℝ] SquareMatrixSpace N :=
      { toFun := fun y ↦ matrixToEuclidean ((U : Matrix (Fin N) (Fin N) ℝ) *
          Matrix.diagonal ((EuclideanSpace.equiv (Fin N) ℝ) y) * (U : Matrix (Fin N) (Fin N) ℝ)ᵀ)
        map_add' := fun y z ↦ by
          have h : Matrix.diagonal ((EuclideanSpace.equiv (Fin N) ℝ) (y + z)) =
              Matrix.diagonal ((EuclideanSpace.equiv (Fin N) ℝ) y) +
                Matrix.diagonal ((EuclideanSpace.equiv (Fin N) ℝ) z) := by
            rw [Matrix.diagonal_add]
            rfl
          rw [h, Matrix.mul_add, Matrix.add_mul]
          ext p
          simp
        map_smul' := fun c y ↦ by
          have h : Matrix.diagonal ((EuclideanSpace.equiv (Fin N) ℝ) (c • y)) =
              c • Matrix.diagonal ((EuclideanSpace.equiv (Fin N) ℝ) y) := by
            rw [← Matrix.diagonal_smul]
            rfl
          rw [h, Matrix.mul_smul, Matrix.smul_mul]
          ext p
          simp }
    have hLA : L (symmetricMatrixEigenvalues hA) = matrixToEuclidean A :=
      (congrArg matrixToEuclidean hU).symm
    have hLmem : ∀ y, L y ∈ symmetricMatrixLocus N := fun y ↦ by
      change (euclideanToMatrix (matrixToEuclidean _)).IsHermitian
      rw [euclideanToMatrix_matrixToEuclidean]
      exact orthogonalDiagonal_isHermitian U _
    have hcomp : DifferentiableWithinAt ℝ
        ((fun x : SquareMatrixSpace N ↦ (symmetricMatrixSpectralPullback φ x).toReal) ∘ L)
        Set.univ (symmetricMatrixEigenvalues hA) :=
      DifferentiableWithinAt.comp (symmetricMatrixEigenvalues hA) (t := symmetricMatrixLocus N)
        (by rwa [hLA]) L.toContinuousLinearMap.differentiableAt.differentiableWithinAt
        fun y _ ↦ hLmem y
    refine (differentiableWithinAt_univ.1 hcomp).congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun y ↦ ?_)
    exact congrArg EReal.toReal
      (symmetricMatrixSpectralPullback_orthogonalDiagonal_apply φ hφsymm U y).symm
  · obtain ⟨U, hU⟩ := exists_orthogonal_diagonalization hA
    exact (hasGradientWithinAt_symmetricMatrixSpectralPullback φ hφ hφsymm A hA hdiff U
      hU).hasFDerivWithinAt.differentiableWithinAt

/-- Companion to Proposition 24.63 (5): differentiability of the spectral pullback at a symmetric
matrix, within the symmetric matrices, is equivalent to differentiability of `φ` at the
corresponding eigenvalue vector. -/
theorem differentiableWithinAt_symmetricMatrixSpectralPullback_iff
    (hφ : φ ∈ Γ₀(EuclideanSpace ℝ (Fin N)))
    (hφsymm : CoordinatePermutationInvariant φ)
    (A : Matrix (Fin N) (Fin N) ℝ) (hA : A.IsHermitian) :
    DifferentiableWithinAt ℝ
      (fun x : SquareMatrixSpace N ↦ (symmetricMatrixSpectralPullback φ x).toReal)
      (symmetricMatrixLocus N) (matrixToEuclidean A) ↔
      DifferentiableAt ℝ
        (fun x : EuclideanSpace ℝ (Fin N) ↦ (φ x : EReal).toReal)
        (symmetricMatrixEigenvalues hA) :=
  (differentiableWithinAt_symmetricMatrixSpectralPullback_iff_and_hasGradientWithinAt φ hφ hφsymm A
    hA).1

end
