/-
Authors: Chenyi Li, Wanli Ma, Zichen Wang
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: optpku/ReasBook@f9674e6420188b5921fdbff7917aaf0e10cfa8a0:ReasBook/Books/OptimizationTheoryAndMethods_SunYuan_2006/README.md (Contributors).
-/

import Mathlib.Analysis.Matrix.PosDef
import Mathlib.Analysis.Matrix.Order
import Mathlib.Analysis.Polynomial.Order
import Mathlib.Algebra.Order.Star.Real
import Mathlib.Data.Fin.Tuple.Sort
import Mathlib.Data.Fin.SuccPred
import Mathlib.LinearAlgebra.Eigenspace.Zero
import Mathlib.LinearAlgebra.QuadraticForm.Signature
import ReasLib.Analysis.Matrix.RankOneUpdate

open Matrix
open scoped MatrixOrder

-- Semantic recall: `Matrix.IsHermitian.eigenvalues₀` is mathlib's ordered Hermitian eigenvalue API.

namespace Matrix.IsHermitian

#check @_root_.Matrix.IsHermitian.add_smul_vecMulVec_self

end Matrix.IsHermitian

section

/-- Helper for Chapter01 Theorem 1.2.17: unitary conjugation transports a real rank-one self-update
by applying the same basis change to the update vector. -/
private theorem conjStarAlgAut_rankOneSelfUpdate
    {n : Type*} [Fintype n] [DecidableEq n] (Q : Matrix.unitaryGroup n ℝ) (σ : ℝ)
    (u : n → ℝ) :
    (star (Q : Matrix n n ℝ)) * (σ • Matrix.vecMulVec u u) * Q =
      σ • Matrix.vecMulVec ((star (Q : Matrix n n ℝ)) *ᵥ u)
        ((star (Q : Matrix n n ℝ)) *ᵥ u) := by
  -- Rewrite the rank-one term by matrix multiplication, then identify the transported row vector
  -- with the same `mulVec`.
  have hRow :
      u ᵥ* (Q : Matrix n n ℝ) = (star (Q : Matrix n n ℝ)) *ᵥ u := by
    ext i
    simp_rw [Matrix.vecMul, Matrix.mulVec, dotProduct, Matrix.star_apply]
    refine Finset.sum_congr rfl ?_
    intro j hj
    rw [star_trivial, mul_comm]
  rw [Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_vecMulVec, Matrix.vecMulVec_mul, hRow]

/-- Helper for Chapter01 Theorem 1.2.17: conjugating the rank-one update by the eigenbasis of `A`
turns `A` into a diagonal matrix and transports the update vector accordingly. -/
private theorem eigenbasisRankOneUpdateModel
    {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ} (hA : A.IsHermitian) (σ : ℝ)
    (u : Fin n → ℝ) :
    (star (hA.eigenvectorUnitary : Matrix (Fin n) (Fin n) ℝ)) *
        (A + σ • Matrix.vecMulVec u u) *
        hA.eigenvectorUnitary =
      Matrix.diagonal hA.eigenvalues +
        σ •
          Matrix.vecMulVec
            ((star (hA.eigenvectorUnitary : Matrix (Fin n) (Fin n) ℝ)) *ᵥ u)
            ((star (hA.eigenvectorUnitary : Matrix (Fin n) (Fin n) ℝ)) *ᵥ u) := by
  -- The spectral theorem handles `A`, and the update term follows from the previous transport
  -- lemma.
  have hDiag :
      (star (hA.eigenvectorUnitary : Matrix (Fin n) (Fin n) ℝ)) * A *
          hA.eigenvectorUnitary =
        Matrix.diagonal hA.eigenvalues := by
    simpa [Unitary.conjStarAlgAut_apply] using hA.conjStarAlgAut_star_eigenvectorUnitary
  have hUpdate :
      (star (hA.eigenvectorUnitary : Matrix (Fin n) (Fin n) ℝ)) *
            (σ • Matrix.vecMulVec u u) *
            hA.eigenvectorUnitary =
        σ •
          Matrix.vecMulVec
            ((star (hA.eigenvectorUnitary : Matrix (Fin n) (Fin n) ℝ)) *ᵥ u)
            ((star (hA.eigenvectorUnitary : Matrix (Fin n) (Fin n) ℝ)) *ᵥ u) := by
    simpa using conjStarAlgAut_rankOneSelfUpdate hA.eigenvectorUnitary σ u
  rw [Matrix.mul_add, Matrix.add_mul]
  rw [hDiag, hUpdate]

/-- Helper for Chapter01 Theorem 1.2.17: the eigenbasis transport preserves the characteristic
polynomial of the rank-one update, so the original matrix and the diagonal model have the same
ordered spectrum. -/
private theorem explicitStarUnitaryConjCharpoly
    {n : Type*} [Fintype n] [DecidableEq n] (Q : Matrix.unitaryGroup n ℝ)
    (M : Matrix n n ℝ) :
    ((star (Q : Matrix n n ℝ)) * M * Q).charpoly = M.charpoly := by
  -- Cycle the unitary factor to the front, then cancel the identity `Q * star Q = 1`.
  rw [Matrix.charpoly_mul_comm, ← mul_assoc, ← Unitary.coe_star, Unitary.coe_mul_star_self,
    one_mul]

/-- Helper for Chapter01 Theorem 1.2.17: the explicit eigenbasis model has the same characteristic
polynomial as the original rank-one update. -/
private theorem eigenbasisRankOneUpdateCharpoly
    {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ} (hA : A.IsHermitian) (σ : ℝ)
    (u : Fin n → ℝ) :
    (A + σ • Matrix.vecMulVec u u).charpoly =
      (Matrix.diagonal hA.eigenvalues +
          σ •
            Matrix.vecMulVec
              ((star (hA.eigenvectorUnitary : Matrix (Fin n) (Fin n) ℝ)) *ᵥ u)
              ((star (hA.eigenvectorUnitary : Matrix (Fin n) (Fin n) ℝ)) *ᵥ u)).charpoly := by
  -- Transport the characteristic polynomial across the explicit unitary conjugation first.
  calc
    (A + σ • Matrix.vecMulVec u u).charpoly =
        ((star (hA.eigenvectorUnitary : Matrix (Fin n) (Fin n) ℝ)) *
          (A + σ • Matrix.vecMulVec u u) * hA.eigenvectorUnitary).charpoly := by
      symm
      exact explicitStarUnitaryConjCharpoly hA.eigenvectorUnitary (A + σ • Matrix.vecMulVec u u)
    _ =
        (Matrix.diagonal hA.eigenvalues +
          σ •
            Matrix.vecMulVec
              ((star (hA.eigenvectorUnitary : Matrix (Fin n) (Fin n) ℝ)) *ᵥ u)
              ((star (hA.eigenvectorUnitary : Matrix (Fin n) (Fin n) ℝ)) *ᵥ u)).charpoly := by
      -- Then rewrite the conjugated matrix into the diagonal-plus-rank-one model.
      rw [eigenbasisRankOneUpdateModel (hA := hA) (σ := σ) (u := u)]

/-- Helper for Chapter01 Theorem 1.2.17: reindexing a diagonal-plus-rank-one model permutes both
the diagonal data and the update vector in the expected way. -/
private theorem reindexDiagonalAddSmulVecMulVec
    {m l : Type*} [DecidableEq m] [DecidableEq l] (e : m ≃ l) (d : m → ℝ) (v : l → ℝ)
    (σ : ℝ) :
    Matrix.reindex e e (Matrix.diagonal d + σ • Matrix.vecMulVec (v ∘ e) (v ∘ e)) =
      Matrix.diagonal (d ∘ e.symm) + σ • Matrix.vecMulVec v v := by
  -- Reindexing composes both the diagonal entries and the rank-one vector with the same
  -- permutation.
  ext i j
  by_cases hij : i = j
  · subst hij
    simp [Matrix.reindex_apply, Matrix.vecMulVec_apply]
  · simp [Matrix.reindex_apply, Matrix.vecMulVec_apply, hij]

/-- Helper for Chapter01 Theorem 1.2.17: after reindexing by the hidden cardinality equivalence,
the eigenbasis diagonal model is written directly in ordered `eigenvalues₀` coordinates. -/
private theorem orderedEigenbasisRankOneUpdateCharpoly
    {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ} (hA : A.IsHermitian) (σ : ℝ)
    (u : Fin n → ℝ) :
    let e : Fin (Fintype.card (Fin n)) ≃ Fin n :=
      Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card (Fin n)))
    let v := (star (hA.eigenvectorUnitary : Matrix (Fin n) (Fin n) ℝ)) *ᵥ u
    let w : Fin (Fintype.card (Fin n)) → ℝ := v ∘ e
    (A + σ • Matrix.vecMulVec u u).charpoly =
      (Matrix.diagonal hA.eigenvalues₀ + σ • Matrix.vecMulVec w w).charpoly := by
  let e : Fin (Fintype.card (Fin n)) ≃ Fin n :=
    Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card (Fin n)))
  let v := (star (hA.eigenvectorUnitary : Matrix (Fin n) (Fin n) ℝ)) *ᵥ u
  let w : Fin (Fintype.card (Fin n)) → ℝ := v ∘ e
  have hPublic :
      (A + σ • Matrix.vecMulVec u u).charpoly =
        (Matrix.diagonal hA.eigenvalues + σ • Matrix.vecMulVec v v).charpoly :=
    eigenbasisRankOneUpdateCharpoly (hA := hA) (σ := σ) (u := u)
  have hDiag :
      Matrix.diagonal (hA.eigenvalues₀ ∘ e.symm) = Matrix.diagonal hA.eigenvalues := by
    -- This isolates the hidden `Fintype.equivOfCardEq` indexing used by `eigenvalues`.
    ext i j
    by_cases hij : i = j
    · subst hij
      simp [Matrix.IsHermitian.eigenvalues, e]
    · simp [hij]
  have hReindex :
      Matrix.diagonal hA.eigenvalues + σ • Matrix.vecMulVec v v =
        Matrix.reindex e e (Matrix.diagonal hA.eigenvalues₀ + σ • Matrix.vecMulVec w w) := by
    -- Reindex the ordered model, then rewrite the diagonal entries to the public `eigenvalues`
    -- spelling once.
    symm
    calc
      Matrix.reindex e e (Matrix.diagonal hA.eigenvalues₀ + σ • Matrix.vecMulVec w w) =
          Matrix.diagonal (hA.eigenvalues₀ ∘ e.symm) + σ • Matrix.vecMulVec v v := by
        simpa [w] using
          reindexDiagonalAddSmulVecMulVec (e := e) (d := hA.eigenvalues₀) (v := v) (σ := σ)
      _ = Matrix.diagonal hA.eigenvalues + σ • Matrix.vecMulVec v v := by
        rw [hDiag]
  calc
    (A + σ • Matrix.vecMulVec u u).charpoly =
        (Matrix.diagonal hA.eigenvalues + σ • Matrix.vecMulVec v v).charpoly := hPublic
    _ =
        (Matrix.reindex e e
          (Matrix.diagonal hA.eigenvalues₀ + σ • Matrix.vecMulVec w w)).charpoly := by
      rw [hReindex]
    _ =
        (Matrix.diagonal hA.eigenvalues₀ + σ • Matrix.vecMulVec w w).charpoly := by
      rw [Matrix.charpoly_reindex]

/-- Helper for Chapter01 Theorem 1.2.17: real Hermitian matrices with the same characteristic
polynomial have the same ordered eigenvalue list. -/
private theorem orderedEigenvalues₀_list_eq_of_charpoly_eq
    {m k : Type*} [Fintype m] [Fintype k] [DecidableEq m] [DecidableEq k]
    {B : Matrix m m ℝ} {C : Matrix k k ℝ}
    (hB : B.IsHermitian) (hC : C.IsHermitian) (hChar : B.charpoly = C.charpoly) :
    List.ofFn hB.eigenvalues₀ = List.ofFn hC.eigenvalues₀ := by
  -- Compare the sorted real roots of the shared characteristic polynomial.
  rw [← hB.sort_roots_charpoly_eq_eigenvalues₀,
    ← hC.sort_roots_charpoly_eq_eigenvalues₀, hChar]

/-- Helper for Chapter01 Theorem 1.2.17: on a fixed finite index type, a characteristic-polynomial
identity gives pointwise equality of the ordered `eigenvalues₀`. -/
private theorem orderedEigenvalues₀_eq_of_charpoly_eq_at
    {m k : Type*} [Fintype m] [Fintype k] [DecidableEq m] [DecidableEq k]
    {B : Matrix m m ℝ} {C : Matrix k k ℝ}
    (hB : B.IsHermitian) (hC : C.IsHermitian) (hChar : B.charpoly = C.charpoly)
    (i : Fin (Fintype.card m)) :
    ∃ hcard : Fintype.card m = Fintype.card k,
      hB.eigenvalues₀ i = hC.eigenvalues₀ (Fin.cast hcard i) := by
  -- Extract the pointwise statement from the already-proved equality of sorted eigenvalue lists.
  let hSigma :
      (⟨Fintype.card m, hB.eigenvalues₀⟩ : Σ ii, Fin ii → ℝ) =
        ⟨Fintype.card k, hC.eigenvalues₀⟩ := by
    rw [← List.ofFn_inj']
    exact orderedEigenvalues₀_list_eq_of_charpoly_eq (hB := hB) (hC := hC) hChar
  obtain ⟨hcard, hfun⟩ := Fin.sigma_eq_iff_eq_comp_cast.mp hSigma
  refine ⟨hcard, ?_⟩
  simpa [Function.comp] using congrFun hfun i

/-- Helper for Chapter01 Theorem 1.2.17: the ordered diagonal-plus-rank-one model is Hermitian. -/
private theorem diagonalAddSmulVecMulVec_isHermitian
    {m : Type*} [Fintype m] [DecidableEq m] (d : m → ℝ) (σ : ℝ) (w : m → ℝ) :
    (Matrix.diagonal d + σ • Matrix.vecMulVec w w).IsHermitian := by
  -- The diagonal part is Hermitian, and the rank-one self-update preserves Hermitianity.
  simpa using (Matrix.isHermitian_diagonal (v := d)).add_smul_vecMulVec_self σ w

/-- Helper for Chapter01 Theorem 1.2.17: for an antitone diagonal matrix, the ordered Hermitian
eigenvalues are exactly the diagonal entries. -/
private theorem diagonalEigenvalues₀_eq_at
    {m : ℕ} {d : Fin m → ℝ} (hd : Antitone d) (i : Fin m) :
    (Matrix.isHermitian_diagonal (v := d)).eigenvalues₀ (Fin.cast (Fintype.card_fin m).symm i) =
      d i := by
  let hDiag : (Matrix.diagonal d).IsHermitian := Matrix.isHermitian_diagonal (v := d)
  have hList : List.ofFn hDiag.eigenvalues₀ = List.ofFn d := by
    -- Compare the sorted real roots of the diagonal characteristic polynomial with the already
    -- sorted diagonal data.
    rw [← hDiag.sort_roots_charpoly_eq_eigenvalues₀]
    rw [Matrix.charpoly_diagonal, Polynomial.roots_prod]
    · simpa [Fin.univ_val_map, Multiset.map_coe, List.map_ofFn, Function.comp_def,
        RCLike.ofReal_re, Multiset.coe_sort] using
        (List.mergeSort_eq_self
          (r := (· ≥ ·)) (l := List.ofFn d) <|
          by simpa using hd.sortedGE_ofFn.pairwise)
    · simp [Finset.prod_ne_zero_iff, Polynomial.X_sub_C_ne_zero]
  have hSigma :
      (⟨Fintype.card (Fin m), hDiag.eigenvalues₀⟩ : Σ ii, Fin ii → ℝ) = ⟨m, d⟩ := by
    rw [← List.ofFn_inj']
    simpa [Fintype.card_fin] using hList
  obtain ⟨hcard, hfun⟩ := Fin.sigma_eq_iff_eq_comp_cast.mp hSigma
  -- Evaluate the extracted pointwise equality at the canonical `Fin.cast` index.
  simpa using congrFun hfun (Fin.cast (Fintype.card_fin m).symm i)

/-- Helper for Chapter01 Theorem 1.2.17: evaluating the diagonal-plus-rank-one characteristic
polynomial at one of the diagonal entries rewrites the problem to the exact endpoint determinant
for the reduced diagonal model. -/
private theorem eval_charpoly_diagonalAddSmulVecMulVec_atDiagonal
    {m : Type*} [Fintype m] [DecidableEq m] (d : m → ℝ) (w : m → ℝ) (σ : ℝ) (j : m) :
    Polynomial.eval (d j) (Matrix.diagonal d + σ • Matrix.vecMulVec w w).charpoly =
      (Matrix.diagonal (fun i ↦ d j - d i) + Matrix.vecMulVec ((-σ) • w) w).det := by
  -- Rewrite the characteristic matrix at `d j` entrywise into the diagonal endpoint model.
  rw [Matrix.eval_charpoly]
  refine congrArg Matrix.det ?_
  ext i k
  by_cases hik : i = k
  · subst hik
    simp [Matrix.scalar_apply, Matrix.vecMulVec_apply, sub_eq_add_neg]
    ring
  · simp [Matrix.scalar_apply, Matrix.vecMulVec_apply, hik, sub_eq_add_neg]

/-- Helper for Chapter01 Theorem 1.2.17: the diagonal endpoint matrix at one of its own diagonal
entries has zero determinant before the rank-one correction is added. -/
private theorem det_diagonal_endpoint_eq_zero
    {m : Type*} [Fintype m] [DecidableEq m] (d : m → ℝ) (j : m) :
    (Matrix.diagonal (fun i ↦ d j - d i)).det = 0 := by
  -- The diagonal product contains the vanishing `j`th factor `d j - d j`.
  rw [Matrix.det_diagonal]
  exact Finset.prod_eq_zero (Finset.mem_univ j) (by simp)

/-- Helper for Chapter01 Theorem 1.2.17: replacing one row of a diagonal matrix and expanding
along that row keeps only the matching diagonal cofactor. -/
private theorem det_updateRow_diagonal
    {m : ℕ} (a u : Fin (m + 1) → ℝ) (j : Fin (m + 1)) :
    ((Matrix.diagonal a).updateRow j u).det =
      u j * Finset.prod (Finset.univ.erase j) a := by
  let M : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ := (Matrix.diagonal a).updateRow j u
  -- Expand along the updated row; all cofactors except the `j`th one vanish because the
  -- remaining matrix keeps a zero row coming from the removed diagonal entry.
  rw [Matrix.det_succ_row M j]
  rw [Finset.sum_eq_single j]
  · have hSub :
        M.submatrix j.succAbove j.succAbove = Matrix.diagonal (fun i : Fin m ↦ a (j.succAbove i)) := by
      -- Removing the updated row and matching column restores the truncated diagonal matrix.
      ext i k
      by_cases hik : i = k
      · subst hik
        simp [M]
      · simp [M, hik]
    have hSign : (-1 : ℝ) ^ ((j : ℕ) + j) = 1 := by
      rcases neg_one_pow_eq_or ℝ (j : ℕ) with hneg | hneg
      · simp [pow_add, hneg]
      · simp [pow_add, hneg]
    have hMjj : M j j = u j := by simp [M]
    rw [hSign, one_mul, hMjj, hSub, Matrix.det_diagonal]
    -- Rewrite the truncated diagonal product back to the erased product over `Fin (m + 1)`.
    have hErase : Finset.univ.erase j = Finset.univ.map (Fin.succAboveEmb j) := by
      simpa [Fin.univ_succAbove] using
        congrArg (fun s : Finset (Fin (m + 1)) => s.erase j) (Fin.univ_succAbove m j)
    simp [hErase]
  · intro k hk hkj
    obtain ⟨r, hr⟩ := Fin.exists_succAbove_eq hkj
    have hZeroRow :
        ∀ c : Fin m,
          M.submatrix j.succAbove k.succAbove r c = 0 := by
      intro c
      -- The row indexed by the removed column has no surviving diagonal entry left.
      have hkcol : k ≠ k.succAbove c := Fin.ne_succAbove k c
      simp [Matrix.submatrix_apply, M, hkj, hkcol, hr]
    have hdetZero :
        (M.submatrix j.succAbove k.succAbove).det = 0 :=
      Matrix.det_eq_zero_of_row_eq_zero r hZeroRow
    simp [hdetZero]
  · intro hj
    simp at hj

/-- Helper for Chapter01 Theorem 1.2.17: the diagonal endpoint determinant of the reduced
diagonal-plus-rank-one model has the expected closed product form. -/
private theorem detDiagonalEndpoint_add_vecMulVec
    {m : ℕ} (d w : Fin (m + 1) → ℝ) (σ : ℝ) (j : Fin (m + 1)) :
    (Matrix.diagonal (fun i ↦ d j - d i) + Matrix.vecMulVec ((-σ) • w) w).det =
      -(σ * w j ^ 2) * Finset.prod (Finset.univ.erase j) (fun i ↦ d j - d i) := by
  let Δ : Fin (m + 1) → ℝ := fun i ↦ d j - d i
  let D : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ := Matrix.diagonal Δ
  let A : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ := D + Matrix.vecMulVec ((-σ) • w) w
  by_cases hwj : w j = 0
  · -- If the pivot coordinate vanishes, the endpoint matrix has a zero row.
    have hZeroRow : ∀ k, A j k = 0 := by
      intro k
      by_cases hjk : j = k
      · subst hjk
        simp [A, D, Δ, Matrix.vecMulVec_apply, hwj]
      · simp [A, D, Δ, Matrix.vecMulVec_apply, hjk, hwj]
    rw [Matrix.det_eq_zero_of_row_eq_zero j hZeroRow]
    simp [hwj]
  · let c : Fin (m + 1) → ℝ := fun i ↦ if i = j then 0 else w i / w j
    let B : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ := D.updateRow j (A j)
    have hRows :
        ∀ i k, A i k = B i k + c i * B j k := by
      intro i k
      by_cases hij : i = j
      · subst hij
        simp [B, c]
      · have hAj : A j k = (-σ * w j) * w k := by
          by_cases hjk : j = k
          · subst hjk
            simp [A, D, Δ, Matrix.vecMulVec_apply]
            ring
          · simp [A, D, Δ, Matrix.vecMulVec_apply, hjk]
            ring
        have hBi : B i k = D i k := by simp [B, hij]
        rw [hBi, show B j k = A j k by simp [B], hAj]
        simp [A, D, Δ, c, hij, Matrix.vecMulVec_apply]
        field_simp [hwj]
    have hDetRowReduce : A.det = B.det :=
      Matrix.det_eq_of_forall_row_eq_smul_add_const c j (by simp [c]) hRows
    have hUpdateRow :
        A j = (-σ * w j) • w := by
      ext k
      by_cases hjk : j = k
      · subst hjk
        simp [A, D, Δ, Matrix.vecMulVec_apply]
        ring
      · simp [A, D, Δ, Matrix.vecMulVec_apply, hjk]
        ring
    rw [hDetRowReduce]
    dsimp [B]
    rw [hUpdateRow, Matrix.det_updateRow_smul]
    -- Expand the remaining updated diagonal matrix along the distinguished row.
    rw [det_updateRow_diagonal (a := Δ) (u := w) (j := j)]
    ring

/-- Helper for Chapter01 Theorem 1.2.17: after flipping the strictly negative diagonal
differences, the endpoint product becomes nonnegative. -/
private theorem diagonalEndpointProductSignedNonneg
    {m : ℕ} (d : Fin (m + 1) → ℝ) (j : Fin (m + 1)) :
    0 ≤ Int.negOnePow ((Finset.univ.filter fun i => d j < d i).card) *
      ∏ i ∈ Finset.univ.erase j, (d j - d i) := by
  -- Flip exactly the factors with `d j < d i`; every adjusted factor is then nonnegative.
  have hAdjusted :
      0 ≤
        ∏ i ∈ Finset.univ.erase j,
          (if d j < d i then (-1 : ℝ) else 1) * (d j - d i) := by
    refine Finset.prod_nonneg ?_
    intro i hi
    split_ifs with hij
    · nlinarith
    · have hji : d i ≤ d j := le_of_not_gt hij
      nlinarith
  have hSign :
      ∏ i ∈ Finset.univ.erase j, (if d j < d i then (-1 : ℝ) else 1) =
        Int.negOnePow ((Finset.univ.filter fun i => d j < d i).card) := by
    have hFilter :
        (Finset.univ.erase j).filter (fun i => d j < d i) =
          Finset.univ.filter (fun i => d j < d i) := by
      -- The erased index `j` never contributes because `d j < d j` is false.
      ext i
      by_cases hij : i = j
      · subst hij
        simp
      · simp [hij]
    -- Collapse the sign product to `(-1)` raised to the number of strictly larger entries.
    rw [Finset.prod_ite, Finset.prod_const_one, mul_one, Finset.prod_const, hFilter,
      Int.cast_negOnePow_natCast]
  calc
    0 ≤
        ∏ i ∈ Finset.univ.erase j,
          (if d j < d i then (-1 : ℝ) else 1) * (d j - d i) := hAdjusted
    _ =
        (∏ i ∈ Finset.univ.erase j, (if d j < d i then (-1 : ℝ) else 1)) *
          ∏ i ∈ Finset.univ.erase j, (d j - d i) := by
        rw [Finset.prod_mul_distrib]
    _ =
        Int.negOnePow ((Finset.univ.filter fun i => d j < d i).card) *
          ∏ i ∈ Finset.univ.erase j, (d j - d i) := by
        rw [hSign]

/-- Helper for Chapter01 Theorem 1.2.17: evaluating the characteristic polynomial of the reduced
diagonal-plus-rank-one model at a diagonal endpoint has the parity sign predicted by the number of
strictly larger diagonal entries. -/
private theorem evalCharpoly_diagonalAddSmulVecMulVec_endpointSign
    {m : ℕ} (d w : Fin (m + 1) → ℝ) {σ : ℝ} (hσ : 0 < σ) (j : Fin (m + 1)) :
    0 ≤ Int.negOnePow ((Finset.univ.filter fun i => d j < d i).card + 1) *
      Polynomial.eval (d j) (Matrix.diagonal d + σ • Matrix.vecMulVec w w).charpoly := by
  -- Combine the explicit determinant formula with the signed-product normalization above.
  rw [eval_charpoly_diagonalAddSmulVecMulVec_atDiagonal, detDiagonalEndpoint_add_vecMulVec]
  let k : ℕ := (Finset.univ.filter fun i => d j < d i).card
  have hScale : 0 ≤ σ * w j ^ 2 := by
    positivity
  have hProduct := diagonalEndpointProductSignedNonneg (d := d) (j := j)
  have hNonneg :
      0 ≤ (σ * w j ^ 2) *
        (Int.negOnePow k *
          ∏ i ∈ Finset.univ.erase j, (d j - d i)) := by
    simpa [k] using mul_nonneg hScale hProduct
  have hRewrite :
      Int.negOnePow (k + 1) * (-(σ * w j ^ 2) * ∏ i ∈ Finset.univ.erase j, (d j - d i)) =
        (σ * w j ^ 2) * (Int.negOnePow k * ∏ i ∈ Finset.univ.erase j, (d j - d i)) := by
    -- Convert the `Int.negOnePow` terms to ordinary powers of `(-1)` and normalize the signs.
    rw [show ((Int.negOnePow (k + 1) : ℝ)) = (-1 : ℝ) ^ (k + 1) by
      simpa using (Int.cast_negOnePow_natCast ℝ (k + 1))]
    rw [show ((Int.negOnePow k : ℝ)) = (-1 : ℝ) ^ k by
      simpa using (Int.cast_negOnePow_natCast ℝ k)]
    rw [pow_succ]
    ring
  -- Rewrite the target sign into the same product-normalized form.
  have hTarget :
      0 ≤ Int.negOnePow (k + 1) * (-(σ * w j ^ 2) * ∏ i ∈ Finset.univ.erase j, (d j - d i)) := by
    rw [hRewrite]
    exact hNonneg
  simpa [k] using hTarget

/-- Helper for Chapter01 Theorem 1.2.17: for a real Hermitian matrix, multiplying the
characteristic polynomial at a threshold `t` by `(-1)` to the number of ordered eigenvalues above
`t` yields a nonnegative real. -/
private theorem negOnePowMulEval_charpoly_nonneg_of_thresholdCount
    {m : Type*} [Fintype m] [DecidableEq m] {M : Matrix m m ℝ} (hM : M.IsHermitian) (t : ℝ) :
    0 ≤ Int.negOnePow ((Finset.univ.filter fun k => t < hM.eigenvalues₀ k).card) *
      Polynomial.eval t M.charpoly := by
  have hAdjusted :
      0 ≤
        ∏ i,
          (if t < hM.eigenvalues₀ i then (-1 : ℝ) else 1) * (t - hM.eigenvalues₀ i) := by
    -- Flip exactly the negative factors coming from eigenvalues strictly above the threshold.
    refine Finset.prod_nonneg ?_
    intro i hi
    by_cases hti : t < hM.eigenvalues₀ i
    · simp [hti]
      linarith
    · have hle : hM.eigenvalues₀ i ≤ t := le_of_not_gt hti
      simp [hti]
      linarith
  have hSign :
      ∏ i, (if t < hM.eigenvalues₀ i then (-1 : ℝ) else 1) =
        Int.negOnePow ((Finset.univ.filter fun k => t < hM.eigenvalues₀ k).card) := by
    -- Count how many times the sign `-1` appears in the adjusted product.
    rw [Finset.prod_ite, Finset.prod_const_one, mul_one, Finset.prod_const]
    rw [← Int.cast_negOnePow_natCast ℝ ((Finset.univ.filter fun k => t < hM.eigenvalues₀ k).card)]
  have hEval :
      Polynomial.eval t M.charpoly =
        ∏ i, (t - hM.eigenvalues₀ i) := by
    -- Rewrite the characteristic polynomial as the product over the ordered real roots.
    rw [hM.splits_charpoly.eval_eq_prod_roots_of_monic M.charpoly_monic]
    rw [hM.roots_charpoly_eq_eigenvalues₀]
    simpa [Multiset.map_map, Function.comp_def] using
      (List.prod_ofFn (f := fun i : Fin (Fintype.card m) ↦ t - hM.eigenvalues₀ i))
  calc
    0 ≤ ∏ i,
        (if t < hM.eigenvalues₀ i then (-1 : ℝ) else 1) * (t - hM.eigenvalues₀ i) := hAdjusted
    _ =
        (∏ i, (if t < hM.eigenvalues₀ i then (-1 : ℝ) else 1)) *
          ∏ i, (t - hM.eigenvalues₀ i) := by
        rw [Finset.prod_mul_distrib]
    _ = Int.negOnePow ((Finset.univ.filter fun k => t < hM.eigenvalues₀ k).card) *
          ∏ i, (t - hM.eigenvalues₀ i) := by
        rw [hSign]
    _ = Int.negOnePow ((Finset.univ.filter fun k => t < hM.eigenvalues₀ k).card) *
          Polynomial.eval t M.charpoly := by
        rw [hEval]

/-- Helper for Chapter01 Theorem 1.2.17: for an antitone diagonal model, the reduced
characteristic polynomial has a root at or above the top diagonal entry. -/
private theorem diagonalRankOneUpdate_topRoot_ge_top
    {m : ℕ} {d w : Fin (m + 1) → ℝ} (hd : Antitone d) {σ : ℝ} (hσ : 0 < σ) :
    ∃ x ∈ Set.Ici (d 0),
      (Matrix.diagonal d + σ • Matrix.vecMulVec w w).charpoly.IsRoot x := by
  let M : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ :=
    Matrix.diagonal d + σ • Matrix.vecMulVec w w
  let p : Polynomial ℝ := M.charpoly
  have hCountTop : (Finset.univ.filter fun i => d 0 < d i).card = 0 := by
    apply Finset.card_eq_zero.mpr
    ext i
    simp [not_lt_of_ge (hd (Fin.zero_le i))]
  have hEvalNonpos : Polynomial.eval (d 0) p ≤ 0 := by
    -- The endpoint-sign computation at the top diagonal entry reduces to `-p(d₀) ≥ 0`.
    have hSign :=
      evalCharpoly_diagonalAddSmulVecMulVec_endpointSign (d := d) (w := w) hσ (j := 0)
    rw [hCountTop] at hSign
    simpa [p, Int.negOnePow] using hSign
  have hLeading : 0 ≤ p.leadingCoeff := by
    -- The characteristic polynomial is monic, so its leading coefficient is `1`.
    simpa [p, (M.charpoly_monic).leadingCoeff]
  by_contra hRoot
  have hNoRootAbove : ∀ y, p.IsRoot y → y < d 0 := by
    intro y hy
    by_contra hy'
    exact hRoot ⟨y, not_lt.mp hy', by simpa [p, M] using hy⟩
  have hEvalPos :
      0 < Polynomial.eval (d 0) p :=
    Polynomial.zero_lt_eval_of_roots_lt_of_leadingCoeff_nonneg
      (P := p) (x := d 0) hNoRootAbove hLeading
  linarith

/-- Helper for Chapter01 Theorem 1.2.17: counting ordered eigenvalues above a threshold can be
rewritten as a root count for the characteristic polynomial. -/
private theorem card_filter_gt_eigenvalues₀_eq_countP_roots
    {m : Type*} [Fintype m] [DecidableEq m] {M : Matrix m m ℝ} (hM : M.IsHermitian) (t : ℝ) :
    (Finset.univ.filter fun k => t < hM.eigenvalues₀ k).card =
      Multiset.countP (fun x : ℝ => t < x) (M.charpoly.roots.map RCLike.re) := by
  -- Transport the count through the canonical `roots_charpoly_eq_eigenvalues₀` description.
  unfold Finset.card
  rw [Finset.filter_val, hM.roots_charpoly_eq_eigenvalues₀, ← Multiset.map_map]
  simpa [Function.comp_def] using
    (Multiset.countP_map hM.eigenvalues₀ Finset.univ.val (fun x : ℝ => t < x)).symm

/-- Helper for Chapter01 Theorem 1.2.17: counting ordered eigenvalues at or above a threshold can
be rewritten as a root count for the characteristic polynomial. -/
private theorem card_filter_ge_eigenvalues₀_eq_countP_roots
    {m : Type*} [Fintype m] [DecidableEq m] {M : Matrix m m ℝ} (hM : M.IsHermitian) (t : ℝ) :
    (Finset.univ.filter fun k => t ≤ hM.eigenvalues₀ k).card =
      Multiset.countP (fun x : ℝ => t ≤ x) (M.charpoly.roots.map RCLike.re) := by
  -- This is the non-strict counterpart of the previous root-count transport.
  unfold Finset.card
  rw [Finset.filter_val, hM.roots_charpoly_eq_eigenvalues₀, ← Multiset.map_map]
  simpa [Function.comp_def] using
    (Multiset.countP_map hM.eigenvalues₀ Finset.univ.val (fun x : ℝ => t ≤ x)).symm

/-- Helper for Chapter01 Theorem 1.2.17: the largest ordered eigenvalue of a positive
diagonal-plus-rank-one update lies at or above the top diagonal entry. -/
private theorem diagonalRankOneUpdate_top_eigenvalue_ge_top
    {m : ℕ} {d w : Fin (m + 1) → ℝ} (hd : Antitone d) {σ : ℝ} (hσ : 0 < σ) :
    d 0 ≤ (diagonalAddSmulVecMulVec_isHermitian d σ w).eigenvalues₀ 0 := by
  let hM : (Matrix.diagonal d + σ • Matrix.vecMulVec w w).IsHermitian :=
    diagonalAddSmulVecMulVec_isHermitian d σ w
  obtain ⟨x, hxIci, hxroot⟩ := diagonalRankOneUpdate_topRoot_ge_top (d := d) (w := w) hd hσ
  have hxmemRoots :
      x ∈ (Matrix.diagonal d + σ • Matrix.vecMulVec w w).charpoly.roots := by
    -- Convert the root witness into multiset membership of the characteristic polynomial roots.
    rw [Polynomial.mem_roots
      ((Matrix.diagonal d + σ • Matrix.vecMulVec w w).charpoly_monic.ne_zero)]
    exact hxroot
  have hxcount :
      0 <
        Multiset.countP (fun y : ℝ => d 0 ≤ y)
          ((Matrix.diagonal d + σ • Matrix.vecMulVec w w).charpoly.roots.map RCLike.re) := by
    -- The root produced above contributes to the threshold count at `d 0`.
    exact Multiset.countP_pos_of_mem (by simpa using hxmemRoots) hxIci
  have hcard :
      0 < (Finset.univ.filter fun k => d 0 ≤ hM.eigenvalues₀ k).card := by
    -- Transport the root count back to the ordered Hermitian eigenvalues of the updated matrix.
    rw [card_filter_ge_eigenvalues₀_eq_countP_roots (hM := hM) (t := d 0)]
    exact hxcount
  -- The tuple-cardinality criterion turns the nonempty threshold set into the top-eigenvalue bound.
  exact
    (Tuple.lt_card_ge_iff_apply_ge_of_antitone
      (f := hM.eigenvalues₀) (a := d 0) (j := 0) hM.eigenvalues₀_antitone).mp hcard

/-- Helper for Chapter01 Theorem 1.2.17: the previous top-eigenvalue bound rewritten in the
`Fin k` spelling that appears after `eigenvalues₀` transport. -/
private theorem diagonalRankOneUpdate_top_eigenvalue_ge_top_cast
    {k : ℕ} (hk : 0 < k) {d w : Fin k → ℝ} (hd : Antitone d) {σ : ℝ} (hσ : 0 < σ) :
    d ⟨0, hk⟩ ≤
      (diagonalAddSmulVecMulVec_isHermitian d σ w).eigenvalues₀
        (Fin.cast (Fintype.card_fin k).symm ⟨0, hk⟩) := by
  cases k with
  | zero =>
      cases Nat.lt_irrefl 0 hk
  | succ m =>
      simpa using
        diagonalRankOneUpdate_top_eigenvalue_ge_top
          (d := d) (w := w) hd hσ

/-- Helper for Chapter01 Theorem 1.2.17: if a vector is supported on diagonal entries equal to `t`
and is orthogonal to `w`, then it is a `t`-eigenvector of the diagonal-plus-rank-one model. -/
private theorem diagonalRankOneUpdate_mem_eigenspace_of_eqBlock
    {m : ℕ} {d w : Fin (m + 1) → ℝ} {σ t : ℝ} {x : Fin (m + 1) → ℝ}
    (hdiag : ∀ i, x i ≠ 0 → d i = t) (horth : dotProduct w x = 0) :
    x ∈ Module.End.eigenspace ((Matrix.diagonal d + σ • Matrix.vecMulVec w w).toLin') t := by
  -- On this support-restricted vector, the diagonal part acts as multiplication by `t` and the
  -- rank-one correction vanishes because the update direction is orthogonal to `x`.
  rw [Module.End.mem_eigenspace_iff]
  ext i
  by_cases hxi : x i = 0
  · rw [Matrix.toLin'_apply, Matrix.add_mulVec, Matrix.smul_mulVec, Matrix.vecMulVec_mulVec, horth]
    simpa [Matrix.mulVec, dotProduct, Matrix.diagonal, hxi]
  · have hdi : d i = t := hdiag i hxi
    rw [Matrix.toLin'_apply, Matrix.add_mulVec, Matrix.smul_mulVec, Matrix.vecMulVec_mulVec, horth]
    simpa [Matrix.mulVec, dotProduct, Matrix.diagonal, hdi]

/-- Helper for Chapter01 Theorem 1.2.17: a diagonal value repeated on a block contributes at least
that block size minus one to the characteristic-polynomial root multiplicity after a rank-one
self-update. -/
private theorem diagonalRankOneUpdate_equalValueRootMultiplicity_ge
    {m : ℕ} (d w : Fin (m + 1) → ℝ) (σ t : ℝ) :
    Fintype.card { i // d i = t } - 1 ≤
      (Matrix.diagonal d + σ • Matrix.vecMulVec w w).charpoly.rootMultiplicity t := by
  let S : Type := { i // d i = t }
  let extendByBlock : (S → ℝ) →ₗ[ℝ] (Fin (m + 1) → ℝ) :=
    { toFun := fun x i => if hi : d i = t then x ⟨i, hi⟩ else 0
      map_add' := by
        intro x y
        -- The block-extension map acts coordinatewise, so it preserves addition entrywise.
        ext i
        by_cases hi : d i = t <;> simp [hi]
      map_smul' := by
        intro a x
        -- The same coordinatewise description shows compatibility with scalar multiplication.
        ext i
        by_cases hi : d i = t <;> simp [hi] }
  let dotWithUpdate : (Fin (m + 1) → ℝ) →ₗ[ℝ] ℝ :=
    { toFun := fun x => dotProduct w x
      map_add' := by
        intro x y
        -- `dotProduct` is linear in the second argument over `ℝ`.
        simp [dotProduct_add]
      map_smul' := by
        intro a x
        -- Pull the scalar through the real dot product.
        simp [dotProduct_smul] }
  let orthFunctional : Module.Dual ℝ (S → ℝ) := dotWithUpdate.comp extendByBlock
  have hExtendByBlock_injective : Function.Injective extendByBlock := by
    intro x y hxy
    ext i
    -- Evaluating the extended vectors on the block recovers the original block coordinates.
    have hEval := congrFun hxy i.1
    simpa [extendByBlock, i.property] using hEval
  let eigenspaceEmbedding :
      orthFunctional.ker →ₗ[ℝ]
        Module.End.eigenspace ((Matrix.diagonal d + σ • Matrix.vecMulVec w w).toLin') t :=
    { toFun := fun x ↦ by
        refine ⟨extendByBlock x.1, ?_⟩
        refine diagonalRankOneUpdate_mem_eigenspace_of_eqBlock ?_ ?_
        · intro i hi
          by_cases hdi : d i = t
          · exact hdi
          · have hzero : extendByBlock x.1 i = 0 := by simp [extendByBlock, hdi]
            exact (hdi <| False.elim <| hi hzero).elim
        · -- The defining kernel condition is exactly the ambient orthogonality constraint.
          have hxker : orthFunctional x.1 = 0 := by
            simpa [LinearMap.mem_ker] using x.2
          change orthFunctional x.1 = 0
          exact hxker
      map_add' := by
        intro x y
        -- Equality in the eigenspace subtype reduces to equality of the ambient extended vectors.
        ext i
        by_cases hi : d i = t <;> simp [extendByBlock, hi]
      map_smul' := by
        intro a x
        -- The extension map is linear before we package the result in the eigenspace subtype.
        ext i
        by_cases hi : d i = t <;> simp [extendByBlock, hi] }
  have hEigenspaceEmbedding_injective : Function.Injective eigenspaceEmbedding := by
    intro x y hxy
    apply Subtype.ext
    exact hExtendByBlock_injective (congrArg Subtype.val hxy)
  have hKerLower :
      Fintype.card S - 1 ≤ Module.finrank ℝ orthFunctional.ker := by
    by_cases hZero : orthFunctional = 0
    · have hKerTop : orthFunctional.ker = ⊤ := by
        -- A zero functional has the whole space as its kernel.
        ext x
        simp [orthFunctional, hZero]
      -- In the zero-functional case the kernel has the full block dimension.
      rw [hKerTop]
      simpa [S] using (Nat.sub_le (Fintype.card S) 1)
    · have hKerFinrank :
          Module.finrank ℝ orthFunctional.ker + 1 = Fintype.card S := by
        -- A nonzero functional on a finite-dimensional real space has codimension one kernel.
        simpa [S] using
          (Module.Dual.finrank_ker_add_one_of_ne_zero
            (K := ℝ) (V₁ := S → ℝ) (f := orthFunctional) hZero)
      omega
  have hKerToEigenspace :
      Module.finrank ℝ orthFunctional.ker ≤
        Module.finrank ℝ
          (Module.End.eigenspace ((Matrix.diagonal d + σ • Matrix.vecMulVec w w).toLin') t) :=
    LinearMap.finrank_le_finrank_of_injective
      (f := eigenspaceEmbedding) hEigenspaceEmbedding_injective
  -- Assemble the codimension-one block lower bound with the standard eigenspace/root-multiplicity
  -- comparison.
  calc
    Fintype.card S - 1 ≤ Module.finrank ℝ orthFunctional.ker := hKerLower
    _ ≤ Module.finrank ℝ
          (Module.End.eigenspace ((Matrix.diagonal d + σ • Matrix.vecMulVec w w).toLin') t) :=
      hKerToEigenspace
    _ ≤ (Matrix.diagonal d + σ • Matrix.vecMulVec w w).charpoly.rootMultiplicity t := by
      rw [← Matrix.charpoly_toLin']
      simpa using
        LinearMap.finrank_eigenspace_le
          ((Matrix.diagonal d + σ • Matrix.vecMulVec w w).toLin') t

/-- Helper for Chapter01 Theorem 1.2.17: a nonnegative scalar multiple of `Matrix.vecMulVec u u`
is positive semidefinite. -/
private theorem rankOneSelfUpdatePosSemidef
    {n : Type*} [Finite n] {σ : ℝ} (hσ : 0 ≤ σ) (u : n → ℝ) :
    (σ • Matrix.vecMulVec u u).PosSemidef := by
  -- Start from the standard positivity of a rank-one self outer product.
  have hRankOne : (Matrix.vecMulVec u u).PosSemidef := by
    simpa using (Matrix.posSemidef_vecMulVec_self_star u)
  -- Positive semidefiniteness is preserved by nonnegative scalar multiplication.
  simpa using hRankOne.smul hσ

/-- Helper for Chapter01 Theorem 1.2.17: a nonnegative rank-one self-update is nonnegative in the
Loewner order on real matrices. -/
private theorem rankOneSelfUpdate_nonneg
    {n : Type*} [Finite n] {σ : ℝ} (hσ : 0 ≤ σ) (u : n → ℝ) :
    0 ≤ σ • Matrix.vecMulVec u u := by
  -- Repackage positive semidefiniteness as matrix nonnegativity for later order comparisons.
  exact (rankOneSelfUpdatePosSemidef hσ u).nonneg

/-- Helper for Chapter01 Theorem 1.2.17: adding a nonnegative rank-one self-update increases a
real matrix in the Loewner order. -/
private theorem le_add_rankOneSelfUpdate
    {n : Type*} [Finite n] (A : Matrix n n ℝ) {σ : ℝ} (hσ : 0 ≤ σ)
    (u : n → ℝ) :
    A ≤ A + σ • Matrix.vecMulVec u u := by
  -- The difference between the updated matrix and the original matrix is exactly the update term.
  rw [Matrix.le_iff]
  simpa [sub_eq_add_neg, add_assoc, add_left_comm, add_comm] using
    rankOneSelfUpdatePosSemidef hσ u

/-- Helper for Chapter01 Theorem 1.2.17: an antitone tuple contributes its own index to the
non-strict threshold count at that entry. -/
private theorem diagonalSelfThresholdCount_lt
    {k : ℕ} {d : Fin k → ℝ} (hd : Antitone d) (i : Fin k) :
    i < (Finset.univ.filter fun j => d i ≤ d j).card := by
  -- Apply the tuple-cardinality criterion to the tuple `d` itself at the threshold `d i`.
  exact
    (Tuple.lt_card_ge_iff_apply_ge_of_antitone
      (f := d) (a := d i) (j := i) hd).2 le_rfl

/-- Helper for Chapter01 Theorem 1.2.17: in an antitone tuple, at most `i` entries are strictly
above the value at index `i`. -/
private theorem diagonalStrictAboveCount_le
    {k : ℕ} {d : Fin k → ℝ} (hd : Antitone d) (i : Fin k) :
    (Finset.univ.filter fun j => d i < d j).card ≤ i := by
  -- If strictly more than `i` entries were above `d i`, the tuple criterion would force
  -- the impossible inequality `d i < d i`.
  by_contra hcount
  have hlt :
      i < (Finset.univ.filter fun j => d i < d j).card :=
    lt_of_not_ge hcount
  have hself :
      d i < d i :=
    (Tuple.lt_card_gt_iff_apply_gt_of_antitone
      (f := d) (a := d i) (j := i) hd).1 hlt
  exact (lt_irrefl (d i)) hself

/-- Helper for Chapter01 Theorem 1.2.17: the diagonal threshold set at `d i` splits into the
strictly-above entries and the equal-value block at `d i`. -/
private theorem thresholdCard_eq_strictAbove_add_eqBlock
    {k : ℕ} {d : Fin k → ℝ} (i : Fin k) :
    (Finset.univ.filter fun j => d i ≤ d j).card =
      (Finset.univ.filter fun j => d i < d j).card + Fintype.card {j // d j = d i} := by
  classical
  have hUnion :
      (Finset.univ.filter fun j => d i ≤ d j) =
        (Finset.univ.filter fun j => d i < d j) ∪
          (Finset.univ.filter fun j => d j = d i) := by
    -- Split `d i ≤ d j` into the strict and equal cases once so later root budgets can consume
    -- the diagonal count algebraically.
    ext j
    simp [le_iff_lt_or_eq, eq_comm]
  have hDisjoint :
      Disjoint (Finset.univ.filter fun j => d i < d j)
        (Finset.univ.filter fun j => d j = d i) := by
    -- The strict and equal branches at the same threshold cannot overlap.
    refine Finset.disjoint_filter.2 ?_
    intro j _ hjlt hjeq
    exact (lt_irrefl (d i)) (by simpa [hjeq] using hjlt)
  rw [hUnion, Finset.card_union_of_disjoint hDisjoint]
  simp [Fintype.card_subtype]

/-- Helper for Chapter01 Theorem 1.2.17: a lower bound on the updated non-strict threshold count
at `d i` immediately yields the same-index eigenvalue bound. -/
private theorem diagonalRankOneUpdate_eigenvalue_ge_of_thresholdCount
    {k : ℕ} {d w : Fin k → ℝ} (hd : Antitone d) {σ : ℝ} (i : Fin k)
    (hcount :
      i <
        (Finset.univ.filter fun j =>
          d i ≤
            (diagonalAddSmulVecMulVec_isHermitian d σ w).eigenvalues₀
              (Fin.cast (Fintype.card_fin k).symm j)).card) :
    d i ≤
      (diagonalAddSmulVecMulVec_isHermitian d σ w).eigenvalues₀
        (Fin.cast (Fintype.card_fin k).symm i) := by
  let hM : (Matrix.diagonal d + σ • Matrix.vecMulVec w w).IsHermitian :=
    diagonalAddSmulVecMulVec_isHermitian d σ w
  let f : Fin k → ℝ := fun j =>
    hM.eigenvalues₀ (Fin.cast (Fintype.card_fin k).symm j)
  have hf : Antitone f := by
    intro a b hab
    exact hM.eigenvalues₀_antitone (by simpa using hab)
  -- Reindex the ordered updated eigenvalues to `Fin k`, then use the tuple criterion directly.
  exact
    (Tuple.lt_card_ge_iff_apply_ge_of_antitone
      (f := f) (a := d i) (j := i) hf).1 hcount

/-- Helper for Chapter01 Theorem 1.2.17: an upper bound on the updated strict threshold count at
`d i` immediately yields the shifted eigenvalue bound. -/
private theorem diagonalRankOneUpdate_eigenvalue_succ_le_of_thresholdCount
    {n : ℕ} {d w : Fin (n + 1) → ℝ} (hd : Antitone d) {σ : ℝ} (i : Fin n)
    (hcount :
      (Finset.univ.filter fun j =>
        d (Fin.castSucc i) <
          (diagonalAddSmulVecMulVec_isHermitian d σ w).eigenvalues₀
            (Fin.cast (Fintype.card_fin (n + 1)).symm j)).card ≤ i.succ) :
    (diagonalAddSmulVecMulVec_isHermitian d σ w).eigenvalues₀
        (Fin.cast (Fintype.card_fin (n + 1)).symm i.succ) ≤
      d (Fin.castSucc i) := by
  let hM : (Matrix.diagonal d + σ • Matrix.vecMulVec w w).IsHermitian :=
    diagonalAddSmulVecMulVec_isHermitian d σ w
  let f : Fin (n + 1) → ℝ := fun j =>
    hM.eigenvalues₀ (Fin.cast (Fintype.card_fin (n + 1)).symm j)
  have hf : Antitone f := by
    intro a b hab
    exact hM.eigenvalues₀_antitone (by simpa using hab)
  -- If the successor eigenvalue were still above `d i`, the tuple criterion would force
  -- the strict-threshold count to exceed the supplied upper bound.
  apply not_lt.mp
  intro hlt
  have hcard :
      i.succ <
        (Finset.univ.filter fun j => d (Fin.castSucc i) < f j).card :=
    (Tuple.lt_card_gt_iff_apply_gt_of_antitone
      (f := f) (a := d (Fin.castSucc i)) (j := i.succ) hf).2 hlt
  exact (not_lt_of_ge hcount) hcard

/-- Helper for Chapter01 Theorem 1.2.17: in the ordered eigenvector basis of a real Hermitian
matrix, matrix multiplication scales each coordinate by the corresponding public eigenvalue. -/
private theorem eigenvectorBasis_repr_mulVec
    {k : ℕ} {M : Matrix (Fin k) (Fin k) ℝ} (hM : M.IsHermitian) (x : Fin k → ℝ)
    (j : Fin k) :
    hM.eigenvectorBasis.repr (WithLp.toLp 2 (M *ᵥ x)) j =
      (Matrix.isSymmetric_toEuclideanLin_iff.mpr hM).eigenvalues finrank_euclideanSpace
          ((Fintype.equivOfCardEq (Fintype.card_fin _)).symm j) *
        hM.eigenvectorBasis.repr (WithLp.toLp 2 x) j := by
  -- This is the matrix-specialized coordinate form of the linear-map spectral theorem.
  simpa [Matrix.IsHermitian.eigenvectorBasis] using
    (Matrix.isSymmetric_toEuclideanLin_iff.mpr hM).eigenvectorBasis_apply_self_apply
      finrank_euclideanSpace (WithLp.toLp 2 x)
      ((Fintype.equivOfCardEq (Fintype.card_fin _)).symm j)

/-- Helper for Chapter01 Theorem 1.2.17: the quadratic form of a real Hermitian matrix is the
sum of the public eigenvalues weighted by the squared coordinates in its ordered eigenbasis. -/
private theorem dotProduct_mulVec_eq_sum_eigenvectorBasis
    {k : ℕ} {M : Matrix (Fin k) (Fin k) ℝ} (hM : M.IsHermitian) (x : Fin k → ℝ) :
    dotProduct x (M *ᵥ x) =
      ∑ j : Fin k,
        (Matrix.isSymmetric_toEuclideanLin_iff.mpr hM).eigenvalues finrank_euclideanSpace
            ((Fintype.equivOfCardEq (Fintype.card_fin _)).symm j) *
          (hM.eigenvectorBasis.repr (WithLp.toLp 2 x) j) ^ 2 := by
  -- Expand the quadratic form in the ordered orthonormal eigenbasis and rewrite the second factor
  -- using the previous coordinate lemma.
  calc
    dotProduct x (M *ᵥ x) =
        inner ℝ (WithLp.toLp 2 x) (WithLp.toLp 2 (M *ᵥ x)) := by
      simpa [dotProduct_comm] using
        (show inner ℝ (WithLp.toLp 2 x) (WithLp.toLp 2 (M *ᵥ x)) =
          dotProduct (M *ᵥ x) x by rfl).symm
    _ =
        ∑ j : Fin k,
          inner ℝ (WithLp.toLp 2 x) (hM.eigenvectorBasis j) *
            inner ℝ (hM.eigenvectorBasis j) (WithLp.toLp 2 (M *ᵥ x)) := by
      symm
      exact OrthonormalBasis.sum_inner_mul_inner hM.eigenvectorBasis
        (WithLp.toLp 2 x) (WithLp.toLp 2 (M *ᵥ x))
    _ =
        ∑ j : Fin k,
          hM.eigenvectorBasis.repr (WithLp.toLp 2 x) j *
            hM.eigenvectorBasis.repr (WithLp.toLp 2 (M *ᵥ x)) j := by
      refine Finset.sum_congr rfl ?_
      intro j hj
      simp [OrthonormalBasis.repr_apply_apply, real_inner_comm]
    _ =
        ∑ j : Fin k,
          hM.eigenvectorBasis.repr (WithLp.toLp 2 x) j *
            ((Matrix.isSymmetric_toEuclideanLin_iff.mpr hM).eigenvalues finrank_euclideanSpace
                ((Fintype.equivOfCardEq (Fintype.card_fin _)).symm j) *
              hM.eigenvectorBasis.repr (WithLp.toLp 2 x) j) := by
      refine Finset.sum_congr rfl ?_
      intro j hj
      rw [eigenvectorBasis_repr_mulVec (hM := hM) (x := x) (j := j)]
    _ =
        ∑ j : Fin k,
          (Matrix.isSymmetric_toEuclideanLin_iff.mpr hM).eigenvalues finrank_euclideanSpace
              ((Fintype.equivOfCardEq (Fintype.card_fin _)).symm j) *
            (hM.eigenvectorBasis.repr (WithLp.toLp 2 x) j) ^ 2 := by
      refine Finset.sum_congr rfl ?_
      intro j hj
      ring

/-- Helper for Chapter01 Theorem 1.2.17: the same quadratic-form expansion written using the
public `Matrix.IsHermitian.eigenvalues` indexing. -/
private theorem dotProduct_mulVec_eq_sum_eigenvalues
    {k : ℕ} {M : Matrix (Fin k) (Fin k) ℝ} (hM : M.IsHermitian) (x : Fin k → ℝ) :
    dotProduct x (M *ᵥ x) =
      ∑ j : Fin k,
        hM.eigenvalues₀ ((Fintype.equivOfCardEq (Fintype.card_fin _)).symm j) *
          (hM.eigenvectorBasis.repr (WithLp.toLp 2 x) j) ^ 2 := by
  -- Repackage the previous identity using the public `eigenvalues` alias for the same index set.
  change dotProduct x (M *ᵥ x) =
    ∑ j : Fin k,
      (Matrix.isSymmetric_toEuclideanLin_iff.mpr hM).eigenvalues finrank_euclideanSpace
          ((Fintype.equivOfCardEq (Fintype.card_fin _)).symm j) *
        (hM.eigenvectorBasis.repr (WithLp.toLp 2 x) j) ^ 2
  exact dotProduct_mulVec_eq_sum_eigenvectorBasis (hM := hM) (x := x)

/-- Helper for Chapter01 Theorem 1.2.17: the Euclidean norm on `(Fin k → ℝ)` is the sum of the
squared coordinates in the ordered Hermitian eigenbasis. -/
private theorem dotProduct_self_eq_sum_eigenvectorBasis
    {k : ℕ} {M : Matrix (Fin k) (Fin k) ℝ} (hM : M.IsHermitian) (x : Fin k → ℝ) :
    dotProduct x x =
      ∑ j : Fin k, (hM.eigenvectorBasis.repr (WithLp.toLp 2 x) j) ^ 2 := by
  -- Expand the identity quadratic form in the orthonormal eigenbasis and collapse the coordinates.
  calc
    dotProduct x x = inner ℝ (WithLp.toLp 2 x) (WithLp.toLp 2 x) := by
      rfl
    _ =
        ∑ j : Fin k,
          inner ℝ (WithLp.toLp 2 x) (hM.eigenvectorBasis j) *
            inner ℝ (hM.eigenvectorBasis j) (WithLp.toLp 2 x) := by
      symm
      exact OrthonormalBasis.sum_inner_mul_inner hM.eigenvectorBasis
        (WithLp.toLp 2 x) (WithLp.toLp 2 x)
    _ =
        ∑ j : Fin k, (hM.eigenvectorBasis.repr (WithLp.toLp 2 x) j) ^ 2 := by
      refine Finset.sum_congr rfl ?_
      intro j hj
      have hrepr :
          (hM.eigenvectorBasis.repr (WithLp.toLp 2 x)).ofLp j =
            inner ℝ (hM.eigenvectorBasis j) (WithLp.toLp 2 x) := by
        simpa using
          (OrthonormalBasis.repr_apply_apply hM.eigenvectorBasis (WithLp.toLp 2 x) j)
      rw [real_inner_comm]
      rw [hrepr]
      ring

/-- Helper for Chapter01 Theorem 1.2.17: shifting the diagonal-plus-rank-one model by `t • 1`
preserves the Hermitian eigenbasis and subtracts `t` from each spectral weight in the associated
quadratic form. -/
private theorem shiftedDiagonalRankOneQuadraticEquivalent
    {k : ℕ} (d w : Fin k → ℝ) (σ t : ℝ) :
    let M := Matrix.diagonal d + σ • Matrix.vecMulVec w w
    let hM : M.IsHermitian := diagonalAddSmulVecMulVec_isHermitian d σ w
    QuadraticMap.Equivalent
      ((((M - t • 1).toQuadraticForm') : QuadraticForm ℝ (Fin k → ℝ)))
      (QuadraticMap.weightedSumSquares ℝ fun j : Fin k ↦
        hM.eigenvalues₀ ((Fintype.equivOfCardEq (Fintype.card_fin _)).symm j) - t) := by
  classical
  let M := Matrix.diagonal d + σ • Matrix.vecMulVec w w
  let hM : M.IsHermitian := diagonalAddSmulVecMulVec_isHermitian d σ w
  let e : (Fin k → ℝ) ≃ₗ[ℝ] (Fin k → ℝ) :=
    ((WithLp.linearEquiv 2 ℝ (Fin k → ℝ)).symm.trans hM.eigenvectorBasis.repr.toLinearEquiv).trans
      (WithLp.linearEquiv 2 ℝ (Fin k → ℝ))
  refine ⟨{ toLinearEquiv := e, map_app' := ?_ }⟩
  intro x
  -- Rewrite the shifted quadratic form as the spectral quadratic form minus `t‖x‖²`.
  calc
    QuadraticMap.weightedSumSquares ℝ
        (fun j : Fin k ↦
          hM.eigenvalues₀ ((Fintype.equivOfCardEq (Fintype.card_fin _)).symm j) - t) (e x) =
        ∑ j : Fin k,
          (hM.eigenvalues₀ ((Fintype.equivOfCardEq (Fintype.card_fin _)).symm j) - t) *
            (hM.eigenvectorBasis.repr (WithLp.toLp 2 x) j) ^ 2 := by
      simp [QuadraticMap.weightedSumSquares_apply, e, pow_two]
    _ = dotProduct x (M *ᵥ x) - t * dotProduct x x := by
      have hQuad :=
        dotProduct_mulVec_eq_sum_eigenvalues (hM := hM) (x := x)
      have hNorm :=
        dotProduct_self_eq_sum_eigenvectorBasis (hM := hM) (x := x)
      calc
        ∑ j : Fin k,
            (hM.eigenvalues₀ ((Fintype.equivOfCardEq (Fintype.card_fin _)).symm j) - t) *
              (hM.eigenvectorBasis.repr (WithLp.toLp 2 x) j) ^ 2 =
            ∑ j : Fin k,
              (hM.eigenvalues₀ ((Fintype.equivOfCardEq (Fintype.card_fin _)).symm j) *
                  (hM.eigenvectorBasis.repr (WithLp.toLp 2 x) j) ^ 2 -
                t * (hM.eigenvectorBasis.repr (WithLp.toLp 2 x) j) ^ 2) := by
          refine Finset.sum_congr rfl ?_
          intro j hj
          ring
        _ =
            ∑ j : Fin k,
              hM.eigenvalues₀ ((Fintype.equivOfCardEq (Fintype.card_fin _)).symm j) *
                (hM.eigenvectorBasis.repr (WithLp.toLp 2 x) j) ^ 2 -
              ∑ j : Fin k, t * (hM.eigenvectorBasis.repr (WithLp.toLp 2 x) j) ^ 2 := by
          rw [Finset.sum_sub_distrib]
        _ =
            dotProduct x (M *ᵥ x) - t * dotProduct x x := by
          rw [← Finset.mul_sum, ← hQuad, ← hNorm]
    _ =
        ((((M - t • 1).toQuadraticForm') : QuadraticForm ℝ (Fin k → ℝ))) x := by
      -- Expand the shifted matrix action once and collect the `-t‖x‖²` term.
      simp [M, Matrix.toQuadraticForm', Matrix.toLinearMap₂'_apply', sub_eq_add_neg,
        Matrix.add_mulVec, Matrix.smul_mulVec, dotProduct_add, dotProduct_smul]

/-- Helper for Chapter01 Theorem 1.2.17: the negative signature of the shifted diagonal-plus-rank-
one quadratic form counts the updated eigenvalues strictly below the threshold `t`. -/
private theorem diagonalRankOneUpdate_sigNeg_eq_card_lt
    {k : ℕ} (d w : Fin k → ℝ) (σ t : ℝ) :
    sigNeg
        ((((Matrix.diagonal d + σ • Matrix.vecMulVec w w) - t • 1).toQuadraticForm') :
          QuadraticForm ℝ (Fin k → ℝ)) =
      Set.ncard {j : Fin k |
        (diagonalAddSmulVecMulVec_isHermitian d σ w).eigenvalues₀
            ((Fintype.equivOfCardEq (Fintype.card_fin _)).symm j) < t} := by
  classical
  let M := Matrix.diagonal d + σ • Matrix.vecMulVec w w
  let hM : M.IsHermitian := diagonalAddSmulVecMulVec_isHermitian d σ w
  have hEq := shiftedDiagonalRankOneQuadraticEquivalent (d := d) (w := w) (σ := σ) (t := t)
  -- Convert the weighted-sum signature formula into the desired strict-threshold count.
  simpa [M, hM, sub_lt_zero] using
    (QuadraticForm.sigNeg_of_equiv_weightedSumSquares
      (w := fun j : Fin k ↦
        hM.eigenvalues₀ ((Fintype.equivOfCardEq (Fintype.card_fin _)).symm j) - t) hEq)

/-- Helper for Chapter01 Theorem 1.2.17: the positive signature of the shifted diagonal-plus-rank-
one quadratic form counts the updated eigenvalues strictly above the threshold `t`. -/
private theorem diagonalRankOneUpdate_sigPos_eq_card_gt
    {k : ℕ} (d w : Fin k → ℝ) (σ t : ℝ) :
    sigPos
        ((((Matrix.diagonal d + σ • Matrix.vecMulVec w w) - t • 1).toQuadraticForm') :
          QuadraticForm ℝ (Fin k → ℝ)) =
      Set.ncard {j : Fin k |
        t <
          (diagonalAddSmulVecMulVec_isHermitian d σ w).eigenvalues₀
            ((Fintype.equivOfCardEq (Fintype.card_fin _)).symm j)} := by
  classical
  let M := Matrix.diagonal d + σ • Matrix.vecMulVec w w
  let hM : M.IsHermitian := diagonalAddSmulVecMulVec_isHermitian d σ w
  have hEq := shiftedDiagonalRankOneQuadraticEquivalent (d := d) (w := w) (σ := σ) (t := t)
  -- This is the positive-signature counterpart of the strict-below counting identity above.
  simpa [M, hM, sub_pos] using
    (QuadraticForm.sigPos_of_equiv_weightedSumSquares
      (w := fun j : Fin k ↦
        hM.eigenvalues₀ ((Fintype.equivOfCardEq (Fintype.card_fin _)).symm j) - t) hEq)

/-- Helper for Chapter01 Theorem 1.2.17: evaluating the shifted quadratic form in coordinates
rewrites it as the diagonal contribution plus the rank-one square term. -/
private theorem diagonalShiftQuadratic_apply
    {k : ℕ} (d : Fin k → ℝ) (t : ℝ) (x : Fin k → ℝ) :
    ((((Matrix.diagonal d - t • 1).toQuadraticForm') : QuadraticForm ℝ (Fin k → ℝ)) x) =
      ∑ j : Fin k, (d j - t) * x j ^ 2 := by
  -- Expand the quadratic form to a dot product and normalize the diagonal and identity actions.
  simp [Matrix.toQuadraticForm', Matrix.toLinearMap₂'_apply', sub_eq_add_neg,
    Matrix.one_mulVec, Matrix.mulVec_diagonal, dotProduct, pow_two]
  -- Rewrite the scalar multiple of the coordinate square sum as a single sum of differences.
  ring_nf
  rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl ?_
  intro j hj
  ring

/-- Helper for Chapter01 Theorem 1.2.17: the quadratic form of the rank-one part is the expected
square of the update functional. -/
private theorem rankOneSelfQuadratic_apply
    {k : ℕ} (w x : Fin k → ℝ) (σ : ℝ) :
    ((((σ • Matrix.vecMulVec w w).toQuadraticForm') : QuadraticForm ℝ (Fin k → ℝ)) x) =
      σ * (dotProduct w x) ^ 2 := by
  -- Expand the quadratic form once and evaluate the rank-one matrix action explicitly.
  simp [Matrix.toQuadraticForm', Matrix.toLinearMap₂'_apply']
  rw [Matrix.vecMulVec_mulVec, dotProduct_smul]
  -- The remaining scalar product is symmetric over `ℝ`, so the expression is the desired square.
  left
  simp [dotProduct_comm, pow_two]

/-- Helper for Chapter01 Theorem 1.2.17: evaluating the shifted quadratic form in coordinates
rewrites it as the diagonal contribution plus the rank-one square term. -/
private theorem diagonalRankOneUpdate_shiftedQuadratic_apply
    {k : ℕ} (d w : Fin k → ℝ) (σ t : ℝ) (x : Fin k → ℝ) :
    ((((Matrix.diagonal d + σ • Matrix.vecMulVec w w) - t • 1).toQuadraticForm') :
        QuadraticForm ℝ (Fin k → ℝ)) x =
      ∑ j : Fin k, (d j - t) * x j ^ 2 + σ * (dotProduct w x) ^ 2 := by
  -- Combine the diagonal-shift and rank-one evaluations in one stable owner-side spelling.
  have hSplit :
      (Matrix.diagonal d + σ • Matrix.vecMulVec w w) - t • 1 =
        (Matrix.diagonal d - t • 1) + σ • Matrix.vecMulVec w w := by
    ext i j
    by_cases hij : i = j
    · subst hij
      simp [sub_eq_add_neg]
      ring
    · simp [Matrix.diagonal, hij, sub_eq_add_neg]
  rw [hSplit]
  calc
    (((((Matrix.diagonal d - t • 1) + σ • Matrix.vecMulVec w w).toQuadraticForm') :
          QuadraticForm ℝ (Fin k → ℝ)) x) =
        ((((Matrix.diagonal d - t • 1).toQuadraticForm') :
            QuadraticForm ℝ (Fin k → ℝ)) x) +
          ((((σ • Matrix.vecMulVec w w).toQuadraticForm') :
              QuadraticForm ℝ (Fin k → ℝ)) x) := by
      simp [Matrix.toQuadraticForm', Matrix.toLinearMap₂'_apply', Matrix.add_mulVec, dotProduct_add]
    _ = ∑ j : Fin k, (d j - t) * x j ^ 2 + σ * (dotProduct w x) ^ 2 := by
      rw [diagonalShiftQuadratic_apply (d := d) (t := t) (x := x),
        rankOneSelfQuadratic_apply (w := w) (x := x) (σ := σ)]

/-- Helper for Chapter01 Theorem 1.2.17: the hidden `equivOfCardEq` indexing in the signature
count formulas is the same threshold count as the visible `Fin.cast` spelling used later. -/
private theorem hiddenOrderedEigenvalueCount_eq_visibleCard
    {k : ℕ} (P : Fin k → Prop) [DecidablePred P] :
    Set.ncard {j : Fin k | P j} = (Finset.univ.filter P).card := by
  classical
  rw [Set.ncard_eq_toFinset_card]
  simp

/-- Helper for Chapter01 Theorem 1.2.17: evaluating threshold counts through the hidden
`equivOfCardEq` indexing is the same as using the visible `Fin.cast` indexing from the final
threshold lemmas. -/
private theorem hiddenOrderedThresholdCount_eq_visibleCard
    {k : ℕ} (d w : Fin k → ℝ) (σ : ℝ) (R : ℝ → Prop) [DecidablePred R] :
    Set.ncard {j : Fin k |
      R ((diagonalAddSmulVecMulVec_isHermitian d σ w).eigenvalues₀
        ((Fintype.equivOfCardEq (Fintype.card_fin _)).symm j))} =
      (Finset.univ.filter fun j =>
        R ((diagonalAddSmulVecMulVec_isHermitian d σ w).eigenvalues₀
          (Fin.cast (Fintype.card_fin k).symm j))).card := by
  classical
  let hidden : Fin k ≃ Fin (Fintype.card (Fin k)) :=
    (Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card (Fin k)))).symm
  let visible : Fin k ≃ Fin (Fintype.card (Fin k)) :=
    { toFun := Fin.cast (Fintype.card_fin k).symm
      invFun := Fin.cast (Fintype.card_fin k)
      left_inv := by
        intro j
        simp
      right_inv := by
        intro j
        simp }
  let perm : Fin k ≃ Fin k := hidden.trans visible.symm
  have hcard :
      (Finset.univ.filter fun j =>
        R ((diagonalAddSmulVecMulVec_isHermitian d σ w).eigenvalues₀ (hidden j))).card =
      (Finset.univ.filter fun j =>
        R ((diagonalAddSmulVecMulVec_isHermitian d σ w).eigenvalues₀ (visible j))).card := by
    -- The hidden and visible indexings differ by a permutation of `Fin k`, so the filtered
    -- cardinalities agree.
    refine Finset.card_bij (fun j _ => perm j) ?_ ?_ ?_
    · intro j hj
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj ⊢
      simpa [perm, hidden, visible] using hj
    · intro a b _ _ hab
      exact perm.injective hab
    · intro j hj
      refine ⟨perm.symm j, ?_, by simp⟩
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj ⊢
      simpa [perm, hidden, visible] using hj
  -- First turn the hidden set count into a filtered-cardinality statement, then transport it
  -- across the permutation above to the visible `Fin.cast` spelling.
  calc
    Set.ncard {j : Fin k |
      R ((diagonalAddSmulVecMulVec_isHermitian d σ w).eigenvalues₀ (hidden j))} =
        (Finset.univ.filter fun j =>
          R ((diagonalAddSmulVecMulVec_isHermitian d σ w).eigenvalues₀ (hidden j))).card := by
      exact hiddenOrderedEigenvalueCount_eq_visibleCard
        (P := fun j : Fin k =>
          R ((diagonalAddSmulVecMulVec_isHermitian d σ w).eigenvalues₀ (hidden j)))
    _ =
        (Finset.univ.filter fun j =>
          R ((diagonalAddSmulVecMulVec_isHermitian d σ w).eigenvalues₀ (visible j))).card :=
      hcard
    _ =
        (Finset.univ.filter fun j =>
          R ((diagonalAddSmulVecMulVec_isHermitian d σ w).eigenvalues₀
            (Fin.cast (Fintype.card_fin k).symm j))).card := by
      rfl

/-- Helper for Chapter01 Theorem 1.2.17: on the support where `t ≤ d j`, the shifted
diagonal-plus-rank-one quadratic form is nonnegative. -/
private theorem shiftedQuadratic_nonneg_on_geSupport
    {k : ℕ} (d w : Fin k → ℝ) {σ t : ℝ} (hσ : 0 < σ) {x : Fin k → ℝ}
    (hx : x ∈ Pi.spanSubset ℝ {j : Fin k | t ≤ d j}) :
    0 ≤ ((((Matrix.diagonal d + σ • Matrix.vecMulVec w w) - t • 1).toQuadraticForm') :
      QuadraticForm ℝ (Fin k → ℝ)) x := by
  -- Expand the shifted quadratic form into its diagonal sum and rank-one square term.
  rw [diagonalRankOneUpdate_shiftedQuadratic_apply]
  refine add_nonneg ?_ ?_
  · -- The diagonal part is nonnegative on the chosen support, and off-support coordinates vanish.
    apply Finset.sum_nonneg
    intro j hj
    by_cases hjt : t ≤ d j
    · exact mul_nonneg (sub_nonneg.mpr hjt) (sq_nonneg (x j))
    · have hxj : x j = 0 := (Pi.mem_spanSubset_iff.mp hx) j hjt
      rw [hxj]
      simp
  · -- The rank-one contribution is a square with a positive scalar coefficient.
    exact mul_nonneg hσ.le (sq_nonneg (dotProduct w x))

/-- Helper for Chapter01 Theorem 1.2.17: on the support where `d j ≤ t`, any vector orthogonal to
`w` makes the shifted diagonal-plus-rank-one quadratic form nonpositive. -/
private theorem shiftedQuadratic_nonpos_on_leSupport_of_dotProduct_eq_zero
    {k : ℕ} (d w : Fin k → ℝ) (σ t : ℝ) {x : Fin k → ℝ}
    (hx : x ∈ Pi.spanSubset ℝ {j : Fin k | d j ≤ t})
    (hDot : dotProduct w x = 0) :
    ((((Matrix.diagonal d + σ • Matrix.vecMulVec w w) - t • 1).toQuadraticForm') :
      QuadraticForm ℝ (Fin k → ℝ)) x ≤ 0 := by
  -- Expand the shifted quadratic form and use the orthogonality assumption to kill the
  -- rank-one square term.
  rw [diagonalRankOneUpdate_shiftedQuadratic_apply]
  have hDiag :
      ∑ j : Fin k, (d j - t) * x j ^ 2 ≤ 0 := by
    -- The diagonal coefficients are nonpositive on the support, and off-support coordinates are
    -- zero by construction.
    apply Finset.sum_nonpos
    intro j hj
    by_cases hjt : d j ≤ t
    · exact mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hjt) (sq_nonneg (x j))
    · have hxj : x j = 0 := (Pi.mem_spanSubset_iff.mp hx) j hjt
      rw [hxj]
      simp
  -- The orthogonality condition removes the rank-one square term exactly.
  rw [hDot]
  simpa using hDiag

/-- Helper for Chapter01 Theorem 1.2.17: restricting the dot-product functional to a support
subspace loses at most one dimension. -/
private theorem supportDotKernel_finrank_ge_pred
    {k : ℕ} (w : Fin k → ℝ) (S : Set (Fin k)) :
    S.ncard - 1 ≤
      Module.finrank ℝ
        (LinearMap.ker ((dotProductEquiv ℝ (Fin k) w).comp (Pi.spanSubset ℝ S).subtype)) := by
  let V : Submodule ℝ (Fin k → ℝ) := Pi.spanSubset ℝ S
  let f : V →ₗ[ℝ] ℝ := (dotProductEquiv ℝ (Fin k) w).comp V.subtype
  have hRange :
      Module.finrank ℝ (LinearMap.range f) ≤ 1 := by
    simpa using (Submodule.finrank_le (s := LinearMap.range f))
  have hRankNullity :
      Module.finrank ℝ (LinearMap.range f) + Module.finrank ℝ (LinearMap.ker f) = S.ncard := by
    -- Rank-nullity on the restricted functional identifies the kernel codimension with its range.
    calc
      Module.finrank ℝ (LinearMap.range f) + Module.finrank ℝ (LinearMap.ker f) =
          Module.finrank ℝ V := by
        simpa using (LinearMap.finrank_range_add_finrank_ker f)
      _ = S.ncard := by
        simpa [V] using (Pi.dim_spanSubset (R := ℝ) (s := S))
  have hStep : S.ncard ≤ 1 + Module.finrank ℝ (LinearMap.ker f) := by
    -- The range contributes at most one dimension, so the kernel misses at most one dimension.
    calc
      S.ncard = Module.finrank ℝ (LinearMap.range f) + Module.finrank ℝ (LinearMap.ker f) := by
        rw [hRankNullity]
      _ ≤ 1 + Module.finrank ℝ (LinearMap.ker f) := by
        gcongr
  simpa [V, f] using (show S.ncard - 1 ≤ Module.finrank ℝ (LinearMap.ker f) by omega)

/-- Helper for Chapter01 Theorem 1.2.17: the remaining same-index diagonal-model step is exactly
the claim that the updated threshold count at `d i` dominates the original diagonal count. -/
private theorem diagonalRankOneUpdate_thresholdCount_ge_self
    {k : ℕ} {d w : Fin k → ℝ} (hd : Antitone d) {σ : ℝ} (hσ : 0 < σ) (i : Fin k) :
    (Finset.univ.filter fun j =>
      d i ≤
        (diagonalAddSmulVecMulVec_isHermitian d σ w).eigenvalues₀
          (Fin.cast (Fintype.card_fin k).symm j)).card ≥
      (Finset.univ.filter fun j => d i ≤ d j).card := by
  classical
  let t : ℝ := d i
  let Q : QuadraticForm ℝ (Fin k → ℝ) :=
    ((((Matrix.diagonal d + σ • Matrix.vecMulVec w w) - t • 1).toQuadraticForm') :
      QuadraticForm ℝ (Fin k → ℝ))
  let V : Submodule ℝ (Fin k → ℝ) := Pi.spanSubset ℝ {j : Fin k | t ≤ d j}
  have hNonpos : ∀ x ∈ V, (-Q) x ≤ 0 := by
    intro x hx
    -- On the support above the threshold, the shifted quadratic form is nonnegative, so `-Q` is
    -- nonpositive there.
    have hQ : 0 ≤ Q x := by
      simpa [Q, t] using
        shiftedQuadratic_nonneg_on_geSupport (d := d) (w := w) (hσ := hσ) (t := t) (x := x) hx
    simpa using neg_nonpos.mpr hQ
  have hVdim :
      Module.finrank ℝ V = (Finset.univ.filter fun j => t ≤ d j).card := by
    -- The support subspace dimension is exactly the visible threshold count of the diagonal data.
    calc
      Module.finrank ℝ V = Set.ncard {j : Fin k | t ≤ d j} := by
        simpa [V] using (Pi.dim_spanSubset (R := ℝ) (s := {j : Fin k | t ≤ d j}))
      _ = (Finset.univ.filter fun j => t ≤ d j).card := by
        exact hiddenOrderedEigenvalueCount_eq_visibleCard (P := fun j : Fin k => t ≤ d j)
  have hVdimSet :
      Module.finrank ℝ V = Set.ncard {j : Fin k | t ≤ d j} := by
    simpa [V] using (Pi.dim_spanSubset (R := ℝ) (s := {j : Fin k | t ≤ d j}))
  have hBudget :
      sigNeg Q + (Finset.univ.filter fun j => t ≤ d j).card ≤ k := by
    -- Sylvester's law bounds the negative signature budget against the support-subspace dimension.
    have hBound :=
      QuadraticForm.sigPos_add_finrank_le_of_nonpos (Q := -Q) (V := V) hNonpos
    have hBudgetSet :
        sigNeg Q + Set.ncard {j : Fin k | t ≤ d j} ≤ k := by
      rw [sigNeg, ← hVdimSet]
      simpa using hBound
    simpa [hiddenOrderedEigenvalueCount_eq_visibleCard (P := fun j : Fin k => t ≤ d j)] using
      hBudgetSet
  have hLtVisible :
      (Finset.univ.filter fun j =>
        (diagonalAddSmulVecMulVec_isHermitian d σ w).eigenvalues₀
            (Fin.cast (Fintype.card_fin k).symm j) < t).card = sigNeg Q := by
    -- Rewrite the signature count into the visible threshold-count spelling used by the main
    -- theorem.
    symm
    calc
      sigNeg Q =
          Set.ncard {j : Fin k |
            (diagonalAddSmulVecMulVec_isHermitian d σ w).eigenvalues₀
              ((Fintype.equivOfCardEq (Fintype.card_fin _)).symm j) < t} := by
        simpa [Q, t] using diagonalRankOneUpdate_sigNeg_eq_card_lt (d := d) (w := w) (σ := σ)
          (t := t)
      _ =
          (Finset.univ.filter fun j =>
            (diagonalAddSmulVecMulVec_isHermitian d σ w).eigenvalues₀
              (Fin.cast (Fintype.card_fin k).symm j) < t).card := by
        simpa [t] using
          hiddenOrderedThresholdCount_eq_visibleCard
            (d := d) (w := w) (σ := σ) (R := fun x => x < t)
  have hBudgetVisible :
      (Finset.univ.filter fun j =>
        (diagonalAddSmulVecMulVec_isHermitian d σ w).eigenvalues₀
            (Fin.cast (Fintype.card_fin k).symm j) < t).card +
          (Finset.univ.filter fun j => t ≤ d j).card ≤
        k := by
    -- Replace the hidden signature term by the visible strict-below threshold count.
    simpa [hLtVisible] using hBudget
  have hTotalUpdated :
      (Finset.univ.filter fun j =>
        (diagonalAddSmulVecMulVec_isHermitian d σ w).eigenvalues₀
            (Fin.cast (Fintype.card_fin k).symm j) < t).card +
          (Finset.univ.filter fun j =>
            t ≤
              (diagonalAddSmulVecMulVec_isHermitian d σ w).eigenvalues₀
                (Fin.cast (Fintype.card_fin k).symm j)).card =
        k := by
    -- The visible updated spectrum splits into strict-below and weakly-above threshold counts.
    simpa [not_lt] using
      (Finset.card_filter_add_card_filter_not
        (s := Finset.univ)
        (p := fun j : Fin k =>
          (diagonalAddSmulVecMulVec_isHermitian d σ w).eigenvalues₀
              (Fin.cast (Fintype.card_fin k).symm j) < t))
  have hDiagVisible :
      (Finset.univ.filter fun j => t ≤ d j).card =
        (Finset.univ.filter fun j => d i ≤ d j).card := by
    simp [t]
  have hUpdatedVisible :
      (Finset.univ.filter fun j =>
        t ≤
          (diagonalAddSmulVecMulVec_isHermitian d σ w).eigenvalues₀
            (Fin.cast (Fintype.card_fin k).symm j)).card =
        (Finset.univ.filter fun j =>
          d i ≤
            (diagonalAddSmulVecMulVec_isHermitian d σ w).eigenvalues₀
              (Fin.cast (Fintype.card_fin k).symm j)).card := by
    simp [t]
  -- Comparing the total updated budget with the signature bound yields the claimed threshold-count
  -- monotonicity.
  rw [← hDiagVisible, ← hUpdatedVisible]
  omega

/-- Helper for Chapter01 Theorem 1.2.17: the remaining shifted diagonal-model step is exactly the
strict-threshold upper bound at `d (Fin.castSucc i)`. -/
private theorem diagonalRankOneUpdate_strictAboveCount_le_succ
    {n : ℕ} {d w : Fin (n + 1) → ℝ} (hd : Antitone d) {σ : ℝ} (hσ : 0 < σ) (i : Fin n) :
    (Finset.univ.filter fun j =>
      d (Fin.castSucc i) <
        (diagonalAddSmulVecMulVec_isHermitian d σ w).eigenvalues₀
          (Fin.cast (Fintype.card_fin (n + 1)).symm j)).card ≤
      i.succ := by
  classical
  let t : ℝ := d (Fin.castSucc i)
  let S : Set (Fin (n + 1)) := {j | d j ≤ t}
  let V : Submodule ℝ (Fin (n + 1) → ℝ) := Pi.spanSubset ℝ S
  let f : V →ₗ[ℝ] ℝ := (dotProductEquiv ℝ (Fin (n + 1)) w).comp V.subtype
  let W : Submodule ℝ (Fin (n + 1) → ℝ) := (LinearMap.ker f).map V.subtype
  let Q : QuadraticForm ℝ (Fin (n + 1) → ℝ) :=
    ((((Matrix.diagonal d + σ • Matrix.vecMulVec w w) - t • 1).toQuadraticForm') :
      QuadraticForm ℝ (Fin (n + 1) → ℝ))
  have hKernelDim :
      S.ncard - 1 ≤ Module.finrank ℝ W := by
    -- The support-kernel subspace has codimension at most one inside the support subspace.
    calc
      S.ncard - 1 ≤ Module.finrank ℝ (LinearMap.ker f) := by
        simpa [V, f] using supportDotKernel_finrank_ge_pred (w := w) (S := S)
      _ = Module.finrank ℝ W := by
        simp [W]
  have hNonpos : ∀ x ∈ W, Q x ≤ 0 := by
    intro x hx
    -- Unpack a kernel vector inside the support subspace, then use the support-side nonpositivity
    -- lemma to evaluate the shifted quadratic form.
    rcases Submodule.mem_map.1 hx with ⟨y, hy, rfl⟩
    have hySupport :
        ((y : V) : Fin (n + 1) → ℝ) ∈ Pi.spanSubset ℝ S := by
      simpa [V]
        using y.property
    have hyDot :
        dotProduct w ((y : V) : Fin (n + 1) → ℝ) = 0 := by
      simpa [f] using (show f y = 0 from hy)
    simpa [Q] using
      shiftedQuadratic_nonpos_on_leSupport_of_dotProduct_eq_zero
        (d := d) (w := w) (σ := σ) (t := t) hySupport hyDot
  have hVisible :
      (Finset.univ.filter fun j =>
        t <
          (diagonalAddSmulVecMulVec_isHermitian d σ w).eigenvalues₀
            (Fin.cast (Fintype.card_fin (n + 1)).symm j)).card = sigPos Q := by
    -- Rewrite the positive signature into the visible strict-above threshold count.
    symm
    calc
      sigPos Q =
          Set.ncard {j : Fin (n + 1) |
            t <
              (diagonalAddSmulVecMulVec_isHermitian d σ w).eigenvalues₀
                ((Fintype.equivOfCardEq (Fintype.card_fin _)).symm j)} := by
        simpa [Q, t] using diagonalRankOneUpdate_sigPos_eq_card_gt (d := d) (w := w) (σ := σ)
          (t := t)
      _ =
          (Finset.univ.filter fun j =>
            t <
              (diagonalAddSmulVecMulVec_isHermitian d σ w).eigenvalues₀
                (Fin.cast (Fintype.card_fin (n + 1)).symm j)).card := by
        simpa [t] using
          hiddenOrderedThresholdCount_eq_visibleCard
            (d := d) (w := w) (σ := σ) (R := fun x => t < x)
  have hSigBudget :
      sigPos Q + Module.finrank ℝ W ≤ n + 1 := by
    -- Sylvester's law bounds the positive signature budget against the kernel subspace dimension.
    calc
      sigPos Q + Module.finrank ℝ W ≤ Module.finrank ℝ (Fin (n + 1) → ℝ) := by
        exact QuadraticForm.sigPos_add_finrank_le_of_nonpos (Q := Q) (V := W) hNonpos
      _ = n + 1 := by
        simp
  have hBudget :
      (Finset.univ.filter fun j =>
        t <
          (diagonalAddSmulVecMulVec_isHermitian d σ w).eigenvalues₀
            (Fin.cast (Fintype.card_fin (n + 1)).symm j)).card +
          Module.finrank ℝ W ≤
        n + 1 := by
    -- Rewrite the signature term into the visible strict-above threshold count.
    have hBudget' := hSigBudget
    rw [← hVisible] at hBudget'
    exact hBudget'
  have hSCard :
      S.ncard = (Finset.univ.filter fun j => d j ≤ t).card := by
    exact hiddenOrderedEigenvalueCount_eq_visibleCard (P := fun j : Fin (n + 1) => d j ≤ t)
  have hDiagTotal :
      (Finset.univ.filter fun j => t < d j).card +
          (Finset.univ.filter fun j => d j ≤ t).card =
        n + 1 := by
    -- The diagonal data also splits into strict-above and weakly-below threshold counts.
    simpa [not_lt] using
      (Finset.card_filter_add_card_filter_not
        (s := Finset.univ)
        (p := fun j : Fin (n + 1) => t < d j))
  have hDiagAbove :
      (Finset.univ.filter fun j => t < d j).card ≤ Fin.castSucc i := by
    -- The diagonal tuple contributes at most the predecessor index to the strict-above count.
    simpa [t] using diagonalStrictAboveCount_le (d := d) hd (Fin.castSucc i)
  have hDiagAboveSucc :
      (Finset.univ.filter fun j => t < d j).card + 1 ≤ i.succ := by
    simpa using Nat.succ_le_succ hDiagAbove
  have hUpdatedStrictVisible :
      (Finset.univ.filter fun j =>
        t <
          (diagonalAddSmulVecMulVec_isHermitian d σ w).eigenvalues₀
            (Fin.cast (Fintype.card_fin (n + 1)).symm j)).card =
        (Finset.univ.filter fun j =>
          d (Fin.castSucc i) <
            (diagonalAddSmulVecMulVec_isHermitian d σ w).eigenvalues₀
              (Fin.cast (Fintype.card_fin (n + 1)).symm j)).card := by
    simp [t]
  -- Combine the support-kernel dimension budget with the diagonal threshold partition to obtain
  -- the desired shifted strict-threshold bound.
  rw [hUpdatedStrictVisible] at hBudget
  omega


variable {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ}
variable (hA : A.IsHermitian) (u : Fin n → ℝ) {σ : ℝ}

/-- Chapter01 Theorem 1.2.17 (1): if `0 < σ`, then each ordered eigenvalue of `A` is bounded above
by the corresponding ordered eigenvalue of `A + σ • Matrix.vecMulVec u u`. -/
theorem eigenvalues_le_rankOneUpdate_eigenvalues_of_pos
    (hσ : 0 < σ) (i : Fin n) :
    hA.eigenvalues₀ (Fin.cast (Fintype.card_fin n).symm i) ≤
      (hA.add_smul_vecMulVec_self σ u).eigenvalues₀
        (Fin.cast (Fintype.card_fin n).symm i) :=
    by
  cases n with
  | zero =>
      exact Fin.elim0 i
  | succ m =>
      by_cases hu : u = 0
      · -- If the update vector vanishes, the rank-one correction is the zero matrix.
        subst hu
        simp
      · -- Route correction: the remaining case needs a PSD-monotonicity bridge for ordered
        -- eigenvalues, but the top index is already handled by the root-existence argument.
        let e : Fin (Fintype.card (Fin (m + 1))) ≃ Fin (m + 1) :=
          Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card (Fin (m + 1))))
        let v := (star (hA.eigenvectorUnitary : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ)) *ᵥ u
        let w : Fin (Fintype.card (Fin (m + 1))) → ℝ := v ∘ e
        have hChar :
            (A + σ • Matrix.vecMulVec u u).charpoly =
              (Matrix.diagonal hA.eigenvalues₀ + σ • Matrix.vecMulVec w w).charpoly := by
          simpa [e, v, w] using
            orderedEigenbasisRankOneUpdateCharpoly (hA := hA) (σ := σ) (u := u)
        obtain ⟨hcard, hModel⟩ :=
          orderedEigenvalues₀_eq_of_charpoly_eq_at
            (hB := hA.add_smul_vecMulVec_self σ u)
            (hC := diagonalAddSmulVecMulVec_isHermitian hA.eigenvalues₀ σ w)
            hChar
            (Fin.cast (Fintype.card_fin (m + 1)).symm i)
        -- Route correction: the transport step is now pointwise. The only missing ingredient is
        -- the same-index monotonicity theorem for the ordered diagonal-plus-rank-one model itself.
        rw [hModel]
        by_cases hi : i = 0
        · -- The top-eigenvalue case is already covered by the root-existence helper above.
          subst hi
          simpa using
            diagonalRankOneUpdate_top_eigenvalue_ge_top_cast
              (k := Fintype.card (Fin (m + 1)))
              (by simp [Fintype.card_fin])
              (d := hA.eigenvalues₀) (w := w) hA.eigenvalues₀_antitone hσ
        · let ii : Fin (Fintype.card (Fin (m + 1))) :=
            Fin.cast (Fintype.card_fin (m + 1)).symm i
          have hSelfCount :=
            diagonalSelfThresholdCount_lt
              (d := hA.eigenvalues₀) hA.eigenvalues₀_antitone ii
          have hModelCount :=
            diagonalRankOneUpdate_thresholdCount_ge_self
              (d := hA.eigenvalues₀) (w := w) hA.eigenvalues₀_antitone hσ ii
          -- The public theorem is now reduced to the single diagonal-model threshold-count lemma.
          simpa [ii] using
            diagonalRankOneUpdate_eigenvalue_ge_of_thresholdCount
              (d := hA.eigenvalues₀) (w := w) hA.eigenvalues₀_antitone ii
              (lt_of_lt_of_le hSelfCount hModelCount)

/-- Chapter01 Theorem 1.2.17 (3): if `σ < 0`, then each ordered eigenvalue of
`A + σ • Matrix.vecMulVec u u` is bounded above by the corresponding ordered eigenvalue of `A`. -/
theorem rankOneUpdate_eigenvalues_le_eigenvalues_of_neg
    (hσ : σ < 0) (i : Fin n) :
    (hA.add_smul_vecMulVec_self σ u).eigenvalues₀
        (Fin.cast (Fintype.card_fin n).symm i) ≤
      hA.eigenvalues₀ (Fin.cast (Fintype.card_fin n).symm i) :=
    by
  -- Rewrite the original matrix as a positive update of the negatively updated matrix.
  have hPos : 0 < -σ := by linarith
  have hStep :=
    eigenvalues_le_rankOneUpdate_eigenvalues_of_pos
      (hA := hA.add_smul_vecMulVec_self σ u) (u := u) (σ := -σ) hPos i
  -- The second update cancels the first one, so the comparison is with `A` again.
  simpa [show A + σ • Matrix.vecMulVec u u + (-σ) • Matrix.vecMulVec u u = A by
    rw [add_assoc, ← add_smul, add_neg_cancel, zero_smul, add_zero]] using hStep

end

section

/-- Helper for Chapter01 Theorem 1.2.17: a last-coordinate rank-one update disappears after taking
the `Fin.castSucc` principal submatrix. -/
private theorem lastCoordinateUpdatePrincipalCastSucc_eq
    {n : ℕ} (B : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ) (τ : ℝ) :
    (B + τ • Matrix.vecMulVec (Pi.single (Fin.last n) 1) (Pi.single (Fin.last n) 1)).submatrix
        Fin.castSucc Fin.castSucc =
      B.submatrix Fin.castSucc Fin.castSucc := by
  -- Restricting to `Fin.castSucc` removes the last coordinate, so the update term vanishes.
  ext i j
  simp [Matrix.submatrix_apply, Matrix.vecMulVec, Fin.castSucc_ne_last]

/-- Helper for Chapter01 Theorem 1.2.17: the `Fin.castSucc` principal submatrix of a diagonal
matrix is the diagonal matrix obtained by deleting the last diagonal entry. -/
private theorem diagonalPrincipalCastSucc_eq
    {n : ℕ} (d : Fin (n + 1) → ℝ) :
    (Matrix.diagonal d).submatrix Fin.castSucc Fin.castSucc =
      Matrix.diagonal (fun i : Fin n ↦ d (Fin.castSucc i)) := by
  -- Restricting a diagonal matrix to `Fin.castSucc` simply restricts the diagonal function.
  ext i j
  by_cases hij : i = j
  · subst hij
    simp [Matrix.submatrix_apply]
  · simp [Matrix.submatrix_apply, hij]

/-- Helper for Chapter01 Theorem 1.2.17: replacing the last row by the last basis vector extracts
the `Fin.castSucc` principal minor. -/
private theorem det_updateRow_last_single_eq_det_castSucc_submatrix
    {R : Type*} [CommRing R] {n : ℕ} (M : Matrix (Fin (n + 1)) (Fin (n + 1)) R) :
    (M.updateRow (Fin.last n) (Pi.single (Fin.last n) 1)).det =
      (M.submatrix Fin.castSucc Fin.castSucc).det := by
  -- Expand along the replaced last row; only the last-column cofactor survives.
  rw [Matrix.det_succ_row _ (Fin.last n)]
  rw [Finset.sum_eq_single (Fin.last n)]
  · rw [Matrix.submatrix_updateRow_succAbove]
    simp [Fin.succAbove_last]
  · intro j hj hne
    simp [hne]
  · intro h
    simp at h

/-- Helper for Chapter01 Theorem 1.2.17: the last-coordinate rank-one update changes the
characteristic matrix by a single last-row correction. -/
private theorem charmatrix_lastCoordinateUpdate_eq_updateRow
    {n : ℕ} (B : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ) (τ : ℝ) :
    Matrix.charmatrix
        (B + τ • Matrix.vecMulVec (Pi.single (Fin.last n) 1) (Pi.single (Fin.last n) 1)) =
      (Matrix.charmatrix B).updateRow (Fin.last n)
        ((Matrix.charmatrix B (Fin.last n)) +
          (-Polynomial.C τ) • Pi.single (Fin.last n) 1) := by
  ext i j
  by_cases hi : i = Fin.last n
  · subst hi
    by_cases hj : j = Fin.last n
    · -- The unique changed diagonal entry picks up the `-τ` correction.
      subst hj
      simp [Matrix.vecMulVec, sub_eq_add_neg, add_left_comm, add_comm]
    · -- Off-diagonal entries in the last row are unchanged because the update is diagonal.
      simp [Matrix.charmatrix_apply, Matrix.vecMulVec, hj, sub_eq_add_neg]
  · -- Rows away from the last coordinate are untouched by the update.
    simp [Matrix.updateRow_apply, hi, Matrix.charmatrix_apply, Matrix.vecMulVec, sub_eq_add_neg]

/-- Helper for Chapter01 Theorem 1.2.17: updating only the last diagonal entry subtracts the
principal `Fin.castSucc` characteristic polynomial. -/
private theorem charpoly_lastCoordinateUpdate
    {n : ℕ} (B : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ) (τ : ℝ) :
    (B + τ • Matrix.vecMulVec (Pi.single (Fin.last n) 1) (Pi.single (Fin.last n) 1)).charpoly =
      B.charpoly - Polynomial.C τ * (B.submatrix Fin.castSucc Fin.castSucc).charpoly := by
  -- Rewrite the updated characteristic matrix as a single last-row perturbation.
  rw [Matrix.charpoly, Matrix.charpoly, charmatrix_lastCoordinateUpdate_eq_updateRow]
  -- Linearize the determinant in that row, then identify the surviving cofactor.
  rw [Matrix.det_updateRow_add, Matrix.updateRow_eq_self, Matrix.det_updateRow_smul]
  rw [det_updateRow_last_single_eq_det_castSucc_submatrix]
  have hPrincipalCharmatrix :
      (Matrix.charmatrix B).submatrix Fin.castSucc Fin.castSucc =
        Matrix.charmatrix (B.submatrix Fin.castSucc Fin.castSucc) := by
    -- Deleting the last row and column commutes with forming the characteristic matrix.
    ext i j
    obtain rfl | hij := eq_or_ne i j
    · simp
    · simp [hij]
  rw [hPrincipalCharmatrix, Matrix.charpoly]
  ring

/-- Helper for Chapter01 Theorem 1.2.17: for a diagonal matrix, the last-coordinate rank-one
update changes the characteristic polynomial by subtracting the truncated diagonal characteristic
polynomial. -/
private theorem charpoly_diagonalLastCoordinateUpdate
    {n : ℕ} (d : Fin (n + 1) → ℝ) (τ : ℝ) :
    (Matrix.diagonal d +
        τ • Matrix.vecMulVec (Pi.single (Fin.last n) 1) (Pi.single (Fin.last n) 1)).charpoly =
      (Matrix.diagonal d).charpoly -
        Polynomial.C τ * (Matrix.diagonal (fun i : Fin n ↦ d (Fin.castSucc i))).charpoly := by
  -- Specialize the general last-coordinate characteristic-polynomial formula to the diagonal model.
  rw [charpoly_lastCoordinateUpdate]
  rw [diagonalPrincipalCastSucc_eq]

variable {n : ℕ} {A : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ}
variable (hA : A.IsHermitian) (u : Fin (n + 1) → ℝ) {σ : ℝ}

/-- Helper for Chapter01 Theorem 1.2.17: on `Fin (n + 1)`, the public `eigenvalues` indexing
is the ordered `eigenvalues₀` list reindexed by the hidden cardinality equivalence. -/
private theorem eigenvalues_eq_eigenvalues₀_reindex
    {n : ℕ} {A : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ} (hA : A.IsHermitian)
    (i : Fin (n + 1)) :
    hA.eigenvalues i =
      hA.eigenvalues₀ ((Fintype.equivOfCardEq (Fintype.card_fin _)).symm i) := by
  -- Expose the hidden reindexing once so later work can separate ordered and public indices.
  rfl

/-- Helper for Chapter01 Theorem 1.2.17: in the ordered `eigenvalues₀` indexing on
`Fin (n + 1)`, the predecessor position `Fin.castSucc i` comes before the successor position
`i.succ`. -/
private theorem orderedIndexCastSucc_le_orderedIndexSucc
    {n : ℕ} (i : Fin n) :
    Fin.cast (Fintype.card_fin (n + 1)).symm (Fin.castSucc i) ≤
      Fin.cast (Fintype.card_fin (n + 1)).symm i.succ := by
  -- This is the exact index comparison needed to invoke `eigenvalues₀_antitone`.
  simpa using Fin.castSucc_le_succ i

/-- Helper for Chapter01 Theorem 1.2.17: reindexing a `Fin n` index by `Fintype.card_fin` commutes
with taking the successor index. -/
private theorem cardFinCast_succ
    {n : ℕ} (i : Fin n) :
    (Fin.cast (Fintype.card_fin n).symm i).succ =
      Fin.cast (by simp) i.succ := by
  -- Both sides are definitionally the same successor in the hidden cardinality indexing.
  rfl

/-- Helper for Chapter01 Theorem 1.2.17: reindexing a `Fin n` index by `Fintype.card_fin` commutes
with the predecessor-side embedding `Fin.castSucc`. -/
private theorem cardFinCast_castSucc
    {n : ℕ} (i : Fin n) :
    Fin.castSucc (Fin.cast (Fintype.card_fin n).symm i) =
      Fin.cast (by simp) (Fin.castSucc i) := by
  -- This is the matching cast-normalization fact for the lower index in the shifted theorem.
  rfl

/-- Helper for Chapter01 Theorem 1.2.17: the hidden-cardinality predecessor index used in the
shifted theorem has the expected successor. -/
private theorem hiddenCardPredSucc_eq
    {n : ℕ} (i : Fin n) :
    let ii : Fin (Fintype.card (Fin (n + 1)) - 1) := Fin.cast (by simp) i
    ii.succ = Fin.cast (by simp) i.succ := by
  -- The hidden predecessor index is just `i`, so its successor is the canonical transported one.
  cases i
  rfl

/-- Helper for Chapter01 Theorem 1.2.17: the hidden-cardinality predecessor index used in the
shifted theorem has the expected `Fin.castSucc` image. -/
private theorem hiddenCardPredCastSucc_eq
    {n : ℕ} (i : Fin n) :
    let ii : Fin (Fintype.card (Fin (n + 1)) - 1) := Fin.cast (by simp) i
    Fin.castSucc ii = Fin.cast (by simp) (Fin.castSucc i) := by
  -- This is the matching cast-normalization fact for the lower index in the shifted theorem.
  cases i
  rfl

/-- Chapter01 Theorem 1.2.17 (2): if `0 < σ`, then every nonterminal ordered eigenvalue of
`A + σ • Matrix.vecMulVec u u` is bounded above by the preceding ordered eigenvalue of `A`. -/
theorem rankOneUpdate_eigenvalues_succ_le_eigenvalues_of_pos
    (hσ : 0 < σ) (i : Fin n) :
    (hA.add_smul_vecMulVec_self σ u).eigenvalues₀
        (Fin.cast (Fintype.card_fin (n + 1)).symm i.succ) ≤
      hA.eigenvalues₀
        (Fin.cast (Fintype.card_fin (n + 1)).symm (Fin.castSucc i)) :=
    by
  by_cases hu : u = 0
  · -- If the update vector vanishes, this reduces to the antitonicity of `eigenvalues₀`.
    subst hu
    simpa using
      (hA.eigenvalues₀_antitone
        (orderedIndexCastSucc_le_orderedIndexSucc i))
  · -- Route correction: the remaining case needs the basis-change normalization to a
    -- diagonal-plus-rank-one model. The ordered-index bookkeeping needed for the zero branch is
    -- already isolated in `orderedIndexCastSucc_le_orderedIndexSucc`.
    let e : Fin (Fintype.card (Fin (n + 1))) ≃ Fin (n + 1) :=
      Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card (Fin (n + 1))))
    let v := (star (hA.eigenvectorUnitary : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ)) *ᵥ u
    let w : Fin (Fintype.card (Fin (n + 1))) → ℝ := v ∘ e
    have hChar :
        (A + σ • Matrix.vecMulVec u u).charpoly =
          (Matrix.diagonal hA.eigenvalues₀ + σ • Matrix.vecMulVec w w).charpoly := by
      simpa [e, v, w] using
        orderedEigenbasisRankOneUpdateCharpoly (hA := hA) (σ := σ) (u := u)
    obtain ⟨hcard, hModel⟩ :=
      orderedEigenvalues₀_eq_of_charpoly_eq_at
        (hB := hA.add_smul_vecMulVec_self σ u)
        (hC := diagonalAddSmulVecMulVec_isHermitian hA.eigenvalues₀ σ w)
        hChar
        (Fin.cast (Fintype.card_fin (n + 1)).symm i.succ)
    have hcardEq :
        hcard = (Fintype.card_fin (Fintype.card (Fin (n + 1)))).symm := by
      apply Subsingleton.elim
    cases hcardEq
    -- Route correction: the transport step is now pointwise. The remaining blocker is the shifted
    -- interlacing inequality for the ordered diagonal-plus-rank-one model.
    rw [hModel]
    let d' : Fin (n + 1) → ℝ := fun j =>
      hA.eigenvalues₀ (Fin.cast (Fintype.card_fin (n + 1)).symm j)
    let w' : Fin (n + 1) → ℝ := fun j =>
      w (Fin.cast (Fintype.card_fin (n + 1)).symm j)
    have hd' : Antitone d' := by
      intro a b hab
      exact hA.eigenvalues₀_antitone (by simpa using hab)
    have hCount :=
      diagonalRankOneUpdate_strictAboveCount_le_succ
        (d := d') (w := w') hd' hσ i
    have hVisibleEval :
        (diagonalAddSmulVecMulVec_isHermitian d' σ w').eigenvalues₀
            (Fin.cast (Fintype.card_fin (n + 1)).symm i.succ) ≤
          d' (Fin.castSucc i) := by
      -- First close the visible diagonal-model inequality produced by the threshold-count lemma.
      exact
        diagonalRankOneUpdate_eigenvalue_succ_le_of_thresholdCount
          (d := d') (w := w') hd' i hCount
    let eVisible : Fin (Fintype.card (Fin (n + 1))) ≃ Fin (n + 1) :=
      { toFun := Fin.cast (Fintype.card_fin (n + 1))
        invFun := Fin.cast (Fintype.card_fin (n + 1)).symm
        left_inv := by
          intro j
          simp
        right_inv := by
          intro j
          simp }
    have hwVisible : w' ∘ eVisible = w := by
      funext j
      simp [w', eVisible]
    have hReindex :
        Matrix.reindex eVisible eVisible
            (Matrix.diagonal hA.eigenvalues₀ + σ • Matrix.vecMulVec w w) =
          Matrix.diagonal d' + σ • Matrix.vecMulVec w' w' := by
      -- Rewrite the hidden-cardinality diagonal model into the visible `Fin (n + 1)` spelling.
      calc
        Matrix.reindex eVisible eVisible
            (Matrix.diagonal hA.eigenvalues₀ + σ • Matrix.vecMulVec w w) =
          Matrix.reindex eVisible eVisible
            (Matrix.diagonal hA.eigenvalues₀ +
              σ • Matrix.vecMulVec (w' ∘ eVisible) (w' ∘ eVisible)) := by
          rw [hwVisible]
        _ =
            Matrix.diagonal (hA.eigenvalues₀ ∘ eVisible.symm) +
              σ • Matrix.vecMulVec w' w' := by
          exact
            reindexDiagonalAddSmulVecMulVec
              (e := eVisible) (d := hA.eigenvalues₀) (v := w') (σ := σ)
        _ = Matrix.diagonal d' + σ • Matrix.vecMulVec w' w' := by
          rfl
    have hVisibleChar :
        (Matrix.diagonal hA.eigenvalues₀ + σ • Matrix.vecMulVec w w).charpoly =
          (Matrix.diagonal d' + σ • Matrix.vecMulVec w' w').charpoly := by
      -- Characteristic polynomials are invariant under this index reordering.
      calc
        (Matrix.diagonal hA.eigenvalues₀ + σ • Matrix.vecMulVec w w).charpoly =
            (Matrix.reindex eVisible eVisible
              (Matrix.diagonal hA.eigenvalues₀ + σ • Matrix.vecMulVec w w)).charpoly := by
          symm
          rw [Matrix.charpoly_reindex]
        _ = (Matrix.diagonal d' + σ • Matrix.vecMulVec w' w').charpoly := by
          rw [hReindex]
    obtain ⟨hcardVisible, hVisiblePoint⟩ :=
      orderedEigenvalues₀_eq_of_charpoly_eq_at
        (hB := diagonalAddSmulVecMulVec_isHermitian hA.eigenvalues₀ σ w)
        (hC := diagonalAddSmulVecMulVec_isHermitian d' σ w')
        hVisibleChar
        (Fin.cast (by simp) i.succ)
    have hcardVisibleEq :
        hcardVisible =
          (by simp :
            Fintype.card (Fin (Fintype.card (Fin (n + 1)))) = Fintype.card (Fin (n + 1))) := by
      apply Subsingleton.elim
    cases hcardVisibleEq
    -- After transporting across the explicit reindexing, the visible diagonal-model conclusion is
    -- exactly the hidden model appearing after `rw [hModel]`.
    have hFinalHidden :
        (diagonalAddSmulVecMulVec_isHermitian hA.eigenvalues₀ σ w).eigenvalues₀
            (Fin.cast (by simp) i.succ) ≤
          hA.eigenvalues₀ (Fin.cast (Fintype.card_fin (n + 1)).symm (Fin.castSucc i)) := by
      calc
        (diagonalAddSmulVecMulVec_isHermitian hA.eigenvalues₀ σ w).eigenvalues₀
            (Fin.cast (by simp) i.succ) =
          (diagonalAddSmulVecMulVec_isHermitian d' σ w').eigenvalues₀
            (Fin.cast (by simp) i.succ) := by
          simpa using hVisiblePoint
        _ ≤ d' (Fin.castSucc i) := by
          simpa using hVisibleEval
        _ = hA.eigenvalues₀ (Fin.cast (Fintype.card_fin (n + 1)).symm (Fin.castSucc i)) := by
          rfl
    simpa using hFinalHidden

/-- Chapter01 Theorem 1.2.17 (4): if `σ < 0`, then every nonterminal ordered eigenvalue of `A` is
bounded above by the preceding ordered eigenvalue of `A + σ • Matrix.vecMulVec u u`. -/
theorem eigenvalues_succ_le_rankOneUpdate_eigenvalues_of_neg
    (hσ : σ < 0) (i : Fin n) :
    hA.eigenvalues₀
        (Fin.cast (Fintype.card_fin (n + 1)).symm i.succ) ≤
      (hA.add_smul_vecMulVec_self σ u).eigenvalues₀
        (Fin.cast (Fintype.card_fin (n + 1)).symm (Fin.castSucc i)) :=
    by
  -- Rewrite the original matrix as a positive update of the negatively updated matrix.
  have hPos : 0 < -σ := by linarith
  have hStep :=
    rankOneUpdate_eigenvalues_succ_le_eigenvalues_of_pos
      (hA := hA.add_smul_vecMulVec_self σ u) (u := u) (σ := -σ) hPos i
  -- The second update cancels the first one, leaving the original Hermitian matrix.
  simpa [show A + σ • Matrix.vecMulVec u u + (-σ) • Matrix.vecMulVec u u = A by
    rw [add_assoc, ← add_smul, add_neg_cancel, zero_smul, add_zero]] using hStep

end
