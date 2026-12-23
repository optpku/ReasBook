/-
Authors: Chenyi Li, Wanli Ma, Zichen Wang
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: optpku/ReasBook@f9674e6420188b5921fdbff7917aaf0e10cfa8a0:ReasBook/Books/OptimizationTheoryAndMethods_SunYuan_2006/README.md (Contributors).
-/

module

public import Mathlib.Analysis.Matrix.Spectrum

public section

open Matrix

noncomputable section

/-- Hermitian matrices with the same characteristic polynomial have the same ordered
`eigenvalues₀` list. -/
lemma orderedEigenvalues0ListEq_of_charpolyEq
    {m k : Type*} [Fintype m] [Fintype k] [DecidableEq m] [DecidableEq k]
    {B : Matrix m m ℝ} {C : Matrix k k ℝ}
    (hB : B.IsHermitian) (hC : C.IsHermitian) (hChar : B.charpoly = C.charpoly) :
    List.ofFn hB.eigenvalues₀ = List.ofFn hC.eigenvalues₀ := by
  rw [← hB.sort_roots_charpoly_eq_eigenvalues₀,
    ← hC.sort_roots_charpoly_eq_eigenvalues₀, hChar]

/-- A characteristic-polynomial identity gives pointwise equality of the ordered `eigenvalues₀`
after the canonical card transport. -/
lemma orderedEigenvalues0_eq_of_charpolyEq_at
    {m k : Type*} [Fintype m] [Fintype k] [DecidableEq m] [DecidableEq k]
    {B : Matrix m m ℝ} {C : Matrix k k ℝ}
    (hB : B.IsHermitian) (hC : C.IsHermitian) (hChar : B.charpoly = C.charpoly)
    (i : Fin (Fintype.card m)) :
    ∃ hcard : Fintype.card m = Fintype.card k,
      hB.eigenvalues₀ i = hC.eigenvalues₀ (Fin.cast hcard i) := by
  let hSigma :
      (⟨Fintype.card m, hB.eigenvalues₀⟩ : Σ ii, Fin ii → ℝ) =
        ⟨Fintype.card k, hC.eigenvalues₀⟩ := by
    rw [← List.ofFn_inj']
    exact orderedEigenvalues0ListEq_of_charpolyEq hB hC hChar
  obtain ⟨hcard, hfun⟩ := Fin.sigma_eq_iff_eq_comp_cast.mp hSigma
  refine ⟨hcard, ?_⟩
  simpa [Function.comp] using congrFun hfun i
