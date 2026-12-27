/-
Copyright (c) 2026 Yankun Wang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yankun Wang
-/
module

public import NumberFields_Keune_2023.Ch20.Notation_20_57_CompletionProduct
public import NumberFields_Keune_2023.Ch10.Remark_10_115
public import NumberFields_Keune_2023.Ch10.Remark_10_116
public import Mathlib.NumberTheory.NumberField.Completion.FinitePlace
public import Mathlib.LinearAlgebra.Charpoly.BaseChange
public import Mathlib.LinearAlgebra.Matrix.Block
public import Mathlib.RingTheory.Norm.Basic
public import Mathlib.RingTheory.Trace.Basic

/-! # Corollary 10.47 · Keune, *Number Fields* -/

@[expose] public section

open scoped BigOperators
open NumberField IsDedekindDomain

universe u

namespace NumberField.HeightOneSpectrum

open scoped TensorProduct

/-- Extension of scalars preserves the norm and trace of the original element. -/
theorem norm_trace_baseChange {K F L : Type*} [Field K] [Field F] [Field L]
    [Algebra K F] [Algebra K L] [FiniteDimensional K L] (x : L) :
    Algebra.norm F ((1 : F) ⊗ₜ[K] x) = algebraMap K F (Algebra.norm K x) ∧
    Algebra.trace F (F ⊗[K] L) ((1 : F) ⊗ₜ[K] x) = algebraMap K F (Algebra.trace K L x) := by
  have h : Algebra.lmul F (F ⊗[K] L) ((1 : F) ⊗ₜ[K] x) =
      (Algebra.lmul K L x).baseChange F := by
    apply TensorProduct.AlgebraTensorModule.ext
    intro a b
    simp [Algebra.TensorProduct.tmul_mul_tmul]
  simp only [Algebra.norm_apply, Algebra.trace_apply, h, LinearMap.det_baseChange,
    LinearMap.trace_baseChange, and_self]

/-- Multiplication on a finite product is block diagonal in the union of factor bases. -/
private theorem leftMulMatrix_pi_basis {F I : Type*} [Field F] [Fintype I] [DecidableEq I]
    {L : I → Type*} [∀ i, Field (L i)] [∀ i, Algebra F (L i)]
    {J : I → Type*} [∀ i, Fintype (J i)] [∀ i, DecidableEq (J i)]
    (b : ∀ i, Module.Basis (J i) F (L i)) (x : ∀ i, L i) :
    Algebra.leftMulMatrix (Pi.basis b) x =
      Matrix.blockDiagonal' (fun i ↦ Algebra.leftMulMatrix (b i) (x i)) := by
  ext ⟨i, a⟩ ⟨j, c⟩
  by_cases h : i = j
  · subst j
    simp [Algebra.leftMulMatrix_apply, LinearMap.toMatrix_apply]
  · simp [Algebra.leftMulMatrix_apply, LinearMap.toMatrix_apply,
      Matrix.blockDiagonal'_apply_ne _ _ _ h, Pi.single_eq_of_ne h]

/-- Norm and trace on a finite product are respectively the product and sum on its factors. -/
theorem norm_trace_pi_finite {F I : Type*} [Field F] [Fintype I]
    {L : I → Type*} [∀ i, Field (L i)] [∀ i, Algebra F (L i)]
    [∀ i, FiniteDimensional F (L i)] (x : ∀ i, L i) :
    Algebra.norm F x = ∏ i, Algebra.norm F (x i) ∧
      Algebra.trace F (∀ i, L i) x = ∑ i, Algebra.trace F (L i) (x i) := by
  classical
  letI : LinearOrder I := (Fintype.equivFin I).linearOrder
  let J := fun i ↦ Module.Free.ChooseBasisIndex F (L i)
  let b := fun i ↦ Module.Free.chooseBasis F (L i)
  let A := fun i ↦ Algebra.leftMulMatrix (b i) (x i)
  have blocks := leftMulMatrix_pi_basis b x
  constructor
  · rw [Algebra.norm_eq_matrix_det (Pi.basis b), blocks,
      (Matrix.blockTriangular_blockDiagonal' A).det_fintype]
    apply Finset.prod_congr rfl
    intro i _
    let e : J i ≃ {a : Sigma J // a.1 = i} :=
      { toFun := fun a ↦ ⟨⟨i, a⟩, rfl⟩
        invFun := fun ⟨⟨_, a⟩, h⟩ ↦ h ▸ a
        left_inv := fun _ ↦ rfl
        right_inv := by rintro ⟨⟨_, a⟩, rfl⟩; rfl }
    rw [Algebra.norm_eq_matrix_det (b i), ← Matrix.det_reindex_self e.symm]
    congr 1
    ext a c
    change Matrix.blockDiagonal' A ⟨i, a⟩ ⟨i, c⟩ = _
    exact Matrix.blockDiagonal'_apply_eq A i a c
  · rw [Algebra.trace_eq_matrix_trace (Pi.basis b), blocks, Matrix.trace_blockDiagonal']
    exact Finset.sum_congr rfl fun i _ ↦ (Algebra.trace_eq_matrix_trace (b i) (x i)).symm

/-- Under the tensor-product decomposition, trace and norm factor over the components. -/
theorem norm_trace_of_tensor_decomposition {K F L I : Type*} [Field K] [Field F] [Field L]
    [Algebra K F] [Algebra K L] [FiniteDimensional K L] [Fintype I]
    {E : I → Type*} [∀ i, Field (E i)] [∀ i, Algebra F (E i)]
    [∀ i, FiniteDimensional F (E i)] (e : (F ⊗[K] L) ≃ₐ[F] (∀ i, E i)) (x : L) :
    algebraMap K F (Algebra.norm K x) = ∏ i, Algebra.norm F (e ((1 : F) ⊗ₜ[K] x) i) ∧
    algebraMap K F (Algebra.trace K L x) =
      ∑ i, Algebra.trace F (E i) (e ((1 : F) ⊗ₜ[K] x) i) := by
  obtain ⟨hn, ht⟩ := norm_trace_baseChange (K := K) (F := F) x
  obtain ⟨hn', ht'⟩ := norm_trace_pi_finite (F := F) (e ((1 : F) ⊗ₜ[K] x))
  exact ⟨hn.symm.trans ((Algebra.norm_eq_of_algEquiv e _).symm.trans hn'),
    ht.symm.trans ((Algebra.trace_eq_of_algEquiv e _).symm.trans ht')⟩

theorem norm_trace_eq_adicCompletion_prod_sum
    (K L : Type u) [Field K] [Field L] [NumberField K] [NumberField L] [Algebra K L]
    (𝔭 : HeightOneSpectrum (𝓞 K)) [Fintype (completionPrimesAbove K L 𝔭)]
    [∀ 𝔮 : completionPrimesAbove K L 𝔭, Algebra (𝔭.adicCompletion K) (𝔮.1.adicCompletion L)]
    [∀ 𝔮 : completionPrimesAbove K L 𝔭, ContinuousSMul (𝔭.adicCompletion K) (𝔮.1.adicCompletion L)]
    [∀ 𝔮 : completionPrimesAbove K L 𝔭, IsScalarTower K (𝔭.adicCompletion K) (𝔮.1.adicCompletion L)]
    (α : L) :
    (algebraMap K (𝔭.adicCompletion K) (Algebra.norm K α) =
      ∏ 𝔮 : completionPrimesAbove K L 𝔭,
        Algebra.norm (𝔭.adicCompletion K) (algebraMap L (𝔮.1.adicCompletion L) α)) ∧
    (algebraMap K (𝔭.adicCompletion K) (Algebra.trace K L α) =
      ∑ 𝔮 : completionPrimesAbove K L 𝔭,
        Algebra.trace (𝔭.adicCompletion K) (𝔮.1.adicCompletion L)
          (algebraMap L (𝔮.1.adicCompletion L) α)) := by
  let e := adicCompletionCompletionEquiv K L 𝔭
  let Φ := adicCompletionCompletionMap K L 𝔭
  letI : Module.Finite (𝔭.adicCompletion K) (∀ 𝔮 : completionPrimesAbove K L 𝔭, 𝔮.1.adicCompletion L) :=
    Module.Finite.of_surjective Φ.toLinearMap e.surjective
  letI (𝔮 : completionPrimesAbove K L 𝔭) : Module.Finite (𝔭.adicCompletion K) (𝔮.1.adicCompletion L) :=
    Module.Finite.of_surjective
      (LinearMap.proj 𝔮 : (∀ r : completionPrimesAbove K L 𝔭, r.1.adicCompletion L) →ₗ[𝔭.adicCompletion K] 𝔮.1.adicCompletion L)
      (LinearMap.proj_surjective 𝔮)
  have h := norm_trace_of_tensor_decomposition (K := K) (L := L) e α
  have ht (𝔮 : completionPrimesAbove K L 𝔭) :
      e ((1 : 𝔭.adicCompletion K) ⊗ₜ[K] α) 𝔮 = algebraMap L (𝔮.1.adicCompletion L) α := by
    change adicCompletionCompletionMap K L 𝔭 (1 ⊗ₜ[K] α) 𝔮 = _
    change algebraMap (𝔭.adicCompletion K) (𝔮.1.adicCompletion L) 1 *
      algebraMap L (𝔮.1.adicCompletion L) α = _
    rw [map_one, one_mul]
  simpa only [ht] using h

theorem norm_trace_eq_adicCompletion_prod_sum_dedekind
    {R S K L : Type*} [CommRing R] [CommRing S] [IsDedekindDomain R] [IsDedekindDomain S]
    [Field K] [Field L] [Algebra R S] [Algebra R K] [IsFractionRing R K]
    [Algebra S L] [IsFractionRing S L] [Algebra K L] [Algebra R L]
    [IsScalarTower R K L] [IsScalarTower R S L] [FiniteDimensional K L]
    [Algebra.IsSeparable K L] [IsIntegralClosure S R L]
    (𝔭 : HeightOneSpectrum R)
    [∀ 𝔮 : primesAboveDedekind S 𝔭,
      Algebra (𝔭.adicCompletion K) (𝔮.1.adicCompletion L)]
    [∀ 𝔮 : primesAboveDedekind S 𝔭,
      ContinuousSMul (𝔭.adicCompletion K) (𝔮.1.adicCompletion L)]
    [∀ 𝔮 : primesAboveDedekind S 𝔭,
      IsScalarTower K (𝔭.adicCompletion K) (𝔮.1.adicCompletion L)]
    [Fintype (primesAboveDedekind S 𝔭)]
    (α : L) :
    (algebraMap K (𝔭.adicCompletion K) (Algebra.norm K α) =
      ∏ 𝔮 : primesAboveDedekind S 𝔭,
        Algebra.norm (𝔭.adicCompletion K) (algebraMap L (𝔮.1.adicCompletion L) α)) ∧
    (algebraMap K (𝔭.adicCompletion K) (Algebra.trace K L α) =
      ∑ 𝔮 : primesAboveDedekind S 𝔭,
        Algebra.trace (𝔭.adicCompletion K) (𝔮.1.adicCompletion L)
          (algebraMap L (𝔮.1.adicCompletion L) α)) := by
  let Φ := adicCompletionMapDedekind (S := S) (K := K) (L := L) 𝔭
  let e := AlgEquiv.ofBijective Φ (adicCompletionMapDedekind_bijective (S := S) (K := K) (L := L) 𝔭)
  letI : Module.Finite (𝔭.adicCompletion K) (∀ 𝔮 : primesAboveDedekind S 𝔭, 𝔮.1.adicCompletion L) :=
    Module.Finite.of_surjective Φ.toLinearMap e.surjective
  letI (𝔮 : primesAboveDedekind S 𝔭) : Module.Finite (𝔭.adicCompletion K) (𝔮.1.adicCompletion L) :=
    Module.Finite.of_surjective
      (LinearMap.proj 𝔮 : (∀ r : primesAboveDedekind S 𝔭, r.1.adicCompletion L) →ₗ[𝔭.adicCompletion K] 𝔮.1.adicCompletion L)
      (LinearMap.proj_surjective 𝔮)
  have h := norm_trace_of_tensor_decomposition (K := K) (F := 𝔭.adicCompletion K) (L := L) e α
  have ht (𝔮 : primesAboveDedekind S 𝔭) :
      e ((1 : 𝔭.adicCompletion K) ⊗ₜ[K] α) 𝔮 = algebraMap L (𝔮.1.adicCompletion L) α := by
    change algebraMap (𝔭.adicCompletion K) (𝔮.1.adicCompletion L) 1 *
      algebraMap L (𝔮.1.adicCompletion L) α = _
    rw [map_one, one_mul]
  simpa only [ht] using h

end NumberField.HeightOneSpectrum
