/-
Authors: Yankun Wang
-/

module

public import Mathlib.LinearAlgebra.Matrix.ToLin
public import Mathlib.Algebra.BigOperators.Pi
public import Mathlib.RingTheory.AdjoinRoot
public import Mathlib.RingTheory.Polynomial.UniqueFactorization
public import Mathlib.Algebra.Module.Submodule.Ker
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch20.Algorithm_20_6_1_B1
import all AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch20.Algorithm_20_6_1_B1
public import Mathlib.FieldTheory.Finite.Basic

/-! Actual Berlekamp Frobenius-minus-identity and its row coordinate
transport. The source row is the coordinate vector of rho on the basis
element. Its subtraction of one is already built into rho. -/

open Module Polynomial

public section

universe u v w

namespace Berlekamp

variable {F : Type u} [Field F]

noncomputable def b1Matrix {E : Type v} [AddCommGroup E] [Module F E] {ι : Type w} [Fintype ι]
    [DecidableEq ι] (S : Basis ι F E) (ρ : E →ₗ[F] E) : Matrix ι ι F :=
  LinearMap.toMatrix S S ρ

theorem b1Matrix_apply {E : Type v} [AddCommGroup E] [Module F E] {ι : Type w} [Fintype ι]
    [DecidableEq ι] (S : Basis ι F E) (ρ : E →ₗ[F] E) (i j : ι) :
    b1Matrix S ρ i j = S.repr (ρ (S j)) i :=
  by
    unfold b1Matrix
    exact LinearMap.toMatrix_apply S S ρ i j

noncomputable def b1MatrixRow {E : Type v} [AddCommGroup E] [Module F E] {ι : Type w} [Fintype ι]
    [DecidableEq ι] (S : Basis ι F E) (ρ : E →ₗ[F] E) (i : ι) : ι → F :=
  fun j ↦ b1Matrix S ρ j i

theorem b1MatrixRow_apply {E : Type v} [AddCommGroup E] [Module F E] {ι : Type w}
    [Fintype ι] [DecidableEq ι] (S : Basis ι F E) (ρ : E →ₗ[F] E) (i j : ι) :
    b1MatrixRow S ρ i j = S.repr (ρ (S i)) j := by
      unfold b1MatrixRow b1Matrix
      exact LinearMap.toMatrix_apply S S ρ j i

theorem b1Matrix_rowNullSpace {E : Type v} [AddCommGroup E] [Module F E] {ι : Type w} [Fintype ι]
    [DecidableEq ι] (S : Basis ι F E) (ρ : E →ₗ[F] E) (K : Submodule F E)
    (hK : K = LinearMap.ker ρ) :
    ((LinearMap.ker (Matrix.toLin' (b1Matrix S ρ)) : Submodule F (ι → F)) : Set (ι → F))
      = Finsupp.equivFunOnFinite '' (S.repr '' (K : Set E)) :=
  by
    subst K
    have hlin (x : E) :
        Matrix.toLin' (b1Matrix S ρ) (Finsupp.equivFunOnFinite (S.repr x)) =
          Finsupp.equivFunOnFinite (S.repr (ρ x)) := by
      unfold b1Matrix
      rw [Matrix.toLin'_apply]
      exact LinearMap.toMatrix_mulVec_repr S S ρ x
    ext v
    constructor
    · intro hv
      let x := S.repr.symm (Finsupp.equivFunOnFinite.symm v)
      have he : Finsupp.equivFunOnFinite (S.repr x) = v := by simp [x]
      have hm := hlin x
      rw [he] at hm
      have hzero : Matrix.toLin' (b1Matrix S ρ) v = 0 := hv
      rw [hzero] at hm
      have hz : ρ x = 0 := by
        apply S.repr.injective
        apply Finsupp.equivFunOnFinite.injective
        rw [map_zero]
        exact hm.symm
      exact ⟨S.repr x, ⟨x, LinearMap.mem_ker.mpr hz, rfl⟩, he⟩
    · rintro ⟨_, ⟨x, hx, rfl⟩, rfl⟩
      have hz : ρ x = 0 := hx
      exact (hlin x).trans (by rw [hz, map_zero] <;> rfl)

noncomputable def b1Output {E : Type v} [AddCommGroup E] [Module F E] {ι : Type w} [Fintype ι]
    (S : Basis ι F E) (r : ℕ) (v : Fin r → ι → F) : Fin r → E :=
  fun i ↦ S.repr.symm (Finsupp.equivFunOnFinite.symm (v i))

noncomputable def b1RunOutput (f : F[X]) (α : AdjoinRoot f) {ι : Type} [Fintype ι]
    (S : Basis ι F (AdjoinRoot f)) (ℓ : ℕ) : Fin ℓ → AdjoinRoot f :=
  b1Output S ℓ fun m ↦ Finsupp.equivFunOnFinite (S.repr (b1Run f α ℓ m))

theorem b1Output_repr {E : Type v} [AddCommGroup E] [Module F E] {ι : Type w} [Fintype ι]
    (S : Basis ι F E) (r : ℕ) (v : Fin r → ι → F) (i : Fin r) :
    S.repr (b1Output S r v i) = Finsupp.equivFunOnFinite.symm (v i) :=
  by
    unfold b1Output
    exact LinearEquiv.apply_symm_apply _ _

theorem b1Output_span {E : Type v} [AddCommGroup E] [Module F E] {ι : Type w} [Fintype ι]
    [DecidableEq ι] (S : Basis ι F E) (ρ : E →ₗ[F] E) (r : ℕ) (v : Fin r → ι → F)
    (hv : ∀ i, (Matrix.toLin' (b1Matrix S ρ)) (v i) = 0) :
    Submodule.span F (Set.range (b1Output S r v)) ≤ LinearMap.ker ρ :=
  by
    have hlin (x : E) :
        Matrix.toLin' (b1Matrix S ρ) (Finsupp.equivFunOnFinite (S.repr x)) =
          Finsupp.equivFunOnFinite (S.repr (ρ x)) := by
      unfold b1Matrix
      rw [Matrix.toLin'_apply]
      exact LinearMap.toMatrix_mulVec_repr S S ρ x
    apply Submodule.span_le.mpr
    rintro _ ⟨i, rfl⟩
    apply LinearMap.mem_ker.mpr
    have he : Finsupp.equivFunOnFinite (S.repr (b1Output S r v i)) = v i := by
      unfold b1Output
      simp only [LinearEquiv.apply_symm_apply, Equiv.apply_symm_apply]
    have hm := hlin (b1Output S r v i)
    rw [he, hv i] at hm
    apply S.repr.injective
    apply Finsupp.equivFunOnFinite.injective
    rw [map_zero]
    exact hm.symm

noncomputable def b1Rho [Fintype F] (f : F[X]) (_q : ℕ) :
    AdjoinRoot f →ₗ[F] AdjoinRoot f :=
  (FiniteField.frobeniusAlgHom F (AdjoinRoot f)).toLinearMap - LinearMap.id

theorem b1Rho_apply [Fintype F] (f : F[X]) (q : ℕ)
    (hq : q = Fintype.card F) (x : AdjoinRoot f) :
    b1Rho f q x = x ^ q - x := by
      subst q
      simp [b1Rho]

theorem b1MatrixRow_eq_b1RowCoeff {ι : Type} [Fintype ι] [DecidableEq ι]
    (f : F[X]) (S : Basis ι F (AdjoinRoot f)) (ρ : AdjoinRoot f →ₗ[F] AdjoinRoot f) (i : ι) :
    b1MatrixRow S ρ i = b1RowOf f S (ρ (S i) + S i) i := by
      funext j
      rw [b1MatrixRow_apply]
      by_cases h : j = i
      · subst j
        simp only [b1RowOf, Function.update_self, map_add, Basis.repr_self]
        change S.repr (ρ (S i)) i = ((S.repr (ρ (S i)) + Finsupp.single i 1 : ι →₀ F) i) - 1
        simp
      · simp only [b1RowOf, Function.update_of_ne h, map_add, Basis.repr_self]
        change S.repr (ρ (S i)) j = ((S.repr (ρ (S i)) + Finsupp.single i 1 : ι →₀ F) j)
        simp [Finsupp.single_apply, h, Ne.symm h]

theorem b1TableOf_eq_b1MatrixRow {ι : Type} [Fintype ι] [DecidableEq ι]
    (f : F[X]) (S : Basis ι F (AdjoinRoot f)) (ρ : AdjoinRoot f →ₗ[F] AdjoinRoot f) (ℓ : ℕ)
    (q : ℕ) (i : ι) (m : Fin ℓ) (hρ : ρ (S i) + S i = (xiPow f q) ^ (m : ℕ)) :
    b1TableOf f S (xiPow f q) ℓ i m = b1MatrixRow S ρ i := by
      rw [b1MatrixRow_eq_b1RowCoeff, hρ, ← b1Run_xiPow f q ℓ m]
      rfl

theorem b1Run_rho (f : F[X]) (q : ℕ) (ℓ : ℕ) (m : Fin ℓ) :
    b1Run f (xiPow f q) ℓ m = (xiPow f q) ^ (m : ℕ) := by
      exact b1Run_xiPow f q ℓ m

end Berlekamp

end
