/-
Authors: Yankun Wang
-/

module
public import Mathlib.RingTheory.AdjoinRoot
public import Mathlib.FieldTheory.Finite.Basic
public import Mathlib.Algebra.Algebra.Subalgebra.Lattice
public import Mathlib.LinearAlgebra.Matrix.ToLin
@[expose] public section
open Polynomial Matrix
namespace ANTLocal.Ch20.Berlekamp
private theorem add_pow_card_adjoinRoot {F : Type*} [Field F] [Fintype F]
    (f : F[X]) (a b : AdjoinRoot f) :
    (a + b) ^ Fintype.card F = a ^ Fintype.card F + b ^ Fintype.card F := by
  obtain ⟨p, hp, n, prime, card⟩ := FiniteField.card' (K := F)
  letI : CharP F p := hp
  letI : Fact p.Prime := ⟨prime⟩
  obtain ⟨u, rfl⟩ := AdjoinRoot.mk_surjective a
  obtain ⟨v, rfl⟩ := AdjoinRoot.mk_surjective b
  have h : (u + v) ^ (p ^ (n : ℕ)) = u ^ (p ^ (n : ℕ)) + v ^ (p ^ (n : ℕ)) :=
    map_add (iterateFrobenius F[X] p n) u v
  simpa only [card, map_add, map_pow] using congrArg (AdjoinRoot.mk f) h

noncomputable def rho {F : Type*} [Field F] [Fintype F] (f : F[X]) :
    Module.End F (AdjoinRoot f) where
  toFun a := a ^ (Fintype.card F) - a
  map_add' a b := by rw [add_pow_card_adjoinRoot]; abel
  map_smul' c a := by
    simp only [Algebra.smul_def, RingHom.id_apply, mul_pow]
    rw [← map_pow, FiniteField.pow_card, mul_sub]

noncomputable def fixedSubalgebra {F : Type*} [Field F] [Fintype F] (f : F[X]) :
    Subalgebra F (AdjoinRoot f) where
  carrier := {a | a ^ (Fintype.card F) = a}
  zero_mem' := zero_pow Fintype.card_ne_zero
  one_mem' := one_pow _
  add_mem' := by
    intro a b ha hb
    change a ^ Fintype.card F = a at ha
    change b ^ Fintype.card F = b at hb
    change (a + b) ^ Fintype.card F = a + b
    rw [add_pow_card_adjoinRoot, ha, hb]
  mul_mem' := by
    intro a b ha hb
    change a ^ Fintype.card F = a at ha
    change b ^ Fintype.card F = b at hb
    change (a * b) ^ Fintype.card F = a * b
    rw [mul_pow, ha, hb]
  algebraMap_mem' := by
    intro a
    change (algebraMap F (AdjoinRoot f) a) ^ Fintype.card F = _
    rw [← map_pow, FiniteField.pow_card]

noncomputable def matrixQ {F : Type*} [Field F] [Fintype F] (f : F[X]) :
    Matrix (Fin f.natDegree) (Fin f.natDegree) F :=
  fun i j ↦ ((X^(Fintype.card F*i.val)-X^i.val)%ₘ f).coeff j.val
theorem fixed_kernel {F : Type*} [Field F] [Fintype F] (f : F[X]) :
    (fixedSubalgebra f).toSubmodule=LinearMap.ker (rho f) := by sorry
theorem row_matrix_in_polynomial_basis {F : Type*} [Field F] [Fintype F]
    (f : F[X]) (hf : f.Monic) (hdegree : 0 < f.natDegree) :
    ∃ b : Module.Basis (Fin f.natDegree) F (AdjoinRoot f),
      (∀ i, b i=(AdjoinRoot.root f)^i.val) ∧
      (LinearMap.toMatrix b b (rho f)).transpose=matrixQ f := by sorry
theorem frobenius_power_rows {F : Type*} [Field F] [Fintype F] (f a : F[X])
    (hf : f.Monic) (hdegree : 0 < f.natDegree)
    (ha : AdjoinRoot.mk f a=(AdjoinRoot.root f)^(Fintype.card F)) :
    ∀ i j : Fin f.natDegree, matrixQ f i j=((a^i.val-X^i.val)%ₘ f).coeff j.val := by sorry
end ANTLocal.Ch20.Berlekamp
