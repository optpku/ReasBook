/-
Copyright (c) 2026 Yankun Wang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yankun Wang
-/
module

public import Mathlib.RingTheory.Norm.Transitivity
public import Mathlib.RingTheory.Discriminant
public import Mathlib.RingTheory.Norm.Defs
public import Mathlib.RingTheory.AlgebraTower
public import Mathlib.FieldTheory.Separable
public import Mathlib.LinearAlgebra.Matrix.Kronecker

/-! # Proposition 1.33 · Keune, *Number Fields* -/

@[expose] public section

universe u v w uι uκ

open Module

namespace Algebra

theorem discr_smulTower_of_finite_bases
    {R S T : Type*} [CommRing R] [CommRing S] [CommRing T]
    [Algebra R S] [Algebra S T] [Algebra R T] [IsScalarTower R S T]
    {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
    (b : Basis ι R S) (c : Basis κ S T) :
    Algebra.discr R (b.smulTower c) =
      Algebra.discr R b ^ Fintype.card κ * Algebra.norm R (Algebra.discr S c) := by
  classical
  letI : Module.Free R S := Module.Free.of_basis b
  letI : Module.Free S T := Module.Free.of_basis c
  let gram := Algebra.traceMatrix S c
  let f := Matrix.toLin c c gram
  let v := b.smulTower c
  let D := Matrix.blockDiagonal (fun _ : κ => Algebra.traceMatrix R b)
  have hcoord (i : ι) (j k : κ) : c.repr (f (b i • c j)) k = b i * gram k j := by
    rw [map_smul, map_smul, Finsupp.smul_apply, smul_eq_mul]
    congr 1
    rw [← LinearMap.toMatrix_apply c c f, show LinearMap.toMatrix c c f = gram from LinearMap.toMatrix_toLin c c gram]
  have hsum (i : ι) (y : S) :
      ∑ k, Algebra.trace R S (b i * b k) * b.repr y k = Algebra.trace R S (b i * y) := by
    conv_rhs => rw [← b.sum_repr y, Finset.mul_sum, map_sum]
    apply Finset.sum_congr rfl
    intro k _
    rw [mul_smul_comm, map_smul, smul_eq_mul, mul_comm]
  have heq : Algebra.traceMatrix R v = D * LinearMap.toMatrix v v (f.restrictScalars R) := by
    apply Matrix.ext
    rintro ⟨i,p⟩ ⟨j,q⟩
    rw [Matrix.mul_apply, Fintype.sum_prod_type]
    simp only [D, Matrix.blockDiagonal_apply, ite_mul, zero_mul, Finset.sum_ite_eq,
      Finset.mem_univ, if_true, LinearMap.toMatrix_apply, v, Basis.smulTower_repr,
      Basis.smulTower_apply, LinearMap.restrictScalars_apply, hcoord, Algebra.traceMatrix_apply,
      Algebra.traceForm_apply]
    rw [hsum, ← Algebra.trace_trace_of_basis b c, smul_mul_smul_comm, map_smul,
      smul_eq_mul, mul_assoc]
    rfl
  rw [Algebra.discr_def, heq, Matrix.det_mul, Matrix.det_blockDiagonal,
    Finset.prod_const, Finset.card_univ, LinearMap.det_toMatrix,
    LinearMap.det_restrictScalars, ← LinearMap.det_toMatrix c f]
  simp only [f, LinearMap.toMatrix_toLin]
  rfl

variable {K : Type u} {L : Type v} {M : Type w}
variable [Field K] [Field L] [Field M]
variable [Algebra K L] [Algebra L M] [Algebra K M] [IsScalarTower K L M]
variable [Module.Finite K L] [Module.Finite L M]
variable [Algebra.IsSeparable K L] [Algebra.IsSeparable L M]
variable {ι : Type uι} {κ : Type uκ} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]

theorem discr_smulTower_basis (b : Basis ι K L) (c : Basis κ L M) :
    Algebra.discr K (b.smulTower c) =
      Algebra.discr K b ^ Fintype.card κ * Algebra.norm K (Algebra.discr L c) := discr_smulTower_of_finite_bases b c

end Algebra

section

open Module

end
