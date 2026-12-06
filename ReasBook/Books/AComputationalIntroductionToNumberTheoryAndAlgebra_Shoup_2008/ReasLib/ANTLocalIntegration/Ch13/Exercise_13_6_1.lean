/-
Authors: Yankun Wang
-/

module

public import Mathlib.Algebra.Module.Submodule.Ker
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch14.Remark_14_6_7
public import Mathlib.Algebra.Module.Submodule.Range
public import Mathlib.LinearAlgebra.Basis.Defs
public import Mathlib.LinearAlgebra.Basis.VectorSpace

public section

/-!
# Exercise 13.6.1

This passage is the opening of §14.1 (Gaussian elimination). It states informally that one of the
chapter's goals is Gaussian elimination, an algorithm that efficiently computes bases for the image
and kernel of an `F`-linear map. The mathematical content preserved here is that the image
`LinearMap.range f` and the kernel `LinearMap.ker f` of an `F`-linear map `f` each carry a basis; no
algorithm, complexity bound, or pivot computation is formalized.
-/

namespace LinearMap

universe u v

/-- Exercise 13.6.1 (1): the image of an `F`-linear map `f : M →ₗ[F] M'` carries a basis. -/
theorem exists_basis_range {F : Type u} {M M' : Type v} [Field F] [AddCommGroup M] [Module F M]
    [AddCommGroup M'] [Module F M'] (f : M →ₗ[F] M') :
    Nonempty (Module.Basis (Module.Basis.ofVectorSpaceIndex F (LinearMap.range f)) F
      (LinearMap.range f)) := sorry

/-- Exercise 13.6.1 (2): the kernel of an `F`-linear map `f : M →ₗ[F] M'` carries a basis. -/
theorem exists_basis_ker {F : Type u} {M M' : Type v} [Field F] [AddCommGroup M] [Module F M]
    [AddCommGroup M'] [Module F M'] (f : M →ₗ[F] M') :
    Nonempty (Module.Basis (Module.Basis.ofVectorSpaceIndex F (LinearMap.ker f)) F
      (LinearMap.ker f)) := sorry

/-!
Canonical owners used above:
`LinearMap.ker`, `LinearMap.range`, `Module.Basis`, `Module.Basis.ofVectorSpace`.
-/

end LinearMap

/-! The leading rows of the computed reduced form span the image, and the remaining
rows of the same row operations applied to the identity span the kernel. -/
@[expose] public section
namespace ANTLocal.Ch13

open Matrix Matrix.GaussianElimination

theorem gaussian_bases (F : Type*) [Field F] {m n : ℕ} (A : Matrix (Fin m) (Fin n) F) :
    let B := rrefB A
    let X := (rrefOps A).foldl (fun X op => op.act X) (1 : Matrix (Fin m) (Fin m) F)
    ∃ (r : ℕ) (hr : r ≤ m),
      (∃ b : Module.Basis (Fin r) F (LinearMap.range A.vecMulLinear),
        ∀ i, (b i : Fin n → F) = B.row (Fin.castLE hr i)) ∧
      (∃ b : Module.Basis (Fin (m - r)) F (LinearMap.ker A.vecMulLinear),
        ∀ i : Fin (m - r), (b i : Fin m → F) =
          X.row ⟨r + i.val, by omega⟩) := by sorry

end ANTLocal.Ch13
