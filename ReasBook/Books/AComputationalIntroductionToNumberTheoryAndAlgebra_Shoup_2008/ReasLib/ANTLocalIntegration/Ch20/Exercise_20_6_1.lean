/-
Authors: Yankun Wang
-/

module

public import Mathlib.FieldTheory.Finite.Basic
public import Mathlib.Algebra.Algebra.Subalgebra.Operations
public import Mathlib.Algebra.Module.Submodule.Ker
public import Mathlib.LinearAlgebra.Basis.Defs
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch20.Algorithm_20_6_1_Transport

/-!
# Exercise 20.6.1: the kernel of `ρ (α) = α^q - α` is the Berlekamp subalgebra `B`

Shoup, *A Computational Introduction to Number Theory and Algebra*, §20.6, exercise 20.6.1.
In `E = F[X]/(f)` with `σ (α) = α^q` the `q`-power Frobenius (`q = Fintype.card F`), the map
`ρ (α) = σ α - α = α^q - α` is `F`-linear and its kernel is the Berlekamp subalgebra
`B = {α : α^q = α}`, so a basis of `B` is obtained by Gaussian elimination on `ρ` (§14.4).

The subalgebra `B` is the fixed-point set of the Frobenius `σ` of `R` as a subalgebra, `ρ` is a
concrete `F`-linear map built from mathlib's `FiniteField.frobeniusAlgHom`, and the source's
`E = F[X]/(f)` instance is `AdjoinRoot f`, bridged to the project's `b1Rho f q`. No new
linear-algebra or algebra owner is introduced.
-/

open Module Polynomial

public section

universe u v w

namespace Berlekamp

variable {K R : Type*}

section FixedPoints

variable (K : Type u) (R : Type v) [Field K] [Fintype K] [CommRing R] [Algebra K R]

/-- The Berlekamp subalgebra `B = {α ∈ R : σ α = α}` of `R` over `K`, where
`σ = FiniteField.frobeniusAlgHom K R` is the `q`-power Frobenius (`q = Fintype.card K`): the fixed
points of the `K`-algebra endomorphism `σ`, as a subalgebra. In the source,
`R = E = F[X]/(f)` and `B = {α : α^q = α}`. -/
def berlekampSubalgebra : Subalgebra K R where
  carrier := {x | FiniteField.frobeniusAlgHom K R x = x}
  algebraMap_mem' r := (FiniteField.frobeniusAlgHom K R).commutes r
  add_mem' ha hb := by
    rw [Set.mem_setOf_eq] at ha hb ⊢
    rw [map_add, ha, hb]
  mul_mem' ha hb := by
    rw [Set.mem_setOf_eq] at ha hb ⊢
    rw [map_mul, ha, hb]

/-- Exercise 20.6.1: membership in the Berlekamp subalgebra `B` is the fixed-point condition
`σ α = α` for the Frobenius `σ`, so `B` is the fixed-point set of `σ = σ - 1` on `R`. -/
@[simp]
theorem mem_berlekampSubalgebra (x : R) :
    x ∈ berlekampSubalgebra K R ↔ FiniteField.frobeniusAlgHom K R x = x :=
  sorry

/-- Exercise 20.6.1: membership in the Berlekamp subalgebra `B` is the source condition
`α ^ q = α` with `q = Fintype.card K` (`Fintype.card K`). -/
theorem mem_berlekampSubalgebra_pow (x : R) :
    x ∈ berlekampSubalgebra K R ↔ x ^ Fintype.card K = x :=
  sorry

/-- Exercise 20.6.1: the source's map `ρ (α) = σ α - α = α^q - α`, as the concrete `K`-linear map
`α ↦ σ α - α` from the `q`-power Frobenius `σ = FiniteField.frobeniusAlgHom K R`; its
`K`-linearity is part of the definition. -/
noncomputable def fixedPointMap : R →ₗ[K] R where
  toFun x := FiniteField.frobeniusAlgHom K R x - x
  map_add' x y := by rw [map_add]; abel
  map_smul' c x := by
    simp only [map_smul, smul_sub, RingHom.id_apply]

/-- Exercise 20.6.1: the map `ρ = fixedPointMap K R` sends `α` to `σ α - α`, the source's
`ρ (α) = σ α - α`. -/
theorem fixedPointMap_apply (x : R) :
    fixedPointMap K R x = FiniteField.frobeniusAlgHom K R x - x :=
  sorry

/-- Exercise 20.6.1 (1): the source's `ρ (α) = α^q - α` with `q = Fintype.card K`. -/
theorem fixedPointMap_apply_pow (x : R) :
    fixedPointMap K R x = x ^ Fintype.card K - x :=
  sorry

/-- Exercise 20.6.1 (2): the kernel of `ρ = fixedPointMap K R` is none other than the Berlekamp
subalgebra `B = berlekampSubalgebra K R`. -/
theorem ker_fixedPointMap :
    LinearMap.ker (fixedPointMap K R) =
      (berlekampSubalgebra K R).toSubmodule :=
  sorry

/-- Exercise 20.6.1: Gaussian elimination over `K` on `ρ` produces a basis of `B`: a basis of
the kernel `LinearMap.ker (fixedPointMap K R)` transported along `ker_fixedPointMap` is a basis
of the Berlekamp subalgebra `B`. -/
noncomputable def basis_berlekampSubalgebra {ι : Type w}
    (v : Basis ι K (LinearMap.ker (fixedPointMap K R))) :
    Basis ι K (berlekampSubalgebra K R).toSubmodule :=
  v.map (LinearEquiv.ofEq _ _ (ker_fixedPointMap K R))

end FixedPoints

section AdjoinRoot

variable (F : Type u) [Field F] [Fintype F] (f : F[X])
variable {ι : Type w} [Fintype ι] [DecidableEq ι] [Finite ι] (S : Basis ι F (AdjoinRoot f))
variable (r : ℕ)

/-- Exercise 20.6.1: over `E = F[X]/(f)`, the project's Berlekamp map `b1Rho f q`
(`x ↦ x^q - x`) is the fixed-point map `ρ = σ - id` built from the Frobenius
`σ = FiniteField.frobeniusAlgHom F E`, under the hypothesis `hq` that `q`-th powers are `σ`
(in particular for `q = Fintype.card F`). -/
theorem b1Rho_eq_fixedPointMap (q : ℕ)
    (hq : ∀ x : AdjoinRoot f, x ^ q = FiniteField.frobeniusAlgHom F (AdjoinRoot f) x) :
    b1Rho f q = fixedPointMap F (AdjoinRoot f) :=
  sorry

/-- Exercise 20.6.1: the map `ρ` on `E = F[X]/(f)` is `F`-linear, and its source formula is
`ρ (α) = α^q - α` for the actual cardinality `q = Fintype.card F`. -/
theorem b1Rho_apply_eq_pow_sub {F : Type u} [Field F] [Fintype F]
    (f : F[X]) (q : ℕ) (hq : q = Fintype.card F) (x : AdjoinRoot f) :
    b1Rho f q x = x ^ q - x :=
  sorry

/-- Exercise 20.6.1 (3): the kernel of `ρ` on `E = F[X]/(f)` is none other than the Berlekamp
subalgebra `B = berlekampSubalgebra F E`. -/
theorem ker_b1Rho (q : ℕ)
    (hq : ∀ x : AdjoinRoot f, x ^ q = FiniteField.frobeniusAlgHom F (AdjoinRoot f) x) :
    LinearMap.ker (b1Rho f q) =
      (berlekampSubalgebra F (AdjoinRoot f)).toSubmodule :=
  sorry

/-- Exercise 20.6.1: the row null space of `Q = Mat_{S,S}(ρ)` is the image under `Vec_S` of the
kernel of `ρ`: this is source Exercise 20.6.1 (4), and it is the identification needed to read a
Gaussian-elimination basis of `rowNullSpace S ρ` as a basis of `B = ker ρ`. -/
theorem rowNullSpace_b1Rho (q : ℕ)
    (hq : ∀ x : AdjoinRoot f, x ^ q = FiniteField.frobeniusAlgHom F (AdjoinRoot f) x) :
    Submodule.map (coordRow S) (berlekampSubalgebra F (AdjoinRoot f)).toSubmodule =
      rowNullSpace S (b1Rho f q) :=
  sorry

/-- Exercise 20.6.1 (4): over `E = F[X]/(f)`, a basis `v` of the kernel `ker ρ` of
`ρ (α) = α^q - α` is a basis of the Berlekamp subalgebra `B`; this is the source's
Gaussian-elimination basis of `B`. The coordinate row-null-space form is `basis_ker_b1Rho_rows`. -/
noncomputable def basis_ker_b1Rho (q : ℕ)
    (hq : ∀ x : AdjoinRoot f, x ^ q = FiniteField.frobeniusAlgHom F (AdjoinRoot f) x)
    (v : Basis ι F (LinearMap.ker (b1Rho f q))) :
    Basis ι F (berlekampSubalgebra F (AdjoinRoot f)).toSubmodule :=
  v.map (LinearEquiv.ofEq _ _ (ker_b1Rho F f q hq))

/-- Exercise 20.6.1 (4), coordinate form: the row-null-space basis computed by Gaussian
elimination on `Q = Mat_{S,S}(ρ)` gives, through `Vec_S`, the kernel basis of `ρ`, hence a basis of
the Berlekamp subalgebra `B`. -/
noncomputable def basis_ker_b1Rho_rows {κ : Type w} (q : ℕ)
    (hq : ∀ x : AdjoinRoot f, x ^ q = FiniteField.frobeniusAlgHom F (AdjoinRoot f) x)
    (v : Basis κ F (rowNullSpace S (b1Rho f q))) :
    Basis κ F (berlekampSubalgebra F (AdjoinRoot f)).toSubmodule :=
  sorry

/-- Exercise 20.6.1 (5): the coordinate row space `rowNullSpace S (b1Rho f q)` of `§20.6.2` is
exactly the image under `Vec_S` of the kernel `LinearMap.ker (b1Rho f q)` of the map `ρ` on
`E = F[X]/(f)`, so the Gaussian-elimination basis computed for `rowNullSpace` is also one for
`LinearMap.ker` of `ρ`. -/
theorem ker_b1Rho_eq_rowNullSpace (q : ℕ) :
    Submodule.map (coordRow S) (LinearMap.ker (b1Rho f q)) = rowNullSpace S (b1Rho f q) :=
  sorry

end AdjoinRoot

end Berlekamp

end
