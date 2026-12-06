/-
Authors: Yankun Wang
-/

module

import Mathlib.Algebra.Algebra.Pi

/-!
# Example 16.1.4 (source prose: Example 16.4)

If `E₁, …, Eₖ` are `R`-algebras, then their direct product
`E₁ × ⋯ × Eₖ` is an `R`-algebra as well, where addition, multiplication, and
scalar multiplication are defined component-wise. As usual, if
`E = E₁ = ⋯ = Eₖ`, we write this as `E^{×k}`.

In Lean the `k`-fold product is the dependent function type
`(i : Fin k) → E i`, whose algebra structure is the existing canonical mathlib
instance `Pi.algebra`; its operations are pointwise by `Pi.add_apply`,
`Pi.mul_apply`, `Pi.smul_apply`, and `Pi.algebraMap_apply`. The iterated
product `E^{×k}` (constant family `fun _ ↦ E`) is the canonical
`Function.algebra` instance on `Fin k → E`.
-/

variable {R : Type*} [CommSemiring R]
variable {k : ℕ} {E : Fin k → Type*} [∀ i, Semiring (E i)] [∀ i, Algebra R (E i)]

/- Example 16.1.4: the `k`-fold product of `R`-algebras is an `R`-algebra,
with component-wise addition, multiplication, and scalar multiplication. -/
#check (Pi.algebra (Fin k) (fun i : Fin k => E i) : Algebra R ((i : Fin k) → E i))
#check (Pi.algebraMap_apply (Fin k) (fun i : Fin k => E i) :
  ∀ (a : R) (i : Fin k), algebraMap R ((j : Fin k) → E j) a i = algebraMap R (E i) a)
#check ((fun (x y : (i : Fin k) → E i) (i : Fin k) => x i + y i) :
  ((i : Fin k) → E i) → ((i : Fin k) → E i) → (i : Fin k) → E i)
#check ((fun (x y : (i : Fin k) → E i) (i : Fin k) => x i * y i) :
  ((i : Fin k) → E i) → ((i : Fin k) → E i) → (i : Fin k) → E i)
#check ((fun (a : R) (x : (i : Fin k) → E i) (i : Fin k) => a • x i) :
  R → ((i : Fin k) → E i) → (i : Fin k) → E i)

variable {A : Type*} [Semiring A] [Algebra R A]

/- Example 16.1.4: the constant family case `E^{×k}` is the `R`-algebra
`Fin k → A` given by `Function.algebra`. -/
#check (@Function.algebra R (Fin k) A _ inferInstance inferInstance : Algebra R (Fin k → A))
