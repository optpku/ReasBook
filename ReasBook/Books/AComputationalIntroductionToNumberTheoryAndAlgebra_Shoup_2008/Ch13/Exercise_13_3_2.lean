/-
Authors: Yankun Wang
-/

module

public import Mathlib.LinearAlgebra.Pi
public import Mathlib.LinearAlgebra.Prod

/-!
# Exercise 13.3.2: componentwise product of `R`-linear maps

Shoup, Exercise 13.3.2: for `R`-linear maps `ρᵢ : Mᵢ → Mᵢ′` (`i = 1, …, k`), the
componentwise map
`ρ : M₁ × ⋯ × M_k → M₁′ × ⋯ × M_k′`, `(αᵢ) ↦ (ρᵢ(αᵢ))`, is `R`-linear.

Mathlib already owns both forms of this map. For `k = 2` it is `LinearMap.prodMap`,
with value `(LinearMap.prodMap_apply) : (f.prodMap g) (x, y) = (f x, g y)`. For a
finite family it is
`LinearMap.pi` applied to `fun i ↦ (ρ i).comp (LinearMap.proj i)`, with value
`(LinearMap.pi_apply) : (LinearMap.pi f) x i = f i x`; the source product is the canonical
`Fin k`-indexed Pi carrier `∀ i : Fin k, M i`. This item is canonical reuse, so no new
declaration is introduced.
-/

universe u

variable {R : Type u} [Semiring R]

/-
Exercise 13.3.2 (1): the case `k = 2`. For `R`-linear maps `f : M₁ → M₁′` and
`g : M₂ → M₂′`, the componentwise map is the `R`-linear map `f.prodMap g :
M₁ × M₂ → M₁′ × M₂′`, whose value is `(x, y) ↦ (f x, g y)`.
-/
#check (LinearMap.prodMap : {M₁ M₂ M₁' M₂' : Type u} → [AddCommMonoid M₁] → [Module R M₁] →
  [AddCommMonoid M₂] → [Module R M₂] → [AddCommMonoid M₁'] → [Module R M₁'] →
  [AddCommMonoid M₂'] → [Module R M₂'] →
  (M₁ →ₗ[R] M₁') → (M₂ →ₗ[R] M₂') → M₁ × M₂ →ₗ[R] M₁' × M₂')

/-
Exercise 13.3.2 (2): the case of a finite family `i = 1, …, k`. For `R`-linear maps
`ρ i : M i → M′ i`, the componentwise map is `LinearMap.pi (fun i ↦ (ρ i).comp
(LinearMap.proj i)) : (∀ i : Fin k, M i) →ₗ[R] (∀ i : Fin k, M′ i)`, whose value is
`x ↦ fun i ↦ ρ i (x i)`.
-/
#check (fun {k : ℕ} {M M' : Fin k → Type u} [(i : Fin k) → AddCommMonoid (M i)]
  [(i : Fin k) → Module R (M i)] [(i : Fin k) → AddCommMonoid (M' i)]
  [(i : Fin k) → Module R (M' i)] (ρ : (i : Fin k) → M i →ₗ[R] M' i) =>
  LinearMap.pi (fun i ↦ (ρ i).comp (LinearMap.proj i)) :
  {k : ℕ} → {M M' : Fin k → Type u} → [(i : Fin k) → AddCommMonoid (M i)] →
  [(i : Fin k) → Module R (M i)] → [(i : Fin k) → AddCommMonoid (M' i)] →
  [(i : Fin k) → Module R (M' i)] →
  ((i : Fin k) → M i →ₗ[R] M' i) → ((i : Fin k) → M i) →ₗ[R] ((i : Fin k) → M' i))
