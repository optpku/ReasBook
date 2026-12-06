/-
Authors: Yankun Wang
-/

module

public import Mathlib.Algebra.Module.LinearMap.End
public import Mathlib.Algebra.Algebra.Basic
public import Mathlib.LinearAlgebra.Matrix.ToLin

/-!
# Proposition 18.6.2 (Shoup, §18.6): composition in `L_F(V)`

Source (Shoup, *A Computational Introduction to Number Theory and Algebra*, §18.6 "The algebra
of linear transformations"). Let `F` be a field, `V` an `F`-vector space, and
`L_F(V) = Hom_F(V, V)` the set of `F`-linear endomorphisms of `V`. This item records three
facts about composition of endomorphisms:

(a) for `τ τ' ∈ L_F(V)`, the composed map `τ ∘ τ'`, sending `α ∈ V` to `τ (τ' α)`, is again
    an element of `L_F(V)`, i.e. `L_F(V)` is closed under composition; in Lean this closure
    is recorded as the typed statement `Module.End.comp_mem` (`τ * τ' = τ ∘ₗ τ'` at
    `Module.End F V`), with the evaluation form `Module.End.comp_mem_apply`;
(b) composition is associative: `τ ∘ (τ' ∘ τ'') = (τ ∘ τ') ∘ τ''` for all
    `τ τ' τ'' ∈ L_F(V)`;
(c) composition is not in general commutative: `τ ∘ τ' ≠ τ' ∘ τ` may hold for some
    `τ τ' ∈ L_F(V)`.

Mathlib already owns the exact object `Module.End F V = V →ₗ[F] V`, whose multiplication is
composition (`Module.End.mul_eq_comp`). The three clauses are therefore stated as atomic
labeled bridges at that owner, with the literal `α ↦ τ (τ' α)` reading available through
`LinearMap.comp_apply`. The source's concluding sentence (the following theorem on the
interaction of composition, addition, and scalar multiplication) is a forward pointer, not a
further clause here, and is not restated.
-/

public section

namespace Module.End

universe u v

variable {F : Type u} {V : Type v} [Field F] [AddCommGroup V] [Module F V]

/-- Proposition 18.6.2 (a) (Shoup, §18.6), closure form: `L_F(V) = Module.End F V` is closed
under composition, since the scalar product of `τ τ' ∈ L_F(V)` is the composite
`τ ∘ τ' : V →ₗ[F] V`, again an element of `L_F(V)`. -/
theorem comp_mem (τ τ' : Module.End F V) : (τ * τ' : Module.End F V) = τ ∘ₗ τ' :=
  sorry

/-- Proposition 18.6.2 (a) (Shoup, §18.6), evaluation companion to the closure statement
`Module.End.comp_mem`: the composed endomorphism `τ ∘ τ'` acts on `α ∈ V` by `α ↦ τ (τ' α)`,
i.e. `(τ * τ') α = τ (τ' α)`. This is the literal source reading of composition, via
`Module.End.mul_eq_comp` and `LinearMap.comp_apply`. -/
theorem comp_mem_apply (τ τ' : Module.End F V) (α : V) : (τ * τ') α = τ (τ' α) :=
  sorry

/-- Proposition 18.6.2 (b) (Shoup, §18.6). Composition in `L_F(V)` is associative: for all
`τ τ' τ'' ∈ L_F(V)`, `τ ∘ (τ' ∘ τ'') = (τ ∘ τ') ∘ τ''`, stated at the ring owner as
`τ * (τ' * τ'') = (τ * τ') * τ''`. The `∘ₗ`-spelled companion is
`Module.End.comp_assoc_comp`. -/
theorem comp_assoc_eq (τ τ' τ'' : Module.End F V) : τ * (τ' * τ'') = (τ * τ') * τ'' :=
  sorry

/-- Proposition 18.6.2 (b) (Shoup, §18.6), `LinearMap.comp`-spelled companion: for all
`τ τ' τ'' ∈ L_F(V)`, `τ ∘ₗ (τ' ∘ₗ τ'') = (τ ∘ₗ τ') ∘ₗ τ''`, the literal associativity of
composition as `LinearMap.comp`. -/
theorem comp_assoc_comp (τ τ' τ'' : Module.End F V) :
    τ ∘ₗ (τ' ∘ₗ τ'') = (τ ∘ₗ τ') ∘ₗ τ'' :=
  sorry

end Module.End

namespace FinTwoEnd

/-- Witness datum for Proposition 18.6.2 (c): on the two-dimensional coordinate module
`Fin 2 → F` (written as a matrix acting on column vectors via `Matrix.toLin'`), the
endomorphism `(x₀, x₁) ↦ (x₀, 0)` that keeps the first coordinate and kills the second. -/
noncomputable def coordProjection (F : Type u) [Field F] : Module.End F (Fin 2 → F) :=
  Matrix.toLin' (Matrix.of fun i j ↦ if i = (0 : Fin 2) ∧ j = (0 : Fin 2) then (1 : F) else 0)

/-- Witness datum for Proposition 18.6.2 (c): on `Fin 2 → F`, the endomorphism sending
`x₀ · e₀ + x₁ · e₁` to `x₀ · e₁`, i.e. `(x₀, x₁) ↦ (0, x₀)` (matrix with a single entry `1`
in row `1`, column `0`). -/
noncomputable def shiftFirst (F : Type u) [Field F] : Module.End F (Fin 2 → F) :=
  Matrix.toLin' (Matrix.of fun i j ↦ if i = (1 : Fin 2) ∧ j = (0 : Fin 2) then (1 : F) else 0)

/-- Companion evaluation lemma for the witness datum `shiftFirst`: it sends a vector `x` to
`x 0 • e₁`, where `e₁ = Pi.single 1 1`. -/
theorem shiftFirst_apply (F : Type u) [Field F] (x : Fin 2 → F) :
    shiftFirst F x = x 0 • (Pi.single 1 1 : Fin 2 → F) :=
  sorry

/-- Proposition 18.6.2 (c) (Shoup, §18.6). Composition in `L_F(V)` is not in general
commutative. Explicit witness: on the `F`-vector space `V = Fin 2 → F`, the endomorphism
`shiftFirst` sends `(x₀, x₁)` to `(0, x₀)` while `coordProjection` keeps the first coordinate.
Hence `shiftFirst * coordProjection` is `0`, whereas `coordProjection * shiftFirst` has image
spanned by `e₁ = (0, 1)`; they differ on the vector `e₀ + e₁`. -/
theorem exists_comp_ne_comp (F : Type u) [Field F] :
    ∃ τ τ' : Module.End F (Fin 2 → F), τ * τ' ≠ τ' * τ :=
  ⟨shiftFirst F, coordProjection F, sorry⟩

end FinTwoEnd

end

-- Canonical-reuse block: mathlib owns the endomorphism algebra `Module.End F V`, the
-- multiplication-as-composition identification, and the associativity laws of composition.
#check Module.End.mul_eq_comp
#check LinearMap.comp_apply
#check LinearMap.comp_assoc
#check mul_assoc
#check Function.comp_assoc
