/-
Authors: Yankun Wang
-/

module

public import Mathlib.Algebra.Module.Defs
public import Mathlib.Algebra.Module.End

/-!
# Definition 13.1.1: modules

Definition 13.1.1: An `R`-module is a set (type) `M` with an addition on `M` and a scalar
multiplication `μ : R × M → M` such that `M` is an abelian group under addition and, for all
`c d : R` and `α β : M`:

(i) `μ(c, μ(d, α)) = μ(c * d, α)`;
(ii) `μ(c + d, α) = μ(c, α) + μ(d, α)`;
(iii) `μ(c, α + β) = μ(c, α) + μ(c, β)`;
(iv) `μ(1_R, α) = α`.

In Lean this is mathlib's hierarchy `[AddCommGroup M]` together with `[Module R M]`, where
`μ(c, α)` is the scalar product `c • α`. The law (i) is `mul_smul`, (ii) is
`Module.add_smul`, (iii) is `smul_add`, and (iv) is `one_smul`. The source works over a
commutative ring `R` (Assumption 13.1.1); mathlib's class is stated for `[Semiring R]`, of
which `[CommRing R]` is the special case used in this chapter.
-/

/- Definition 13.1.1: An R-module is an abelian group M together with a scalar
multiplication μ : R × M → M satisfying associativity, additivity in each argument, and
unitality, where R is a commutative ring with unity. In Lean the carrier is an
abelian group `M` carrying a `Module R M` structure over `[CommRing R]`, so each module is
a `Module` instance and `μ(c, α)` is the scalar product `c • α`. -/
universe u v

#check (Module :
  (R : Type u) → (M : Type v) → [Semiring R] → [AddCommMonoid M] → Type (max u v))

/- Definition 13.1.1 (module structure): An R-module is an abelian group M together with a
scalar multiplication μ : R × M → M satisfying associativity, additivity in each argument,
and unitality, where R is a commutative ring with unity. In Lean this is mathlib's class
`Module R M` on an abelian group `M` over `[CommRing R]`, so every module is a
`Module` instance and `μ(c, α)` is the scalar product `c • α`. -/
example (R : Type*) (M : Type*) [CommRing R] [AddCommGroup M] [Module R M] :
    Module R M :=
  inferInstanceAs (Module R M)

#check (mul_smul :
  ∀ {R : Type*} {M : Type*} [CommRing R] [AddCommGroup M] [Module R M] (c d : R) (α : M),
    (c * d) • α = c • d • α)

/- Definition 13.1.1 (ii): additivity of scalar multiplication in the scalar,
`μ(c + d, α) = μ(c, α) + μ(d, α)`, written `(c + d) • α = c • α + d • α`. -/
#check (Module.add_smul :
  ∀ {R : Type*} {M : Type*} [CommRing R] [AddCommGroup M] [Module R M] (c d : R) (α : M),
    (c + d) • α = c • α + d • α)

/- Definition 13.1.1 (iii): additivity of scalar multiplication in the vector,
`μ(c, α + β) = μ(c, α) + μ(c, β)`, written `c • (α + β) = c • α + c • β`. -/
#check (smul_add :
  ∀ {R : Type*} {M : Type*} [CommRing R] [AddCommGroup M] [Module R M] (c : R) (α β : M),
    c • (α + β) = c • α + c • β)

/- Definition 13.1.1 (iv): unitality of scalar multiplication,
`μ(1_R, α) = α`, written `(1 : R) • α = α`. -/
example {R : Type*} {M : Type*} [CommRing R] [AddCommGroup M] [Module R M] (α : M) :
    (1 : R) • α = α :=
  one_smul R α

/- For fixed `c`, `α ↦ c • α` is an additive endomorphism of `M`; for fixed `α`,
`c ↦ c • α` is an additive map on the scalars (`Module.toAddMonoidEnd`, `smulAddHom`). -/

#check DistribMulAction.toAddMonoidEnd
#check Module.toAddMonoidEnd
#check smulAddHom
