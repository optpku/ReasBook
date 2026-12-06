/-
Authors: Yankun Wang
-/

module

public import Mathlib.Algebra.Module.NatInt

/-!
# Theorem 13.1.1: elementary consequences of the module axioms

Let `M` be a module over a commutative ring `R`. For all `c ∈ R`, `α ∈ M`, and `k ∈ ℤ`:

1. `0_R • α = 0_M`;
2. `c • 0_M = 0_M`;
3. `(-c) • α = -(c • α) = c • (-α)`;
4. `(k c) • α = k • (c • α) = c • (k • α)`.

In clause (4) the scalar `k` is an integer; the product `k c` is the ring element
`(k : R) * c`, while `k • (c • α)` and `k • α` use the canonical `ℤ`-action on an
additive group (`Int.cast_smul_eq_zsmul` identifies the two actions).
-/

/-- Theorem 13.1.1 (1): `0_R • α = 0_M` for every `α : M`. -/
public theorem theorem_13_1_1_zero_smul {R : Type u} {M : Type v} [CommRing R] [AddCommGroup M]
    [Module R M] (α : M) : (0 : R) • α = 0 := sorry

/-- Theorem 13.1.1 (2): `c • 0_M = 0_M` for every `c : R`. -/
public theorem theorem_13_1_1_smul_zero {R : Type u} {M : Type v} [CommRing R] [AddCommGroup M]
    [Module R M] (c : R) : c • (0 : M) = 0 := sorry

/-- Theorem 13.1.1 (3): `(-c) • α = -(c • α)`. -/
public theorem theorem_13_1_1_neg_smul {R : Type u} {M : Type v} [CommRing R]
    [AddCommGroup M] [Module R M] (c : R) (α : M) :
    (-c) • α = -(c • α) := sorry

/-- Theorem 13.1.1 (3): `c • (-α) = -(c • α)`. -/
public theorem theorem_13_1_1_smul_neg {R : Type u} {M : Type v} [CommRing R]
    [AddCommGroup M] [Module R M] (c : R) (α : M) :
    c • (-α) = -(c • α) := sorry

/-- Theorem 13.1.1 (4): `(k c) • α = k • (c • α)`, where
`k c` is `(k : R) * c`. -/
public theorem theorem_13_1_1_zsmul_smul {R : Type u} {M : Type v} [CommRing R]
    [AddCommGroup M] [Module R M] (c : R) (α : M) (k : ℤ) :
    ((k : R) * c) • α = k • (c • α) := sorry

/-- Theorem 13.1.1 (5): `k • (c • α) = c • (k • α)`, where `k • α` uses the canonical
`ℤ`-action on `M`. -/
public theorem theorem_13_1_1_smul_zsmul {R : Type u} {M : Type v} [CommRing R]
    [AddCommGroup M] [Module R M] (c : R) (α : M) (k : ℤ) :
    c • (k • α) = k • (c • α) := sorry

/- Theorem 13.1.1: the canonical mathlib laws used by the clauses above. -/
#check zero_smul
#check smul_zero
#check neg_smul
#check smul_neg
#check Int.cast_smul_eq_zsmul
#check smul_smul
