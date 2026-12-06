/-
Authors: Yankun Wang
-/

module

public import Mathlib.Algebra.Group.Units.Equiv
public import Mathlib.Algebra.Group.Units.Hom
public import Mathlib.Algebra.Ring.Equiv
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch7.Remark_7_2_1

/-!
# Theorem 7.6.5: a ring isomorphism preserves zero divisors, units and unit groups

Shoup, Theorem 7.25: let `ρ : R → R'` be a ring isomorphism. Then

1. for all `a ∈ R`, `a` is a zero divisor if and only if `ρ a` is a zero divisor;
2. for all `a ∈ R`, `a` is a unit if and only if `ρ a` is a unit;
3. the restriction of `ρ` to the units `R*` is a group isomorphism of `R*` with `(R')*`.

Translation. A ring isomorphism is the bundled `RingEquiv R R'` (`R ≃+* R'`, `Definition 7.6.2`);
the source's zero divisor is the project predicate `Ch7.IsZeroDivisor` (some nonzero `b` with
`a * b = 0` or `b * a = 0`, which is false at `a = 0`); a unit is mathlib's `IsUnit`; the
restriction to the units is the canonical `Units.mapEquiv ρ.toMulEquiv : Rˣ ≃* R'ˣ`, whose
underlying map is `Units.map ρ.toMonoidHom`.

All theorem bodies are `:= sorry`: this is the statement stage.
-/

public section

universe u v

namespace Ch7

/-- Theorem 7.6.5 (1): for a ring isomorphism `ρ_iso : R ≃+* R'` and `a : R`, `a` is a zero
divisor if and only if `ρ_iso a` is a zero divisor. -/
theorem theorem_7_6_5_isZeroDivisor_iff {R : Type u} {R' : Type v} [Ring R] [Ring R']
    (ρ_iso : R ≃+* R') (a : R) :
    IsZeroDivisor a ↔ IsZeroDivisor (ρ_iso a) :=
  sorry

/-- Theorem 7.6.5 (2): for a ring isomorphism `ρ_iso : R ≃+* R'` and `a : R`, `a` is a unit if
and only if `ρ_iso a` is a unit. -/
theorem theorem_7_6_5_isUnit_iff {R : Type u} {R' : Type v} [Ring R] [Ring R']
    (ρ_iso : R ≃+* R') (a : R) :
    IsUnit a ↔ IsUnit (ρ_iso a) :=
  sorry

/-- Theorem 7.6.5 (3): the restriction of a ring isomorphism `ρ_iso : R ≃+* R'` to the units is
the group isomorphism `Units.mapEquiv ρ_iso.toMulEquiv : Rˣ ≃* R'ˣ` of `R*` with `(R')*`. -/
noncomputable def theorem_7_6_5_unitsMapEquiv {R : Type u} {R' : Type v} [Ring R]
    [Ring R']
    (ρ_iso : R ≃+* R') : Rˣ ≃* R'ˣ :=
  Units.mapEquiv ρ_iso.toMulEquiv

/-- Theorem 7.6.5 (3), value rule: on the underlying ring, the group isomorphism `R* ≃* (R')*`
induced by `ρ_iso : R ≃+* R'` is the restriction of `ρ_iso`, i.e. it sends `u : R*` to
`Units.map ρ_iso.toMonoidHom u`. -/
theorem theorem_7_6_5_unitsMapEquiv_apply {R : Type u} {R' : Type v} [Ring R]
    [Ring R']
    (ρ_iso : R ≃+* R') (u : Rˣ) :
    ((theorem_7_6_5_unitsMapEquiv ρ_iso u : R'ˣ) : R') = ρ_iso (u : R) :=
  sorry

end Ch7

end
