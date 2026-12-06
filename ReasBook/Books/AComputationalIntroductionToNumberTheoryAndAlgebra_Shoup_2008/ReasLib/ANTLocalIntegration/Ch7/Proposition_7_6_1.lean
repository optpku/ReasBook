/-
Authors: Yankun Wang
-/

module

public import Mathlib.Algebra.Group.Units.Equiv
public import Mathlib.Algebra.Ring.Equiv
public import Mathlib.Algebra.Ring.Units
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch7.Remark_7_2_1
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch7.Theorem_7_6_4

/-!
# Proposition 7.6.1: a ring isomorphism is a renaming of elements

Shoup, §7.4 (Theorem 7.25 under this item's label `Proposition 7.6.1`): because the inverse of a
ring isomorphism is again a ring isomorphism (`Theorem 7.6.4`), isomorphic rings may simply be
called "isomorphic". A ring isomorphism `ρ : R → R'` is essentially a renaming of elements:

1. for all `a : R`, `a` is a zero divisor if and only if `ρ a` is a zero divisor;
2. for all `a : R`, `a` is a unit if and only if `ρ a` is a unit;
3. `ρ` restricted to the units `R*` is a group isomorphism of `R*` with `(R')*`;
4. that group isomorphism sends a unit `u` to the unit with underlying element `ρ u`.

Translation. A ring isomorphism is the bundled `RingEquiv R R'` (`R ≃+* R'`). The zero-divisor
predicate in §7.1.2 requires a nonzero element with a nonzero annihilator on one side.
`Ch7.IsZeroDivisor` expresses the annihilator condition. Units are `IsUnit`
and the bundled unit group `Rˣ`; the restriction of `ρ` to `R*` is mathlib's
`Units.mapEquiv ρ.toMulEquiv : Rˣ ≃* R'ˣ`. The symmetry remark "R and R' are isomorphic" is
`RingEquiv.symm` together with `Ch7.theorem_7_6_4_inverse`.

All theorem bodies are `:= sorry`: this is the statement stage.
-/

public section

universe u v

namespace Ch7

/-- **Proposition 7.6.1** (1). Let `e : R ≃+* R'` be a ring isomorphism and `a : R`. Then `a` is a
zero divisor (it has a non-zero annihilator on some side, `Ch7.IsZeroDivisor`) if and only if
`e a` is a zero divisor. -/
theorem proposition_7_6_1_zeroDivisor_iff {R : Type u} {R' : Type v} [NonAssocSemiring R]
    [NonAssocSemiring R'] (e : R ≃+* R') (a : R) :
    Ch7.IsZeroDivisor a ↔ Ch7.IsZeroDivisor (e a) :=
  sorry

/-- A zero divisor in the source convention is nonzero and has a nonzero annihilator. -/
def SourceZeroDivisor {R : Type u} [NonAssocSemiring R] (a : R) : Prop :=
  a ≠ 0 ∧ Ch7.IsZeroDivisor a

/-- Proposition 7.6.1 (1) with the source's nonzero convention. -/
theorem proposition_7_6_1_sourceZeroDivisor_iff {R : Type u} {R' : Type v}
    [NonAssocSemiring R] [NonAssocSemiring R'] (e : R ≃+* R') (a : R) :
    SourceZeroDivisor a ↔ SourceZeroDivisor (e a) := by
  have hzero : a ≠ 0 ↔ e a ≠ 0 := by
    constructor
    · intro ha hea
      exact ha (e.injective (hea.trans e.map_zero.symm))
    · intro hea ha
      exact hea (ha ▸ e.map_zero)
  exact and_congr hzero (proposition_7_6_1_zeroDivisor_iff e a)

/-- **Proposition 7.6.1** (2). Let `e : R ≃+* R'` be a ring isomorphism and `a : R`. Then `a` is a
unit if and only if `e a` is a unit. -/
theorem proposition_7_6_1_isUnit_iff {R : Type u} {R' : Type v} [Ring R]
    [Ring R'] (e : R ≃+* R') (a : R) :
    IsUnit a ↔ IsUnit (e a) :=
  sorry

/-- **Proposition 7.6.1** (3). The restriction of a ring isomorphism `e : R ≃+* R'` to the unit
groups is a group isomorphism of `R*` with `(R')*`, realized concretely as the bundled
`Units.mapEquiv e.toMulEquiv : Rˣ ≃* R'ˣ`. -/
def proposition_7_6_1_unitsEquiv {R : Type u} {R' : Type v} [Ring R]
    [Ring R'] (e : R ≃+* R') : Rˣ ≃* R'ˣ :=
  Units.mapEquiv e.toMulEquiv

/-- **Proposition 7.6.1** (4). Value rule: the group isomorphism `R* ≃* (R')*` induced by a ring
isomorphism `e : R ≃+* R'` sends a unit `u : Rˣ` to the unit whose underlying element in `R'`
is `e u`. -/
theorem proposition_7_6_1_unitsEquiv_apply {R : Type u} {R' : Type v} [Ring R]
    [Ring R'] (e : R ≃+* R') (u : Rˣ) :
    (proposition_7_6_1_unitsEquiv e u : R') = e u :=
  sorry

end Ch7

end

-- Reuse note: the introductory remark "if `R` is isomorphic to `R'`, we may simply say that `R`
-- and `R'` are isomorphic" is the symmetry operation `RingEquiv.symm` of Theorem 7.6.4; the
-- unit-group clauses reuse mathlib's `IsUnit` and `Units.mapEquiv`.
#check @RingEquiv.symm
#check @Ch7.theorem_7_6_4_inverse
#check @IsUnit.map
#check @Units.mapEquiv
#check @Ch7.IsZeroDivisor
#check @Ch7.proposition_7_6_1_zeroDivisor_iff
#check @Ch7.proposition_7_6_1_isUnit_iff
#check @Ch7.proposition_7_6_1_unitsEquiv
#check @Ch7.proposition_7_6_1_unitsEquiv_apply
