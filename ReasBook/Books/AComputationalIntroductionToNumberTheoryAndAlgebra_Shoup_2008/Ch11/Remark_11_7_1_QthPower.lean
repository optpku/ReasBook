/-
Authors: Yankun Wang
-/

module

public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch11.Remark_11_7_1_Bach

/-!
# `q`-th power subgroups of `Z_p^*` and the least unit outside one

Reusable foundation for Remark 11.7.1. For a prime `p`, `Z_p^*` is the unit group
`(ZMod p)ˣ`; its `q`-th power subgroup `(Z_p^*)^q` is the image of the `q`-th power
endomorphism `powMonoidHom q`. The generic Bach API of `Ch11.Remark_11_7_1_Bach`
(`isUnitOutside`, `leastUnitOutside`, `leastUnitOutside_spec`) is specialized at this
subgroup here, so that the source's least positive `a` with
`[a]_p ∈ Z_p^* \ (Z_p^*)^q` is a concrete `Nat` rather than a fresh search.

Statements only; every theorem-like proof body is exactly `:= sorry`.
-/

@[expose] public section

namespace DiscreteLog

/-- The `q`-th power subgroup `(Z_p^*)^q` of `Z_p^* = (ZMod p)ˣ`: the image of the `q`-th power
endomorphism of the unit group. -/
def qthPowerSubgroup (p q : ℕ) : Subgroup (ZMod p)ˣ :=
  Subgroup.map (powMonoidHom q) ⊤

/-- Membership recognition for the `q`-th power subgroup: a unit is a `q`-th power if and only if
it has a `q`-th root in `Z_p^*`. -/
theorem mem_qthPowerSubgroup {p q : ℕ} {u : (ZMod p)ˣ} :
    u ∈ qthPowerSubgroup p q ↔ ∃ v : (ZMod p)ˣ, v ^ q = u :=
  sorry

/-- The `q`-th power subgroup is the range of the `q`-th power monoid homomorphism. -/
theorem qthPowerSubgroup_eq_range (p q : ℕ) :
    qthPowerSubgroup p q = (powMonoidHom q : (ZMod p)ˣ →* (ZMod p)ˣ).range :=
  sorry

/-- The source's outside-`q`-th-powers predicate specialized from the Bach predicate:
`[a]_p ∈ Z_p^* \ (Z_p^*)^q`. -/
def isUnitOutsideQthPower (p q : ℕ) (a : ℕ) : Prop :=
  isUnitOutside p (qthPowerSubgroup p q) a

noncomputable instance (p q : ℕ) : DecidablePred (isUnitOutsideQthPower p q) :=
  fun a ↦ Classical.propDecidable (isUnitOutsideQthPower p q a)

/-- Bridge to the generic outside-subgroup predicate: `isUnitOutsideQthPower p q a` holds if and
only if `isUnitOutside p (qthPowerSubgroup p q) a` holds. -/
theorem isUnitOutsideQthPower_iff (p q a : ℕ) :
    isUnitOutsideQthPower p q a ↔ isUnitOutside p (qthPowerSubgroup p q) a :=
  sorry

/-- The source's predicate "`0 < a` and `[a]_p` is a unit class outside the `q`-th powers",
written out through the canonical unit of its unit-hood proof. -/
theorem isUnitNonQthPower_iff {p q a : ℕ} :
    isUnitOutsideQthPower p q a ↔
      0 < a ∧ ∃ h : IsUnit ((a : ZMod p)), h.unit ∉ qthPowerSubgroup p q :=
  sorry

/-- Concrete data: the least positive integer `a` with `[a]_p ∈ Z_p^* \ (Z_p^*)^q`, obtained by
specializing the generic least-outside-a-subgroup construction at the `q`-th power subgroup. -/
noncomputable def leastUnitOutsideQthPower (p q : ℕ) : ℕ :=
  leastUnitOutside p (qthPowerSubgroup p q)

/-- The defining specification of `leastUnitOutsideQthPower`: it is a `q`-th-power non-residue
among units and is minimal with that property. This is the existence and minimality content of
Remark 11.7.1; the numeric bound is the separate labeled theorem. -/
theorem leastUnitOutsideQthPower_spec (p q : ℕ) (hp : p.Prime) (hq : q.Prime)
    (hqdiv : q ∣ p - 1) :
    isUnitOutsideQthPower p q (leastUnitOutsideQthPower p q) ∧
      ∀ m, isUnitOutsideQthPower p q m → leastUnitOutsideQthPower p q ≤ m :=
  sorry

end DiscreteLog
