/-
Authors: Yankun Wang
-/

module

public import Mathlib.GroupTheory.Coset.Defs
public import Mathlib.GroupTheory.Coset.Basic

open scoped Pointwise

/-!
# Notation 6.3.2: the congruence `a ≡ b (mod H)` and the coset `aH`

Shoup, section 6.3 (multiplicative notation): if the group `G` is written multiplicatively, then
`a ≡ b (mod H)` means `a * b⁻¹ ∈ H`, and the coset `[a]_H` is `aH := {a * h : h ∈ H}`.

The addition presentation is the source's primary one (`a ≡ b (mod H)` meaning `a - b ∈ H`, with
`[a]_H = a + H := {a + h : h ∈ H}`); the multiplicative form above is what this notation item
records, so the main labelled declaration `IsCongruentMod` is stated multiplicatively and the
additive reading is provided by the companion bridge `AddCongruentMod`.

Both notions already have canonical owners in mathlib and are only bridged here, not redefined: the
relation `a * b⁻¹ ∈ H` is exactly `QuotientGroup.rightRel H`, and the coset is the `Pointwise`
set action `a • (H : Set G)`.
-/

public section

universe u

namespace Ch6

/-- Notation 6.3.2: if the group `G` is written multiplicatively, the congruence `a ≡ b (mod H)`
means `a * b⁻¹ ∈ H`; equivalently the coset class `[a]_H` equals `aH := {a * h : h ∈ H}`. Its
additive reading `a ≡ b (mod H) ↔ a - b ∈ H` is the source's primary presentation, stated as the
companion bridge `AddCongruentMod`. -/
def IsCongruentMod {G : Type u} [Group G] (H : Subgroup G) (a b : G) : Prop :=
  a * b⁻¹ ∈ H

/-- Defining property of the multiplicative congruence: `IsCongruentMod H a b` holds exactly when
`a * b⁻¹ ∈ H`. -/
theorem isCongruentMod_iff {G : Type u} [Group G] (H : Subgroup G) (a b : G) :
    IsCongruentMod H a b ↔ a * b⁻¹ ∈ H :=
  sorry

/-- Canonical owner: the multiplicative congruence is mathlib's coset relation
`QuotientGroup.rightRel H`, whose defining membership is likewise `b * a⁻¹ ∈ H`. -/
theorem isCongruentMod_iff_rightRel {G : Type u} [Group G] (H : Subgroup G) (a b : G) :
    IsCongruentMod H a b ↔ QuotientGroup.rightRel H a b :=
  sorry

/-- The coset `[a]_H = aH := {a * h : h ∈ H}`, expressed as mathlib's scalar set action
`a • (H : Set G)`; a point `x` lies in it exactly when `a⁻¹ * x ∈ H`. -/
theorem mem_leftCoset_iff {G : Type u} [Group G] (H : Subgroup G) (a x : G) :
    x ∈ a • (H : Set G) ↔ a⁻¹ * x ∈ H :=
  sorry

/-- The coset `aH := {a * h : h ∈ H}` is the image of `H` under left translation `a`, matching the
source's set-builder presentation of `aH`. -/
theorem leftCoset_eq_image {G : Type u} [Group G] (H : Subgroup G) (a : G) :
    a • (H : Set G) = (fun h ↦ a * h) '' (H : Set G) :=
  sorry

/-- Additive form: when the group `G` is written additively, the congruence `a ≡ b (mod H)` — the
source's primary presentation — means `a - b ∈ H`. Its defining-property bridge is
`addCongruentMod_iff`. -/
def AddCongruentMod {G : Type u} [AddGroup G] (H : AddSubgroup G) (a b : G) : Prop :=
  a - b ∈ H

/-- Defining property of the additive congruence: `AddCongruentMod H a b` holds exactly when
`a - b ∈ H`. -/
theorem addCongruentMod_iff {G : Type u} [AddGroup G] (H : AddSubgroup G) (a b : G) :
    AddCongruentMod H a b ↔ a - b ∈ H :=
  Iff.rfl

/-- Additive form, canonical owner: the additive congruence `a ≡ b (mod H)` is mathlib's coset
relation `QuotientGroup.rightRel` of the multiplicative group `Multiplicative G` applied to the
subgroup `H.toSubgroup`. -/
theorem addCongruentMod_iff_rightRel {G : Type u} [AddGroup G] (H : AddSubgroup G) (a b : G) :
    AddCongruentMod H a b ↔
      QuotientGroup.rightRel H.toSubgroup (Multiplicative.ofAdd a) (Multiplicative.ofAdd b) :=
  sorry

/-- Additive form: the coset `[a]_H = a + H := {a + h : h ∈ H}` is mathlib's scalar set action
`a +ᵥ (H : Set G)`; a point `x` lies in it exactly when `x - a ∈ H`. -/
theorem mem_leftAddCoset_iff {G : Type u} [AddCommGroup G] (H : AddSubgroup G) (a x : G) :
    x ∈ a +ᵥ (H : Set G) ↔ x - a ∈ H :=
  sorry

/-- Additive form: the coset `a + H := {a + h : h ∈ H}` is the image of `H` under translation by
`a`, matching the source's set-builder presentation of `a + H`. -/
theorem leftAddCoset_eq_image {G : Type u} [AddGroup G] (H : AddSubgroup G) (a : G) :
    a +ᵥ (H : Set G) = (fun h ↦ a + h) '' (H : Set G) :=
  sorry

end Ch6

end

-- Canonical mathlib owners reused by Notation 6.3.2: the coset relation `QuotientGroup.rightRel`,
-- its membership characterization, the multiplicative coset as a scalar set action, and the
-- source-facing `Ch6` bridge declarations.
#check @QuotientGroup.rightRel
#check @QuotientGroup.rightRel_apply
#check @QuotientGroup.leftRel
#check @QuotientGroup.leftRel_apply
#check @QuotientGroup.eq_class_eq_leftCoset
#check @Set.image_smul
#check @Set.mem_smul_set
#check @AddSubgroup.toSubgroup
#check @Ch6.AddCongruentMod
#check @Ch6.addCongruentMod_iff
#check @Ch6.addCongruentMod_iff_rightRel
#check @Ch6.mem_leftAddCoset_iff
#check @Ch6.leftAddCoset_eq_image
#check @Ch6.IsCongruentMod
#check @Ch6.isCongruentMod_iff
#check @Ch6.isCongruentMod_iff_rightRel
#check @Ch6.mem_leftCoset_iff
#check @Ch6.leftCoset_eq_image
