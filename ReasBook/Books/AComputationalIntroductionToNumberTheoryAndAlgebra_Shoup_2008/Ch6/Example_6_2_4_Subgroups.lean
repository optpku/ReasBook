/-
Authors: Yankun Wang
-/

module

public import Mathlib.Algebra.Group.Subgroup.ZPowers.Basic
public import Mathlib.Algebra.Group.Hom.Basic
public import Mathlib.Algebra.Module.Torsion.Basic
public import Mathlib.Data.ZMod.Basic

/-!
# Additive power subgroups `mG` and their `m`-torsion subgroups

Reusable additive owners for the subgroups of Shoup §6.2: for an additive commutative group `G`
and `m : ℤ`, the power subgroup `mG := {m • a : a ∈ G}` is the range of the integer scalar
endomorphism `zsmulAddGroupHom m`, and `G{m} := {a ∈ G : m • a = 0}` is its kernel. These are the
additive analogues of `Ch6.powSubgroup` and `Ch6.powKernel` in `Ch6.Notation_6_2_2`.

Specializing to `ZMod n` gives the source's subgroups `mZ_n` and `Z_n{m}`. Concrete data is
explicit; only membership and identification theorems are deferred to proof stages.
-/

@[expose] public section

universe u

namespace Ch6

/-- The additive power subgroup `mG := {m • a : a ∈ G}` of an additive commutative group `G`, for
an integer `m`. It is the image of the integer scalar endomorphism `a ↦ m • a`. -/
def mAddSubgroup {G : Type u} [AddCommGroup G] (m : ℤ) : AddSubgroup G :=
  (zsmulAddGroupHom m).range

/-- Membership criterion for `mAddSubgroup m`: `x ∈ mG` exactly when `x = m • a` for some `a ∈ G`,
the source's set-builder reading `{m·a : a ∈ G}`. -/
theorem mAddSubgroup_mem {G : Type u} [AddCommGroup G] (m : ℤ) (x : G) :
    x ∈ mAddSubgroup m ↔ ∃ a : G, m • a = x :=
  sorry

/-- Raw set reading of `mAddSubgroup m`: the underlying set of `mG` is the range of `a ↦ m • a`. -/
theorem mAddSubgroup_coe {G : Type u} [AddCommGroup G] (m : ℤ) :
    ((mAddSubgroup m : AddSubgroup G) : Set G) = Set.range (fun a : G ↦ m • a) :=
  sorry

/-- The `m`-torsion subgroup `G{m} := {a ∈ G : m • a = 0}` of an additive commutative group `G`,
for an integer `m`; it is the kernel of the integer scalar endomorphism `a ↦ m • a`. -/
def torsionAdd {G : Type u} [AddCommGroup G] (m : ℤ) : AddSubgroup G :=
  (zsmulAddGroupHom m).ker

/-- Membership criterion for `torsionAdd m`: `x ∈ G{m}` exactly when `m • x = 0`. -/
theorem torsionAdd_mem {G : Type u} [AddCommGroup G] (m : ℤ) (x : G) :
    x ∈ torsionAdd m ↔ m • x = 0 :=
  Iff.rfl

/-- Raw set reading of `torsionAdd m`: the underlying set of `G{m}` is `{x : G | m • x = 0}`. -/
theorem torsionAdd_coe {G : Type u} [AddCommGroup G] (m : ℤ) :
    ((torsionAdd m : AddSubgroup G) : Set G) = {x : G | m • x = 0} :=
  rfl

/-- The additive power subgroup `mZ_n := {m • [z] : [z] ∈ Z_n}` of the additive group `ZMod n`,
the source's `mZ_n` for `m : ℤ`. -/
def mZMod (n : ℕ) (m : ℤ) : AddSubgroup (ZMod n) :=
  mAddSubgroup m

/-- Membership criterion for `mZMod n m`: `x ∈ mZ_n` exactly when `x = m • [z]` for some residue
class `[z]` of `ZMod n`. -/
theorem mZMod_mem (n : ℕ) (m : ℤ) (x : ZMod n) :
    x ∈ mZMod n m ↔ ∃ z : ZMod n, m • z = x :=
  sorry

/-- The `m`-torsion subgroup `Z_n{m} := {[z] ∈ Z_n : m • [z] = 0}`, the source's `Z_n{m}`. -/
def torsionZMod (n : ℕ) (m : ℤ) : AddSubgroup (ZMod n) :=
  torsionAdd m

/-- Membership criterion for `torsionZMod n m`: `x ∈ Z_n{m}` exactly when `m • x = 0`. -/
theorem torsionZMod_mem (n : ℕ) (m : ℤ) (x : ZMod n) :
    x ∈ torsionZMod n m ↔ m • x = 0 :=
  sorry

/-- The source's torsion subgroup `Z_n{m}` is mathlib's `m`-torsion submodule of `ZMod n` over
`ℤ`, read as an additive subgroup. -/
theorem torsionZMod_eq_torsionBy (n : ℕ) (m : ℤ) :
    torsionZMod n m = (Submodule.torsionBy ℤ (ZMod n) m).toAddSubgroup :=
  sorry

/-- The source's power subgroup `mZ_n` is the image under the integer cast of the multiples
`mℤ ≤ ℤ`: `x ∈ mZ_n ↔ ∃ z : ℤ, (m * z : ℤ) = (x : ZMod n)`. -/
theorem mZMod_mem_iff_intCast (n : ℕ) (m : ℤ) (x : ZMod n) :
    x ∈ mZMod n m ↔ ∃ z : ℤ, (m * z : ℤ) = (x : ZMod n) :=
  sorry

/-- The additive quotient dictionary for `mZ_n`: `x ∈ mZ_n` exactly when `x` is the class of some
integer `b` satisfying the linear congruence `m * z ≡ b (mod n)`. -/
theorem mZMod_mem_iff_modEq (n : ℕ) (m : ℤ) (x : ZMod n) :
    x ∈ mZMod n m ↔ ∃ b z : ℤ, (x : ZMod n) = (b : ZMod n) ∧ m * z ≡ b [ZMOD n] :=
  sorry

end Ch6

end
