/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yankun Wang
-/

module

public import Mathlib.Data.ZMod.Basic
public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Finset.Lattice.Basic
public import Mathlib.Algebra.BigOperators.Group.Finset.Defs

/-!
# The unit group `Z_15^*` of the residue ring `Z_15` as an explicit finite set

The ring `ZMod 15` has exactly the unit group

`Z_15^* = {[1], [2], [4], [7], [8], [11], [13], [14]}`,

and the inverses of these units are `[1]⁻¹ = [1]`, `[2]⁻¹ = [8]`, `[4]⁻¹ = [4]`,
`[7]⁻¹ = [13]`, `[8]⁻¹ = [2]`, `[11]⁻¹ = [11]`, `[13]⁻¹ = [7]`, `[14]⁻¹ = [14]`.

The bracketed residue classes `[a]` are the existing cast-into-`ZMod 15` dictionary, so the
concrete unit with class `[a]` is `ZMod.unitOfCoprime a _` (its class value is `a` by
`ZMod.coe_unitOfCoprime`). This module records the explicit enumeration `unitSetFifteen`, its
membership, value image and cardinality, the completeness classification of the units, the
literal inversion table `invTableFifteen`, and the correctness of that table.
-/

namespace ZMod.Units

public section

/-- The elements of the unit group `Z_15^*` as an explicit finite set: the eight residue classes
`[1], [2], [4], [7], [8], [11], [13], [14]`, each realized as the unit `ZMod.unitOfCoprime a _`
whose class value is `a`. -/
def unitSetFifteen : Finset (ZMod 15)ˣ :=
  {ZMod.unitOfCoprime 1 (by decide), ZMod.unitOfCoprime 2 (by decide),
   ZMod.unitOfCoprime 4 (by decide), ZMod.unitOfCoprime 7 (by decide),
   ZMod.unitOfCoprime 8 (by decide), ZMod.unitOfCoprime 11 (by decide),
   ZMod.unitOfCoprime 13 (by decide), ZMod.unitOfCoprime 14 (by decide)}

/-- The class values of the enumerated units of `Z_15^*`: the residue values of the elements of
`unitSetFifteen` are exactly the eight classes `1, 2, 4, 7, 8, 11, 13, 14`. -/
theorem val_image_unitSetFifteen :
    unitSetFifteen.image (fun u => u.val.val) = ({1, 2, 4, 7, 8, 11, 13, 14} : Finset ℕ) :=
  sorry

/-- The membership criterion for the enumerated unit set: a unit `α ∈ Z_15^*` lies in
`unitSetFifteen` exactly when its residue value is one of `1, 2, 4, 7, 8, 11, 13, 14`, the eight
class values listed. -/
theorem mem_unitSetFifteen {α : (ZMod 15)ˣ} :
    α ∈ unitSetFifteen ↔ α.val.val ∈ ({1, 2, 4, 7, 8, 11, 13, 14} : Finset ℕ) :=
  sorry

/-- The enumerated unit set `Z_15^*` has cardinality `8`. -/
theorem card_unitSetFifteen : unitSetFifteen.card = 8 :=
  sorry

/-- Completeness of the enumeration: a residue class `x ∈ ZMod 15` is a unit exactly when its value
is one of `1, 2, 4, 7, 8, 11, 13, 14`, i.e. exactly when it is coprime to `15`; so the eight listed
classes are the whole of `Z_15^*` and not just a subset. -/
theorem isUnit_iff_val_mem_fifteen (x : ZMod 15) :
    IsUnit x ↔ x.val ∈ ({1, 2, 4, 7, 8, 11, 13, 14} : Finset ℕ) :=
  sorry

/-- The inversion table of `Z_15^*`: for each listed unit `α` the associated inverse `α⁻¹` is
again one of the listed units, namely `[1]⁻¹ = [1]`, `[2]⁻¹ = [8]`, `[4]⁻¹ = [4]`,
`[7]⁻¹ = [13]`, `[8]⁻¹ = [2]`, `[11]⁻¹ = [11]`, `[13]⁻¹ = [7]`, `[14]⁻¹ = [14]`. -/
def invTableFifteen : Finset ((ZMod 15)ˣ × (ZMod 15)ˣ) :=
  {((ZMod.unitOfCoprime 1 (by decide) : (ZMod 15)ˣ), ZMod.unitOfCoprime 1 (by decide)),
   ((ZMod.unitOfCoprime 2 (by decide) : (ZMod 15)ˣ), ZMod.unitOfCoprime 8 (by decide)),
   ((ZMod.unitOfCoprime 4 (by decide) : (ZMod 15)ˣ), ZMod.unitOfCoprime 4 (by decide)),
   ((ZMod.unitOfCoprime 7 (by decide) : (ZMod 15)ˣ), ZMod.unitOfCoprime 13 (by decide)),
   ((ZMod.unitOfCoprime 8 (by decide) : (ZMod 15)ˣ), ZMod.unitOfCoprime 2 (by decide)),
   ((ZMod.unitOfCoprime 11 (by decide) : (ZMod 15)ˣ), ZMod.unitOfCoprime 11 (by decide)),
   ((ZMod.unitOfCoprime 13 (by decide) : (ZMod 15)ˣ), ZMod.unitOfCoprime 7 (by decide)),
   ((ZMod.unitOfCoprime 14 (by decide) : (ZMod 15)ˣ), ZMod.unitOfCoprime 14 (by decide))}

/-- Correctness of the inversion table: every listed pair `(α, α⁻¹)` satisfies `α * α⁻¹ = 1`, so
the second entry of each pair is the inverse of the first in the unit group `Z_15^*`. -/
theorem mul_invTableFifteen {p : (ZMod 15)ˣ × (ZMod 15)ˣ} (hp : p ∈ invTableFifteen) :
    p.1 * p.2 = 1 :=
  sorry

/-- Membership criterion for the inversion table: a pair `(α, β)` of units of `ZMod 15` is listed
in `invTableFifteen` exactly when `(α, β)` is one of the eight pairs `([1], [1])`, `([2], [8])`,
`([4], [4])`, `([7], [13])`, `([8], [2])`, `([11], [11])`, `([13], [7])`, `([14], [14])`, read
through the class values of `α` and `β`. -/
theorem mem_invTableFifteen {α β : (ZMod 15)ˣ} :
    (α, β) ∈ invTableFifteen ↔
      (α.val.val, β.val.val) ∈
        ({(1, 1), (2, 8), (4, 4), (7, 13), (8, 2), (11, 11), (13, 7), (14, 14)} :
          Finset (ℕ × ℕ)) :=
  sorry

end

end ZMod.Units
