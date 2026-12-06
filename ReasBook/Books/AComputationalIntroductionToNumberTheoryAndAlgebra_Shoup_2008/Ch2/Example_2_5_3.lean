/-
Authors: Yankun Wang
-/

module

public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.ReasLib.NumberTheory.ZMod.FifteenUnits

/-!
# Example 2.5.3: the elements of `Z_15^*` and their inverses

The source lists the elements of the unit group `Z_15^*`,
`[1], [2], [4], [7], [8], [11], [13], [14]`, and, for each `α ∈ Z_15^*`, also gives `α⁻¹`:
`[1]⁻¹ = [1]`, `[2]⁻¹ = [8]`, `[4]⁻¹ = [4]`, `[7]⁻¹ = [13]`, `[8]⁻¹ = [2]`, `[11]⁻¹ = [11]`,
`[13]⁻¹ = [7]`, `[14]⁻¹ = [14]`.

Translation: the residue ring `Z_15` is `ZMod 15`, its unit group `Z_15^*` is `(ZMod 15)ˣ`, and the
bracketed classes `[a]` are the existing cast-into-`ZMod 15` dictionary, realized as the concrete
units `ZMod.unitOfCoprime a _`. The explicit enumeration, its completeness, the inversion table and
its correctness are owned by `ReasLib.NumberTheory.ZMod.FifteenUnits` as
`ZMod.Units.unitSetFifteen`, `ZMod.Units.invTableFifteen`, and their companion laws.
-/

/- Example 2.5.3: the unit group `Z_15^*` consists of the eight residue classes
`[1], [2], [4], [7], [8], [11], [13], [14]`, and the source gives, for each listed `α`, its inverse
`α⁻¹`: `[1]⁻¹ = [1]`, `[2]⁻¹ = [8]`, `[4]⁻¹ = [4]`, `[7]⁻¹ = [13]`, `[8]⁻¹ = [2]`,
`[11]⁻¹ = [11]`, `[13]⁻¹ = [7]`, `[14]⁻¹ = [14]`. -/
#check (ZMod.Units.unitSetFifteen : Finset (ZMod 15)ˣ)
#check (ZMod.Units.invTableFifteen : Finset ((ZMod 15)ˣ × (ZMod 15)ˣ))
#check (ZMod.Units.mem_unitSetFifteen :
  ∀ {α : (ZMod 15)ˣ},
    α ∈ ZMod.Units.unitSetFifteen ↔ α.val.val ∈ ({1, 2, 4, 7, 8, 11, 13, 14} : Finset ℕ))
#check (ZMod.Units.val_image_unitSetFifteen :
  ZMod.Units.unitSetFifteen.image (fun u => u.val.val) =
    ({1, 2, 4, 7, 8, 11, 13, 14} : Finset ℕ))
#check (ZMod.Units.card_unitSetFifteen : ZMod.Units.unitSetFifteen.card = 8)
#check (ZMod.Units.isUnit_iff_val_mem_fifteen :
  ∀ x : ZMod 15, IsUnit x ↔ x.val ∈ ({1, 2, 4, 7, 8, 11, 13, 14} : Finset ℕ))
#check (ZMod.Units.mem_invTableFifteen :
  ∀ {α β : (ZMod 15)ˣ},
    (α, β) ∈ ZMod.Units.invTableFifteen ↔
      (α.val.val, β.val.val) ∈
        ({(1, 1), (2, 8), (4, 4), (7, 13), (8, 2), (11, 11), (13, 7), (14, 14)} :
          Finset (ℕ × ℕ)))
#check (ZMod.Units.mul_invTableFifteen :
  ∀ {p : (ZMod 15)ˣ × (ZMod 15)ˣ}, p ∈ ZMod.Units.invTableFifteen → p.1 * p.2 = 1)
