/-
Authors: Yankun Wang
-/

module

public import Mathlib.Data.ZMod.Units
public import Mathlib.GroupTheory.QuotientGroup.Basic
public import Mathlib.GroupTheory.Coset.Basic
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch6.Remark_6_3_2_KleinQuotient

/-!
# The four cosets `α00, α01, α10, α11` of `(Z*_15)²` in `Z*_15`

Concrete data for Shoup, Example 6.33 (carried under this item's label `Example 6.3.6`). The group
`G = Z*_15 = (ZMod 15)ˣ` has order `8` and the square subgroup `H = G² = Ch6.squares` has order `2`,
so the quotient `G ⧸ H` has order `4`. The source names the four cosets `α_ij = [(-1)^i 2^j] H` for
`i, j ∈ {0, 1}` and displays their two-element representatives
`{[1], [4]}`, `{[-1], [-4]}`, `{[2], [-7]}`, `{[-2], [7]}` together with a multiplication table.

The family `alphasFifteen` is the source's naming of the cosets, indexed by `Fin 2 × Fin 2`; it
tests equality of indices only (decidable), never equality inside the quotient. The table is the
index arithmetic `alphaMulFifteen`, given by componentwise addition in `ZMod 2`; the target file
states that it is the quotient multiplication table. The isomorphism with `Z₂ × Z₂` (the source's
"renaming") is owned by Remark 6.3.2, not repeated here.
-/

public section

namespace Ch6

/-- The unit `[a]` of `Z*_15` of residue `a` modulo `15`, the source's bracket notation, given a
certificate that the residue is coprime to `15`. -/
def residueFifteen (a : ℤ) (h : ((a % 15).toNat).Coprime 15) : unitsFifteen :=
  ZMod.unitOfCoprime (a % 15).toNat h

/-- The residue class `[2]` of `Z*_15`, the factor `2^j` in the representative `[(-1)^i 2^j]`
of `α_ij`, so `[2]` represents `α10`. -/
def w2 : unitsFifteen := residueFifteen 2 (by decide)

/-- The residue class `[-2]` of `Z*_15`, the factor `(-1) * 2` in the representative of `α11`. -/
def wm2 : unitsFifteen := residueFifteen (-2) (by decide)

/-- The representative `[(-1)^i 2^j]` of the coset `α_ij` of `(Z*_15)²` in `Z*_15`. -/
def alphaRepFifteen : Fin 2 × Fin 2 → unitsFifteen :=
  fun p ↦
    match p.1.val, p.2.val with
    | 0, 0 => 1
    | 0, 1 => -1
    | 1, 0 => w2
    | 1, 1 => wm2
    | _, _ => 1

/-- The naming `α_ij = [(-1)^i 2^j] (Z*_15)²` of the four cosets of `(Z*_15)²` in `Z*_15`: the
values at `(0, 0), (0, 1), (1, 0), (1, 1)` are `H`, `[-1]H`, `[2]H`, `[-2]H`. -/
def alphasFifteen : Fin 2 × Fin 2 → unitsFifteen ⧸ squares :=
  fun p ↦ QuotientGroup.mk' squares (alphaRepFifteen p)

/-- The multiplication table of `Z*_15 ⧸ (Z*_15)²` on the indices of the named cosets: componentwise
addition of the `Fin 2` indices, i.e. addition in `ZMod 2`, matching the displayed table with `α00`
as the identity. -/
def alphaMulFifteen (i j : Fin 2) : Fin 2 :=
  (i + j : ZMod 2)

end Ch6

end
