/-
Authors: Yankun Wang
-/

module

public import Mathlib.Algebra.Group.Subgroup.Even
public import Mathlib.Algebra.GroupWithZero.Units.Fintype
public import Mathlib.Data.ZMod.Basic
public import Mathlib.RingTheory.RootsOfUnity.Basic
public import Mathlib.SetTheory.Cardinal.Finite
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch2.Theorem_2_9_1
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch2.Theorem_2_9_3
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch6.Notation_6_2_2
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch6.Example_6_2_2_PowerSubgroups

/-!
# Example 6.2.2: `(Z_p^*)^2` and `Z_p^*{2}` for an odd prime `p`

Source (Shoup, printed as Example 6.21, §6.2 "Subgroups"): let `p` be an odd prime. Then
`(Z_p^*)^2` is a subgroup of `Z_p^*` of order `(p - 1) / 2`, and `Z_p^*{2} = {[±1]}`.

Translation dictionary: `Z_p^*` is the unit group `(ZMod p)ˣ`; `(Z_p^*)^2` is mathlib's square
subgroup `Subgroup.square (ZMod p)ˣ`, whose carrier is `{s | IsSquare s}` and hence coincides with
the image of the squaring map counted in Theorem 2.9.3; `Z_p^*{2}` is the two-torsion subgroup
`Ch6.powKernel 2 = {a : a ^ 2 = 1}` of Notation 6.2.2; and `{[±1]}` is the two-point set of
units `{1, -1}`, recorded below as the predicate `1 ∨ -1` on the underlying residue class, in
residue-class form as in Theorem 2.9.1. The two clauses below
are independent and recorded as atomic declarations.
-/

public section

namespace Ch6

/-- Example 6.2.2 (1): for an odd prime `p`, the square subgroup `(Z_p^*)^2` of the unit group
`Z_p^* = (ZMod p)ˣ` has order `(p - 1) / 2` (Shoup, Theorem 2.20; Theorem 2.9.3 here). -/
theorem example_6_2_2_square_card (p : ℕ) [Fact p.Prime] (hpodd : Odd p) :
    Nat.card (Subgroup.square (ZMod p)ˣ) = (p - 1) / 2 :=
  sorry

/-- Example 6.2.2 (2): for an odd prime `p`, the `2`-torsion subgroup `Z_p^*{2}` of
`Z_p^* = (ZMod p)ˣ` is the set of residues `{[±1]}`, i.e. the units whose underlying residue is
`1` or `-1` (Shoup, Theorem 2.18; Theorem 2.9.1 here). -/
theorem example_6_2_2_powKernel_two (p : ℕ) [Fact p.Prime] (hpodd : Odd p) :
    ((powKernel (2 : ℤ) : Subgroup (ZMod p)ˣ) : Set (ZMod p)ˣ) =
      {x : (ZMod p)ˣ | (x : ZMod p) = 1 ∨ (x : ZMod p) = -1} :=
  sorry

end Ch6

end
