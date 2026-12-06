/-
Authors: Yankun Wang
-/

module

public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch6.Example_6_2_4_Subgroups
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch6.Example_6_2_4
public import Mathlib.Algebra.Group.Subgroup.Ker

/-!
# Example 6.4.7: orders of the image and kernel of the `m`-multiplication map on `Z_n`

Shoup, Example 6.41 (carried under this item's label `Example 6.4.7`). For `n > 0` and `m : ℤ`,
with `d := gcd(m, n)`, the `m`-multiplication endomorphism of the additive group `Z_n` has image
`mZ_n` of order `n/d` and kernel `Z_n{m}` of order `d`.

Translation. The image `mZ_n` and the kernel `Z_n{m}` are the existing additive subgroups
`Ch6.mZMod n m` and `Ch6.torsionZMod n m`, the range and kernel of `zsmulAddGroupHom m`; the
membership bridges are `Ch6.mZMod_mem` and `Ch6.torsionZMod_mem`. The two order claims are the
atomic clauses `Example 6.4.7 (1)` and `(2)`, matching the cardinality results from
`Ch6.Example_6_2_4`.
-/

@[expose] public section

namespace Ch6

/-- Example 6.4.7 (1): the image `mZ_n` of the `m`-multiplication map on `Z_n` has order `n/d`,
where `d := Int.gcd m n`. The subgroup `mZMod n m` is the range of `zsmulAddGroupHom m`. -/
theorem example_6_4_7_mZMod_card (n : ℕ) (hn : 0 < n) (m : ℤ) :
    Nat.card (mZMod n m) = n / Int.gcd m n :=
  sorry

/-- Example 6.4.7 (2): the kernel `Z_n{m}` of the `m`-multiplication map on `Z_n` has order `d`,
where `d := Int.gcd m n`. The subgroup `torsionZMod n m` is the kernel of `zsmulAddGroupHom m`. -/
theorem example_6_4_7_torsionZMod_card (n : ℕ) (hn : 0 < n) (m : ℤ) :
    Nat.card (torsionZMod n m) = Int.gcd m n :=
  sorry

/-- These subgroups are the image and kernel of multiplication by `m`. -/
theorem example_6_4_7_image_kernel (n : ℕ) (m : ℤ) :
    (zsmulAddGroupHom m : ZMod n →+ ZMod n).range = mZMod n m ∧
      (zsmulAddGroupHom m : ZMod n →+ ZMod n).ker = torsionZMod n m :=
  sorry

end Ch6

end
