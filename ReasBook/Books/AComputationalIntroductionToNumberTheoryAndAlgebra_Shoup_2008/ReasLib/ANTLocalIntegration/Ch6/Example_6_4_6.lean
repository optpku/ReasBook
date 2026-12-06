/-
Authors: Yankun Wang
-/

module

public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch6.Example_6_2_3
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch6.Example_6_2_10
public import Mathlib.Algebra.Group.Int.Units
public import Mathlib.Algebra.Group.Subgroup.ZPowers.Basic
public import Mathlib.Algebra.Module.Torsion.Basic

/-!
# Example 6.4.6: image and kernel of the `m`-multiplication map on `ℤ`

Shoup, Example 6.40 (carried under this item's label `Example 6.4.6`). The `m`-multiplication map
on the additive group `ℤ` sends `a` to `m • a`. Its image `mℤ` is `ℤ` if and only if `m = ±1`,
while its kernel `ℤ{m}` is `ℤ` for `m = 0` and `{0}` otherwise.

Translation. The map is the additive endomorphism `zsmulAddGroupHom m : ℤ →+ ℤ`. Its image is
the subgroup `(zsmulAddGroupHom m).range`, identified with `mℤ = AddSubgroup.zmultiples m`; its
kernel `ℤ{m} = {a : ℤ | m • a = 0}` is mathlib's `Submodule.torsionBy ℤ ℤ m`. The source's
three clauses are recorded as atomic statements `Example 6.4.6 (1)`–`(3)`. The kernel is kept as
the source's two branches and is not strengthened to an `iff` with `m = 0`.
-/

public section

namespace Ch6

open scoped Ch6

/-- The image of the `m`-multiplication map on `ℤ` is the subgroup `mℤ` of multiples of `m`. -/
theorem range_zsmulAddGroupHom (m : ℤ) :
    (zsmulAddGroupHom m : ℤ →+ ℤ).range = AddSubgroup.zmultiples m :=
  sorry

/-- Membership in the image of the `m`-multiplication map on `ℤ`: `x` lies in the image exactly
when it has the form `m * a` for some integer `a`. -/
theorem mem_range_zsmulAddGroupHom (m x : ℤ) :
    x ∈ (zsmulAddGroupHom m : ℤ →+ ℤ).range ↔ ∃ a : ℤ, m * a = x :=
  sorry

/-- Membership in the kernel of the `m`-multiplication map on `ℤ`: `a` is killed exactly when
`m * a = 0`. -/
theorem mem_ker_zsmulAddGroupHom (m a : ℤ) :
    a ∈ (zsmulAddGroupHom m : ℤ →+ ℤ).ker ↔ m * a = 0 :=
  sorry

/-- Example 6.4.6 (1): the image `mℤ` of `m`-multiplication on `ℤ` is equal to `ℤ` if and only if
`m = 1` or `m = -1`. -/
theorem range_zsmulAddGroupHom_eq_top_iff (m : ℤ) :
    (zsmulAddGroupHom m : ℤ →+ ℤ).range = ⊤ ↔ m = 1 ∨ m = -1 :=
  sorry

/-- Example 6.4.6 (2): for `m = 0`, the kernel `ℤ{0}` of the `0`-multiplication map on `ℤ` is
equal to `ℤ`. -/
theorem ker_zsmulAddGroupHom_eq_top_of_eq_zero :
    Submodule.torsionBy ℤ ℤ (0 : ℤ) = ⊤ :=
  sorry

/-- Example 6.4.6 (3): for `m ≠ 0`, the kernel `ℤ{m}` of the `m`-multiplication map on `ℤ` is
equal to `{0}`. -/
theorem ker_zsmulAddGroupHom_eq_bot_of_ne_zero {m : ℤ} (hm : m ≠ 0) :
    Submodule.torsionBy ℤ ℤ m = ⊥ :=
  sorry

/-- The kernel of integer multiplication is the whole group at zero and trivial otherwise. -/
theorem int_multiplication_kernel (m : ℤ) :
    (zsmulAddGroupHom m : ℤ →+ ℤ).ker = if m = 0 then ⊤ else ⊥ :=
  sorry

end Ch6

end
