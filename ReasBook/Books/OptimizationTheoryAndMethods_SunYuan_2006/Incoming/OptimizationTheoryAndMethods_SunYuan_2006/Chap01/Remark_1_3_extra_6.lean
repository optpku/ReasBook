/-
Authors: Chenyi Li, Wanli Ma, Zichen Wang
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: optpku/ReasBook@f9674e6420188b5921fdbff7917aaf0e10cfa8a0:ReasBook/Books/OptimizationTheoryAndMethods_SunYuan_2006/README.md (Contributors).
-/

import ReasLib.Analysis.InnerProductSpace.AffineOrthogonal

open Affine
open scoped RealInnerProductSpace

section Remark13Extra6

variable {V P : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
variable [AffineSpace V P]

/-
OptimizationTheoryAndMethods_SunYuan_2006:Chap01/Remark_1_3_extra_6.lean
The source conclusion `(y -ᵥ xbar) ⟂ S` means that `y -ᵥ xbar` lies in the
orthogonal complement of the direction subspace of `S`.
-/
#check (_root_.AffineSubspace.mem_direction_orthogonal_of_inner_vsub_nonpos :
  ∀ {S : AffineSubspace ℝ P} {xbar y : P}, xbar ∈ S →
    (∀ x ∈ S, ⟪y -ᵥ xbar, x -ᵥ xbar⟫ ≤ (0 : ℝ)) →
    y -ᵥ xbar ∈ S.directionᗮ)

#check (_root_.AffineSubspace.inner_vsub_eq_zero_of_mem_direction_orthogonal :
  ∀ {S : AffineSubspace ℝ P} {xbar y : P}, xbar ∈ S →
    y -ᵥ xbar ∈ S.directionᗮ →
    ∀ x ∈ S, ⟪y -ᵥ xbar, x -ᵥ xbar⟫ = (0 : ℝ))

#check (_root_.AffineSubspace.inner_vsub_eq_zero_of_inner_vsub_nonpos :
  ∀ {S : AffineSubspace ℝ P} {xbar y : P}, xbar ∈ S →
    (∀ x ∈ S, ⟪y -ᵥ xbar, x -ᵥ xbar⟫ ≤ (0 : ℝ)) →
    ∀ x ∈ S, ⟪y -ᵥ xbar, x -ᵥ xbar⟫ = (0 : ℝ))

end Remark13Extra6
