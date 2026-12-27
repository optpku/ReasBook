/-
Copyright (c) 2026 Yankun Wang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yankun Wang
-/
module

public import NumberFields_Keune_2023.Ch19.Remark_19_110_Categories
public import Mathlib.Topology.Algebra.ContinuousMonoidHom
public import Mathlib.Topology.Instances.AddCircle.Defs
public import Mathlib.Topology.Algebra.Group.CompactOpen

@[expose] public section

universe u

open CategoryTheory

namespace NumberField.PontryaginDual

public abbrev CircleAdd : Type := AddCircle (1 : ℝ)

public abbrev AdditiveDual (A : Type u) [AddCommGroup A] [TopologicalSpace A] : Type u :=
  A →ₜ+ CircleAdd

public abbrev DoubleDual (A : Type u) [AddCommGroup A] [TopologicalSpace A] : Type u :=
  (A →ₜ+ CircleAdd) →ₜ+ CircleAdd

end NumberField.PontryaginDual
