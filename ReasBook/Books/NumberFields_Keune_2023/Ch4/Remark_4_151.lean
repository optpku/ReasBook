/-
Copyright (c) 2026 Yankun Wang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yankun Wang
-/
module

public import NumberFields_Keune_2023.Ch4.Remark_4_136_Omega
public import Mathlib.Algebra.Algebra.Subalgebra.Lattice
public import Mathlib.Algebra.Squarefree.Basic
public import Mathlib.Data.Set.Finite.Basic
public import Mathlib.RingTheory.Adjoin.Polynomial.Basic
public import Mathlib.RingTheory.PrincipalIdealDomain

@[expose] public section

noncomputable section

namespace RealQuadratic

def ZOmega (m : ℕ) : Subalgebra ℤ ℝ := Algebra.adjoin ℤ ({omega m} : Set ℝ)

def InfinitelyManyZOmegaIsPrincipalIdealRing : Prop :=
  Set.Infinite {m : ℕ | Squarefree m ∧ 1 < m ∧ IsPrincipalIdealRing (ZOmega m)}

end RealQuadratic
