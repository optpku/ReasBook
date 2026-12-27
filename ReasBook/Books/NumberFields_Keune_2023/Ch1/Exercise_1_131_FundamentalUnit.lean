/-
Copyright (c) 2026 Yankun Wang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yankun Wang
-/
module

public import NumberFields_Keune_2023.Ch1.Exercise_1_129_QuadraticField
public import Mathlib.Algebra.Algebra.Subalgebra.Basic
public import Mathlib.Algebra.Squarefree.Basic
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.NumberTheory.Zsqrtd.ToReal

@[expose] public section

noncomputable section

open Polynomial

universe u

namespace QuadraticOrder

def IsFundamentalUnit {R : Type u} [CommRing R] (σ : R →+* ℝ) (ε : Rˣ) : Prop :=
  1 < σ (ε : R) ∧ ∀ u : Rˣ, 1 < σ (u : R) → σ (ε : R) ≤ σ (u : R)

def realEmbeddingOfZsqrtd (m : ℤ) (hm : 0 ≤ m) : ℤ√m →+* ℝ :=
  Zsqrtd.toReal hm

end QuadraticOrder

namespace QuadraticField

def halfIntegerOrder (m : ℤ) [Fact (Squarefree m)] [Fact (m ≠ 1)] :
    Subalgebra ℤ (QuadraticField m) :=
  Algebra.adjoin ℤ ({((1 : QuadraticField m) + sqrt m) / 2} : Set (QuadraticField m))

end QuadraticField
