/-
Copyright (c) 2026 Yankun Wang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yankun Wang
-/
module

public import Mathlib.CategoryTheory.CofilteredSystem
public import Mathlib.Order.DirectedInverseSystem
public import Mathlib.CategoryTheory.Types.Basic

@[expose] public section

open CategoryTheory

universe u v

variable {I : Type u} [Preorder I]

def projectiveLimit (X : I → Type v) (f : ∀ ⦃i j : I⦄, i ≤ j → X j → X i) : Set (∀ i, X i) :=
  {x | ∀ ⦃i j : I⦄ (h : i ≤ j), f h (x j) = x i}

theorem mem_projectiveLimit {X : I → Type v} {f : ∀ ⦃i j : I⦄, i ≤ j → X j → X i}
    {x : ∀ i, X i} :
    x ∈ projectiveLimit X f ↔ ∀ ⦃i j : I⦄ (h : i ≤ j), f h (x j) = x i := Iff.rfl

theorem projectiveLimit_nonempty [IsDirectedOrder I] (X : I → Type v)
    (f : ∀ ⦃i j : I⦄, i ≤ j → X j → X i) [InverseSystem f]
    [∀ i, Finite (X i)] [∀ i, Nonempty (X i)] :
    (projectiveLimit X f).Nonempty := by
  let D : Iᵒᵖ ⥤ Type v :=
    { obj i := X i.unop
      map h := TypeCat.ofHom (f (leOfHom h.unop))
      map_id i := by
        ext x
        exact InverseSystem.map_self (f := f) x
      map_comp h k := by
        ext x
        exact (InverseSystem.map_map (f := f) (leOfHom k.unop) (leOfHom h.unop) x).symm }
  letI (i : Iᵒᵖ) : Finite (D.obj i) := inferInstanceAs (Finite (X i.unop))
  letI (i : Iᵒᵖ) : Nonempty (D.obj i) := inferInstanceAs (Nonempty (X i.unop))
  obtain ⟨t, ht⟩ := nonempty_sections_of_finite_inverse_system D
  refine ⟨fun i ↦ t (Opposite.op i), ?_⟩
  intro i j h
  exact ht (homOfLE h).op

end
