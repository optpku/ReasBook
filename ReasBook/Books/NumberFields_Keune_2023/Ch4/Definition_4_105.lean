/-
Copyright (c) 2026 Yankun Wang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yankun Wang
-/
module

public import NumberFields_Keune_2023.Ch4.Definition_4_105_GaussMap

@[expose] public section

noncomputable section

namespace Real

def TailEquivalent (x y : ℝ) : Prop := ∃ k n : ℕ, (gaussMap^[k]) x = (gaussMap^[n]) y

/-- The defining criterion of `Real.TailEquivalent`: two reals are tail equivalent exactly when
some iterates of the Gauss map applied to them agree. -/
theorem tailEquivalent_def (x y : ℝ) :
    TailEquivalent x y ↔ ∃ k n : ℕ, (gaussMap^[k]) x = (gaussMap^[n]) y := Iff.rfl

/-- Tail equivalence is reflexive, via the zeroth iterates of the Gauss map. -/
theorem TailEquivalent.refl (x : ℝ) : TailEquivalent x x := ⟨0,0,rfl⟩

/-- Tail equivalence is symmetric. -/
theorem TailEquivalent.symm {x y : ℝ} (h : TailEquivalent x y) : TailEquivalent y x := by obtain ⟨a,b,hab⟩ := h; exact ⟨b,a,hab.symm⟩

/-- Tail equivalence is transitive, by composing the two chains of Gauss-map iterates. -/
theorem TailEquivalent.trans {x y z : ℝ} (hxy : TailEquivalent x y) (hyz : TailEquivalent y z) :
    TailEquivalent x z := by
  obtain ⟨a,b,h⟩ := hxy
  obtain ⟨c,d,h'⟩ := hyz
  refine ⟨c+a,b+d,?_⟩
  calc
    _ = (gaussMap^[c]) ((gaussMap^[b]) y) := by rw [Function.iterate_add_apply,h]
    _ = (gaussMap^[b]) ((gaussMap^[c]) y) := by
      rw [← Function.iterate_add_apply,Nat.add_comm,Function.iterate_add_apply]
    _ = _ := by rw [h',Function.iterate_add_apply]

/-- Tail equivalence is an equivalence relation on `ℝ`. -/
theorem tailEquivalent_equivalence : Equivalence TailEquivalent := ⟨TailEquivalent.refl,TailEquivalent.symm,TailEquivalent.trans⟩

/-- Tail equivalence is invariant under one further application of the Gauss map on the left:
`x ∼_φ y` implies `φ(x) ∼_φ y`. -/
theorem TailEquivalent.gaussMap_left {x y : ℝ} (h : TailEquivalent x y) :
    TailEquivalent (gaussMap x) y := TailEquivalent.trans (y := x) ⟨0,1,rfl⟩ h

/-- Tail equivalence is invariant under one further application of the Gauss map on the right:
`x ∼_φ y` implies `x ∼_φ φ(y)`. -/
theorem TailEquivalent.gaussMap_right {x y : ℝ} (h : TailEquivalent x y) :
    TailEquivalent x (gaussMap y) := h.symm.gaussMap_left.symm

end Real
