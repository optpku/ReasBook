/-
Copyright (c) 2026 Yankun Wang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yankun Wang
-/
module

public import Mathlib.NumberTheory.Zsqrtd.GaussianInt
public import Mathlib.Data.Int.ModEq

@[expose] public section

namespace GaussianInt

def IsPrimary (α : GaussianInt) : Prop :=
  ((1 + Zsqrtd.sqrtd : GaussianInt) ^ 3) ∣ α - 1

/-- Unfolding form of primary-ness in `ℤ[i]`: `α` is primary exactly when `λ ^ 3 ∣ α - 1`,
i.e. `α ≡ 1 (mod λ ^ 3)` with `λ = 1 + i`. -/
theorem isPrimary_iff (α : GaussianInt) :
    IsPrimary α ↔ ((1 + Zsqrtd.sqrtd : GaussianInt) ^ 3) ∣ α - 1 :=
  Iff.rfl

theorem isPrimary_iff_re_im (α : GaussianInt) :
    IsPrimary α ↔ ∃ a b : ℤ, a ≡ b [ZMOD 2] ∧ α.re = 1 + 2 * a ∧ α.im = 2 * b :=
  by
    have hl : (1 + Zsqrtd.sqrtd : GaussianInt)^3 = (⟨-2,2⟩ : GaussianInt) := by decide
    rw [isPrimary_iff,hl]
    constructor
    · rintro ⟨⟨x,y⟩,he⟩
      have hr := congrArg Zsqrtd.re he
      have hi := congrArg Zsqrtd.im he
      simp at hr hi
      exact ⟨-x-y,x-y,by unfold Int.ModEq; omega,by omega,by omega⟩
    · rintro ⟨a,b,h,hr,hi⟩
      unfold Int.ModEq at h
      refine ⟨⟨(b-a)/2,(-b-a)/2⟩,?_⟩
      ext <;> simp <;> omega

theorem isPrimary_iff_exists (α : GaussianInt) :
    IsPrimary α ↔
      ∃ a b : ℤ,
        a ≡ b [ZMOD 2] ∧
          α = (1 + 2 * (a : GaussianInt) + 2 * (b : GaussianInt) * Zsqrtd.sqrtd : GaussianInt) :=
  by
    rw [isPrimary_iff_re_im]
    refine exists_congr fun a => exists_congr fun b => and_congr_right fun _ => ?_
    have he : (1 + 2 * (a : GaussianInt) + 2 * (b : GaussianInt) * Zsqrtd.sqrtd : GaussianInt)
        = (⟨1+2*a,2*b⟩ : GaussianInt) := by ext <;> simp
    rw [he]
    exact ⟨fun h => Zsqrtd.ext h.1 h.2,fun h => h.symm ▸ ⟨rfl,rfl⟩⟩

end GaussianInt
