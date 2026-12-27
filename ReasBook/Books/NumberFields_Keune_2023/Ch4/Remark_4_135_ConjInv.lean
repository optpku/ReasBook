/-
Copyright (c) 2026 Yankun Wang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yankun Wang
-/
module

public import NumberFields_Keune_2023.Ch4.Definition_4_105_GaussMap
public import NumberFields_Keune_2023.Ch4.Proposition_4_145_Reduced
public import Mathlib.Algebra.Order.Floor.Ring
public import Mathlib.Logic.Function.Iterate

@[expose] public section

noncomputable section

namespace RealQuadratic

namespace Reduced

variable {D : ℤ}

/-- Reducedness inequalities for the reversed form. -/
theorem conjugate_reduced_bounds (γ : Reduced D) :
    γ.c < 0 ∧ (γ.b:ℝ)+Real.sqrt D < -2*(γ.c:ℝ) ∧ -2*(γ.c:ℝ) < -(γ.b:ℝ)+Real.sqrt D := by
  have h₁ := γ.reduced_lower
  have h₂ := γ.reduced_mid
  have h₃ := γ.reduced_upper
  have hpos : 0 < Real.sqrt (D:ℝ) := by linarith
  have hdisc : (γ.b:ℝ)^2-4*(γ.a:ℝ)*γ.c = D := by exact_mod_cast γ.disc_eq
  have hprod : ((γ.b:ℝ)+Real.sqrt D)*(-(γ.b:ℝ)+Real.sqrt D) = (2*(γ.a:ℝ))*(-2*(γ.c:ℝ)) := by
    nlinarith only [hdisc,Real.sq_sqrt (Real.sqrt_pos.mp hpos).le]
  have ha : 0 < 2*(γ.a:ℝ) := by exact_mod_cast (by linarith [γ.a_pos] : (0:ℤ)<2*γ.a)
  have hy : 0 < -(γ.b:ℝ)+Real.sqrt D := by linarith
  have upper := (mul_lt_mul_iff_right₀ ha).mp (show 2*(γ.a:ℝ)*(-2*(γ.c:ℝ)) < 2*(γ.a:ℝ)*(-(γ.b:ℝ)+Real.sqrt D) by
    rw [←hprod]; exact mul_lt_mul_of_pos_right h₂ hy)
  have lower := (mul_lt_mul_iff_left₀ ha).mp (show ((γ.b:ℝ)+Real.sqrt D)*(2*(γ.a:ℝ)) < (-2*(γ.c:ℝ))*(2*(γ.a:ℝ)) by
    rw [mul_comm (-2*(γ.c:ℝ)),←hprod]; exact mul_lt_mul_of_pos_left h₃ h₁)
  exact ⟨by exact_mod_cast (show (γ.c:ℝ)<0 by linarith),lower,upper⟩

def conjInv (γ : Reduced D) : Reduced D where
  a := -γ.c
  b := γ.b
  c := -γ.a
  a_pos := neg_pos.mpr (conjugate_reduced_bounds γ).1
  isPrimitive := fun d hc hb ha ↦ γ.isPrimitive d (dvd_neg.mp ha) hb (dvd_neg.mp hc)
  disc_eq := by simpa [mul_comm,mul_left_comm,mul_assoc] using γ.disc_eq
  reduced_lower := γ.reduced_lower
  reduced_mid := by simpa using (conjugate_reduced_bounds γ).2.1
  reduced_upper := by simpa using (conjugate_reduced_bounds γ).2.2

/-- The leading coefficient of the involution `Reduced.conjInv` is `-c`: the reduced triple of
`-1 / γ'` has first entry `-c`. -/
theorem conjInv_a (γ : Reduced D) : (conjInv γ).a = -γ.c := rfl

/-- The involution `Reduced.conjInv` preserves the middle coefficient, so `ι` preserves the trace
of `γ`; the partial quotients of `-1 / γ'` are those of `γ` read backwards. -/
theorem conjInv_b (γ : Reduced D) : (conjInv γ).b = γ.b := rfl

/-- The constant coefficient of the involution `Reduced.conjInv` is `-a`: the reduced triple of
`-1 / γ'` has last entry `-a`. -/
theorem conjInv_c (γ : Reduced D) : (conjInv γ).c = -γ.a := rfl

theorem toReal_conjInv (γ : Reduced D) : (conjInv γ).toReal = -1 / γ.conj := by
  have hneg := (conjugate_reduced_bounds γ).1
  have ha : (γ.a:ℝ) ≠ 0 := by exact_mod_cast γ.a_pos.ne'
  have hc : (γ.c:ℝ) ≠ 0 := by exact_mod_cast hneg.ne
  have hp : 0 < (γ.b:ℝ)+Real.sqrt D := γ.reduced_lower
  have hd₀ : 0 < Real.sqrt (D:ℝ) := by linarith [γ.reduced_mid,γ.reduced_upper]
  have hd : (γ.b:ℝ)^2-4*(γ.a:ℝ)*γ.c = D := by exact_mod_cast γ.disc_eq
  have hden : -(γ.b:ℝ) - Real.sqrt D ≠ 0 := by linarith
  change (-(γ.b:ℝ)+Real.sqrt D)/(2*((-γ.c:ℤ):ℝ))= -1/((-(γ.b:ℝ)-Real.sqrt D)/(2*(γ.a:ℝ)))
  push_cast
  field_simp
  nlinarith only [hd,Real.sq_sqrt (Real.sqrt_pos.mp hd₀).le]

theorem conjInv_involutive (γ : Reduced D) : conjInv (conjInv γ) = γ := by cases γ; simp [conjInv]

end Reduced

/-- The involution `Reduced.conjInv` preserves and reflects the type-`A` condition `N γ = -1`: a
type-`A` element is fixed by `ι`, since `γ.conjInv = γ` exactly when `IsTypeA γ`
(`isTypeA_iff_conjInv_eq`). -/
theorem isTypeA_conjInv {D : ℤ} (γ : Reduced D) :
    IsTypeA γ.conjInv ↔ IsTypeA γ := by simp [isTypeA_iff,Reduced.conjInv]; omega

def IsSelfConjOrbit {m : ℕ} (O : Set (Reduced (fieldDisc m))) : Prop :=
  O.Nonempty ∧
    O.Finite ∧
    (∀ γ ∈ O, ∃ δ ∈ O, Real.gaussMap γ.toReal = δ.toReal) ∧
    (∀ γ ∈ O, ∀ δ ∈ O, ∃ k : ℕ, (Real.gaussMap^[k]) γ.toReal = δ.toReal) ∧
    (∀ γ ∈ O, γ.conjInv ∈ O) ∧
    (∀ γ ∈ O, ∀ δ ∈ O, Real.gaussMap γ.toReal = δ.toReal →
      Real.gaussMap (δ.conjInv).toReal = (γ.conjInv).toReal)

/-- Unfolding of `RealQuadratic.IsSelfConjOrbit`: a self-conjugate orbit is a nonempty finite set
of reduced triples that is closed under `φ`, connected by iterates of `φ`, stable under
`ι = Reduced.conjInv`, and satisfies the reflection identity `φ (ι (φ γ)) = ι γ`. -/
theorem isSelfConjOrbit_iff {m : ℕ} (O : Set (Reduced (fieldDisc m))) :
    IsSelfConjOrbit O ↔
      O.Nonempty ∧
        O.Finite ∧
        (∀ γ ∈ O, ∃ δ ∈ O, Real.gaussMap γ.toReal = δ.toReal) ∧
        (∀ γ ∈ O, ∀ δ ∈ O, ∃ k : ℕ, (Real.gaussMap^[k]) γ.toReal = δ.toReal) ∧
        (∀ γ ∈ O, γ.conjInv ∈ O) ∧
        (∀ γ ∈ O, ∀ δ ∈ O, Real.gaussMap γ.toReal = δ.toReal →
          Real.gaussMap (δ.conjInv).toReal = (γ.conjInv).toReal) := Iff.rfl

/-- A self-conjugate `φ`-orbit is nonempty: it is the `φ`-orbit of each of its elements, so the
empty set, on which every universal conjunct of `IsSelfConjOrbit` holds vacuously, is excluded. -/
theorem IsSelfConjOrbit.nonempty {m : ℕ} {O : Set (Reduced (fieldDisc m))}
    (h : IsSelfConjOrbit O) : O.Nonempty := h.1

/-- A self-conjugate `φ`-orbit is finite, so its type-`A` and type-`B` elements can be counted by
`Set.ncard`. -/
theorem IsSelfConjOrbit.finite {m : ℕ} {O : Set (Reduced (fieldDisc m))}
    (h : IsSelfConjOrbit O) : O.Finite := h.2.1

/-- A self-conjugate `φ`-orbit is closed under the Gauss map: the `φ`-image of an element of `O`
is the number of an element of `O`. -/
theorem IsSelfConjOrbit.gaussMap_mem {m : ℕ} {O : Set (Reduced (fieldDisc m))}
    (h : IsSelfConjOrbit O) {γ : Reduced (fieldDisc m)} (hγ : γ ∈ O) :
    ∃ δ ∈ O, Real.gaussMap γ.toReal = δ.toReal := h.2.2.1 _ hγ

/-- A self-conjugate `φ`-orbit is a single orbit: any two of its elements are connected by an
iterate of `φ`, so `O` is one `φ`-cycle rather than a union of cycles. -/
theorem IsSelfConjOrbit.single_orbit {m : ℕ} {O : Set (Reduced (fieldDisc m))}
    (h : IsSelfConjOrbit O) {γ δ : Reduced (fieldDisc m)} (hγ : γ ∈ O) (hδ : δ ∈ O) :
    ∃ k : ℕ, (Real.gaussMap^[k]) γ.toReal = δ.toReal := h.2.2.2.1 _ hγ _ hδ

/-- A self-conjugate `φ`-orbit is stable under the involution `ι γ = -1 / γ'`. -/
theorem IsSelfConjOrbit.conjInv_mem {m : ℕ} {O : Set (Reduced (fieldDisc m))}
    (h : IsSelfConjOrbit O) {γ : Reduced (fieldDisc m)} (hγ : γ ∈ O) : γ.conjInv ∈ O := h.2.2.2.2.1 _ hγ

theorem IsSelfConjOrbit.conjInv_comm {m : ℕ} {O : Set (Reduced (fieldDisc m))}
    (h : IsSelfConjOrbit O) {γ δ : Reduced (fieldDisc m)} (hγ : γ ∈ O) (hδ : δ ∈ O)
    (hφ : Real.gaussMap γ.toReal = δ.toReal) :
    Real.gaussMap (δ.conjInv).toReal = (γ.conjInv).toReal := h.2.2.2.2.2 _ hγ _ hδ hφ

end RealQuadratic
