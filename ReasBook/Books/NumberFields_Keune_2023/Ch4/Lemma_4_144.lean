/-
Copyright (c) 2026 Yankun Wang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yankun Wang
-/
module

public import NumberFields_Keune_2023.Ch4.Lemma_4_144_SumTwoSquares
public import Mathlib.RingTheory.Ideal.Norm.AbsNorm
public import Mathlib.LinearAlgebra.Basis.Fin
public import Mathlib.Tactic.IntervalCases
public import Mathlib.Tactic.FinCases
public import Mathlib.Tactic.Linarith

/-! # Lemma 4.77 · Keune, *Number Fields* -/

@[expose] public section

noncomputable section

namespace NumberField

open Submodule.IsPrincipal

private def gaussianCoordinates : GaussianInt ≃ₗ[ℤ] ℤ × ℤ :=
  AddEquiv.toIntLinearEquiv {
    toFun := fun z ↦ (z.re,z.im)
    invFun := fun z ↦ ⟨z.1,z.2⟩
    map_add' := fun _ _ ↦ rfl
    left_inv := fun _ ↦ rfl
    right_inv := fun _ ↦ rfl }

private def gaussianBasis : Module.Basis (Fin 2) ℤ GaussianInt :=
  (Module.Basis.finTwoProd ℤ).map gaussianCoordinates.symm

private lemma cardQuot_gaussian_span (z : GaussianInt) :
    Submodule.cardQuot (Ideal.span {z}) = z.norm.natAbs := by
  letI := Module.Free.of_basis gaussianBasis
  letI := Module.Finite.of_basis gaussianBasis
  rw [← Ideal.absNorm_apply, Ideal.absNorm_span_singleton, Algebra.norm_eq_matrix_det gaussianBasis]
  congr 1
  rw [Matrix.det_fin_two]
  simp [Algebra.leftMulMatrix_apply, LinearMap.toMatrix_apply, gaussianBasis,
    gaussianCoordinates, Zsqrtd.norm, Zsqrtd.re_mul, Zsqrtd.im_mul]

private lemma card_gaussian_units : Nat.card GaussianIntˣ = 4 := by
  let unitsList : Fin 4 → GaussianInt := ![⟨1,0⟩, ⟨-1,0⟩, ⟨0,1⟩, ⟨0,-1⟩]
  have norm_one (i : Fin 4) : (unitsList i).norm = 1 := by
    fin_cases i <;> decide
  let f (i : Fin 4) : GaussianIntˣ :=
    ((Zsqrtd.norm_eq_one_iff' (by decide : (-1:ℤ) ≤ 0) _).mp (norm_one i)).unit
  have hf (i : Fin 4) : (f i : GaussianInt) = unitsList i := IsUnit.unit_spec _
  suffices Function.Bijective f from by
    simpa using (Nat.card_congr (Equiv.ofBijective f this)).symm
  constructor
  · intro i j hij
    have e := congrArg (fun u : GaussianIntˣ ↦ (u : GaussianInt)) hij
    rw [hf,hf] at e
    exact (by decide : ∀ i j : Fin 4, unitsList i = unitsList j → i = j) i j e
  · intro u
    have e := (Zsqrtd.norm_eq_one_iff' (by decide : (-1:ℤ) ≤ 0) (u : GaussianInt)).mpr u.isUnit
    let a := (u : GaussianInt).re
    let b := (u : GaussianInt).im
    have e' : a*a + b*b = 1 := by simpa [a,b,Zsqrtd.norm] using e
    have ha : -1 ≤ a ∧ a ≤ 1 := by constructor <;> nlinarith [sq_nonneg b]
    have hb : -1 ≤ b ∧ b ≤ 1 := by constructor <;> nlinarith [sq_nonneg a]
    have coord (i : Fin 4) (h₁ : (unitsList i).re = a) (h₂ : (unitsList i).im = b) : f i = u :=
      Units.ext (by rw [hf]; exact Zsqrtd.ext h₁ h₂)
    have choices : ∀ a b : ℤ, -1 ≤ a → a ≤ 1 → -1 ≤ b → b ≤ 1 → a*a + b*b = 1 →
        ∃ i : Fin 4, (unitsList i).re = a ∧ (unitsList i).im = b := by
      intro a b ha₁ ha₂ hb₁ hb₂ hab
      interval_cases a <;> interval_cases b <;> norm_num at hab <;>
        first | exact ⟨0,rfl,rfl⟩ | exact ⟨1,rfl,rfl⟩
              | exact ⟨2,rfl,rfl⟩ | exact ⟨3,rfl,rfl⟩
    obtain ⟨i,hi,hj⟩ := choices a b ha.1 ha.2 hb.1 hb.2 e'
    exact ⟨i,coord i hi hj⟩

theorem E_eq_card_ideals {n : ℕ} (hn : n ≠ 0) :
    E n = Nat.card {𝔞 : Ideal GaussianInt // Submodule.cardQuot 𝔞 = n} := by
  let ideals := {I : Ideal GaussianInt // Submodule.cardQuot I = n}
  let elements := {z : GaussianInt // z.norm.natAbs = n}
  have principal (I : ideals) (u : GaussianIntˣ) :
      Ideal.span {generator I.1 * (u : GaussianInt)} = I.1 := by
    rw [Ideal.span_singleton_mul_right_unit u.isUnit, Ideal.span_singleton_generator]
  let f (iu : ideals × GaussianIntˣ) : elements := ⟨generator iu.1.1 * (iu.2 : GaussianInt), by
    rw [← cardQuot_gaussian_span, principal, iu.1.2]⟩
  have bij : Function.Bijective f := by
    constructor
    · rintro ⟨I,u⟩ ⟨J,v⟩ h
      have hz := congrArg Subtype.val h
      change generator I.1 * (u : GaussianInt) = generator J.1 * (v : GaussianInt) at hz
      have hIJ : I = J := Subtype.ext ((principal I u).symm.trans ((congrArg
        (fun z : GaussianInt ↦ Ideal.span {z}) hz).trans (principal J v)))
      subst J
      have hgen : generator I.1 ≠ 0 := by
        intro h0
        have h := cardQuot_gaussian_span (generator I.1)
        rw [Ideal.span_singleton_generator, I.2, h0] at h
        exact hn (by simpa [Zsqrtd.norm] using h)
      exact Prod.ext rfl (Units.ext (mul_left_cancel₀ hgen hz))
    · intro z
      let I : ideals := ⟨Ideal.span {z.1}, (cardQuot_gaussian_span z.1).trans z.2⟩
      obtain ⟨u,hu⟩ := associated_generator_span_self z.1
      exact ⟨(I,u),Subtype.ext hu⟩
  change Nat.card {p : ℤ × ℤ // p.1 ^ 2 + p.2 ^ 2 = (n : ℤ)} / 4 = Nat.card ideals
  rw [card_repPairs_eq_card_gaussianInt_norm, ← Nat.card_congr (Equiv.ofBijective f bij),
    Nat.card_prod, card_gaussian_units, Nat.mul_div_left _ (by decide)]

end NumberField
