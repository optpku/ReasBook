/-
Copyright (c) 2026 Yankun Wang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yankun Wang
-/
module

public import NumberFields_Keune_2023.Ch9.Proposition_9_176_Comparison
public import Mathlib.NumberTheory.NumberField.Cyclotomic.Embeddings
public import Mathlib.Analysis.Complex.Polynomial.Basic
public import Mathlib.NumberTheory.DirichletCharacter.Orthogonality
public import Mathlib.NumberTheory.NumberField.Cyclotomic.Galois
public import Mathlib.NumberTheory.NumberField.Discriminant.Basic
public import Mathlib.NumberTheory.NumberField.InfinitePlace.Basic
public import Mathlib.RingTheory.RootsOfUnity.AlgebraicallyClosed

/-! # Proposition 9.91 · Keune, *Number Fields* -/

public section

noncomputable section

universe u

namespace NumberField
set_option backward.isDefEq.respectTransparency false

variable (n : ℕ) [NeZero n] (L : Type u) [Field L] [NumberField L]
  [IsCyclotomicExtension {n} ℚ L] [IsAbelianGalois ℚ L]

set_option maxHeartbeats 1300000 in
open Classical in

theorem discr_eq_prod_conductor_of_isTotallyReal (K : IntermediateField ℚ L)
    (hK : ∀ w : InfinitePlace K, w.IsReal) :
    NumberField.discr K =
      ∏ χ : IsCyclotomicExtension.Rat.intermediateFieldEquivSubgroupChar n L ℂ K,
        (DirichletCharacter.conductor (χ : DirichletCharacter ℂ n) : ℤ) := by
  have he := NFCDF.formula n L K
  have hr : InfinitePlace.nrComplexPlaces K = 0 := nrComplexPlaces_eq_zero_iff.mpr ⟨hK⟩
  rw [← Int.sign_mul_natAbs (discr K),sign_discr,hr,pow_zero,one_mul,he,Nat.cast_prod]

set_option maxHeartbeats 1300000 in
open Classical in

theorem discr_cyclotomic_eq_sign_mul_prod_conductor :
    NumberField.discr L =
      (-1 : ℤ) ^ (n.totient / 2) *
        ∏ χ : IsCyclotomicExtension.Rat.intermediateFieldEquivSubgroupChar n L ℂ
            (⊤ : IntermediateField ℚ L),
          (DirichletCharacter.conductor (χ : DirichletCharacter ℂ n) : ℤ) := by
  have he := NFCDF.formula n L ⊤
  rw [discr_eq_discr_of_algEquiv _ IntermediateField.topEquiv] at he
  have hc : InfinitePlace.nrComplexPlaces L = n.totient/2 :=
    IsCyclotomicExtension.Rat.nrComplexPlaces_eq_totient_div_two n L
  rw [← Int.sign_mul_natAbs (discr L),sign_discr,hc,he,Nat.cast_prod]

open Classical in

theorem natAbs_discr_eq_prod_conductor_of_isCyclotomic (K : IntermediateField ℚ L) :
    (NumberField.discr K).natAbs =
      ∏ χ : IsCyclotomicExtension.Rat.intermediateFieldEquivSubgroupChar n L ℂ K,
        DirichletCharacter.conductor (χ : DirichletCharacter ℂ n) := NFCDF.formula n L K

end NumberField

namespace IsCyclotomicExtension.Rat

variable {n : ℕ} [NeZero n] {L : Type u} [Field L] [NumberField L]
  [IsCyclotomicExtension {n} ℚ L] [IsAbelianGalois ℚ L]

theorem intermediateFieldEquivSubgroupChar_top :
    intermediateFieldEquivSubgroupChar n L ℂ (⊤ : IntermediateField ℚ L) =
      ⊤ := (intermediateFieldEquivSubgroupChar n L ℂ).map_top

end IsCyclotomicExtension.Rat
