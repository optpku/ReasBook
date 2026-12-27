/-
Copyright (c) 2026 Yankun Wang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yankun Wang
-/
module

public import Mathlib.Analysis.Complex.Polynomial.Basic
public import NumberFields_Keune_2023.Ch18.Lemma_18_34
public import Mathlib.RingTheory.RootsOfUnity.AlgebraicallyClosed
public import Mathlib.NumberTheory.MulChar.Duality
public import NumberFields_Keune_2023.Ch18.Definition_18_40_CharacterIdempotent
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Algebra.MonoidAlgebra.Module
public import Mathlib.LinearAlgebra.LinearIndependent.Basic
public import Mathlib.LinearAlgebra.Span.Basic

@[expose] public section

noncomputable section

universe u

namespace NumberField

open Classical in

def fourierCoeff {G : Type u} [Group G] [Fintype G] (α : MonoidAlgebra ℂ G)
    (χ : G →* ℂˣ) : ℂ :=
  ∑ σ : G, α.coeff σ * (χ σ : ℂ)

open Classical in
/-- Unfolding of the Fourier coefficient: `fourierCoeff α χ = ∑_{σ ∈ G} a_σ χ(σ)`, the sum of the
coefficients `a_σ` of `α` at the group elements weighted by the character values `χ(σ)`. -/
theorem fourierCoeff_def {G : Type u} [Group G] [Fintype G] (α : MonoidAlgebra ℂ G)
    (χ : G →* ℂˣ) : fourierCoeff α χ = ∑ σ : G, α.coeff σ * (χ σ : ℂ) := by
  rfl

open Classical in
/-- The Fourier coefficient is additive in the group algebra element: the `χ`-coordinate of
`α + β` is the sum of the `χ`-coordinates of `α` and `β`. -/
theorem fourierCoeff_add {G : Type u} [Group G] [Fintype G] (α β : MonoidAlgebra ℂ G)
    (χ : G →* ℂˣ) : fourierCoeff (α + β) χ = fourierCoeff α χ + fourierCoeff β χ := by
  classical
  simp only [fourierCoeff, MonoidAlgebra.coeff_add, Finsupp.add_apply, add_mul, Finset.sum_add_distrib]

open Classical in
/-- The Fourier coefficient is `ℂ`-homogeneous in the group algebra element: the `χ`-coordinate of
`c • α` is `c` times the `χ`-coordinate of `α`. -/
theorem fourierCoeff_smul {G : Type u} [Group G] [Fintype G] (c : ℂ) (α : MonoidAlgebra ℂ G)
    (χ : G →* ℂˣ) : fourierCoeff (c • α) χ = c * fourierCoeff α χ := by
  classical
  simp only [fourierCoeff, MonoidAlgebra.coeff_smul, Finsupp.smul_apply, smul_eq_mul, mul_assoc,
    Finset.mul_sum]

open Classical in

theorem characterIdempotent_linearIndependent (G : Type u) [Group G] [Fintype G]
    [IsMulCommutative G] :
    LinearIndependent ℂ (fun χ : G →* ℂˣ ↦ characterIdempotent χ) := by
  classical
  letI : CommGroup G := { ‹Group G› with mul_comm := mul_comm' }
  have hc : Nat.card (G →* ℂˣ) = Nat.card G := by
    have h := Nat.card_congr
      (CommGroup.monoidHom_mulEquiv_of_hasEnoughRootsOfUnity G ℂ).some.toEquiv
    exact h
  haveI : Finite (G →* ℂˣ) := by
    have hp : 0 < Nat.card (G →* ℂˣ) := by rw [hc]; exact Nat.card_pos
    exact (Nat.card_pos_iff.mp hp).2
  letI : Fintype (G →* ℂˣ) := Fintype.ofFinite _
  rw [Fintype.linearIndependent_iff]
  intro c h η
  have hη := congrArg (fun a : MonoidAlgebra ℂ G => a * characterIdempotent η) h
  simp only [Finset.sum_mul, smul_mul_assoc, zero_mul] at hη
  rw [Finset.sum_eq_single η] at hη
  · have hi : characterIdempotent η * characterIdempotent η = characterIdempotent η := by
      simp [characterIdempotent_mul_eq]
    rw [hi] at hη
    have hn : (Nat.card G : ℂ) ≠ 0 :=
      Nat.cast_ne_zero.mpr (Nat.ne_of_gt Nat.card_pos)
    have he : (characterIdempotent η).coeff 1 ≠ 0 := by
      simp [characterIdempotent_coeff]
    have hz := congrArg (fun a : MonoidAlgebra ℂ G => a.coeff 1) hη
    simp only [MonoidAlgebra.coeff_smul, Finsupp.smul_apply, smul_eq_mul, MonoidAlgebra.coeff_zero] at hz
    exact (mul_eq_zero.mp hz).resolve_right he
  · intro χ _ hχη
    have ho : characterIdempotent χ * characterIdempotent η = 0 := by
      first
      | exact characterIdempotent_orthogonal hχη
      | exact characterIdempotent_orthogonal χ η hχη
      | simp [characterIdempotent_mul_eq, hχη]
    rw [ho, smul_zero]
  · simp

open Classical in

theorem characterIdempotent_expansion (G : Type u) [Group G] [Fintype G] [IsMulCommutative G]
    [Fintype (G →* ℂˣ)] (α : MonoidAlgebra ℂ G) :
    α = ∑ χ : G →* ℂˣ, fourierCoeff α χ • characterIdempotent χ := by
  classical
  letI : CommGroup G := { ‹Group G› with mul_comm := mul_comm' }
  have hc : Nat.card (G →* ℂˣ) = Nat.card G := by
    have h := Nat.card_congr
      (CommGroup.monoidHom_mulEquiv_of_hasEnoughRootsOfUnity G ℂ).some.toEquiv
    exact h
  have hn : (Nat.card G : ℂ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Nat.ne_of_gt Nat.card_pos)
  have hsum (x : G) : (∑ χ : G →* ℂˣ, (χ x : ℂ)) =
      if x = 1 then (Nat.card G : ℂ) else 0 := by
    by_cases hx : x = 1
    · subst x
      rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card] at hc
      simp [Nat.card_eq_fintype_card, hc]
    · rw [if_neg hx]
      have hex : ∃ ψ : G →* ℂˣ, ψ x ≠ 1 := by
        exact CommGroup.exists_apply_ne_one_of_hasEnoughRootsOfUnity G ℂ hx
      obtain ⟨ψ, hψ⟩ := hex
      have hp : (ψ x : ℂ) ≠ 1 := by
        intro h
        apply hψ
        exact Units.ext h
      have he : (ψ x : ℂ) * (∑ χ : G →* ℂˣ, (χ x : ℂ)) =
          ∑ χ : G →* ℂˣ, (χ x : ℂ) := by
        rw [Finset.mul_sum]
        calc
          _ = ∑ χ : G →* ℂˣ, ((ψ * χ) x : ℂ) := by
            simp only [MonoidHom.mul_apply, Units.val_mul]
          _ = _ := Fintype.sum_equiv (Equiv.mulLeft ψ) _ _ (fun χ => rfl)
      have hz : ((ψ x : ℂ) - 1) * (∑ χ : G →* ℂˣ, (χ x : ℂ)) = 0 := by
        rw [sub_mul, one_mul, he, sub_self]
      exact (mul_eq_zero.mp hz).resolve_left (sub_ne_zero.mpr hp)
  apply MonoidAlgebra.ext
  apply Finsupp.ext
  intro g
  have hcoeff (s : Finset (G →* ℂˣ)) (f : (G →* ℂˣ) → MonoidAlgebra ℂ G) :
      (∑ χ ∈ s, f χ).coeff g = ∑ χ ∈ s, (f χ).coeff g := by
    induction s using Finset.induction_on with
    | empty => simp
    | @insert a s ha ih => simp [Finset.sum_insert, ha]
  rw [hcoeff]
  simp only [MonoidAlgebra.coeff_smul, Finsupp.smul_apply, smul_eq_mul, fourierCoeff_def,
    Finset.sum_mul]
  rw [Finset.sum_comm]
  have hinner (x : G) :
      (∑ χ : G →* ℂˣ, α.coeff x * (χ x : ℂ) * (characterIdempotent χ).coeff g) =
        α.coeff x * (Nat.card G : ℂ)⁻¹ * (∑ χ : G →* ℂˣ, (χ (x * g⁻¹) : ℂ)) := by
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro χ _
    simp [characterIdempotent_coeff, Nat.card_eq_fintype_card]
    ring
  simp_rw [hinner, hsum]
  rw [Finset.sum_eq_single g]
  · simp
  · intro x _ hx
    simp [mul_inv_eq_one, hx]
  · simp

open Classical in

theorem characterIdempotent_span_eq_top (G : Type u) [Group G] [Fintype G] [IsMulCommutative G]
    [Fintype (G →* ℂˣ)] :
    Submodule.span ℂ (Set.range (fun χ : G →* ℂˣ ↦ characterIdempotent χ)) = ⊤ := by
  classical
  apply top_unique
  intro α _
  rw [characterIdempotent_expansion G α]
  apply Submodule.sum_mem
  intro χ _
  exact Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_range_self χ))

end NumberField
