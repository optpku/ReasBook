/-
Copyright (c) 2026 Yankun Wang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yankun Wang
-/
module

public import NumberFields_Keune_2023.Ch9.Proposition_9_10_Induction
public import Mathlib.GroupTheory.PGroup

/-! # Proposition 9.9 · Keune, *Number Fields* -/

@[expose] public section

universe u v

namespace NFPrimary
open scoped NumberField
open NumberField NFUnique
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1400000 in
lemma primary (p : ℕ) [Fact p.Prime] (K : Type u) [Field K] [NumberField K]
    [IsAbelianGalois ℚ K] (hG : IsPGroup p Gal(K/ℚ)) : Inside K := by
  have hp := (Fact.out : p.Prime)
  have hrec (S : Finset ℕ) : ∀ (F : Type u) [Field F] [NumberField F] [IsAbelianGalois ℚ F],
      (∃ n : ℕ, Module.finrank ℚ F = p^n) →
      (∀ t : ℕ, t.Prime → t ≠ p → t ∉ S →
        Algebra.IsUnramifiedIn (𝓞 F) (Ideal.span ({(t:ℤ)} : Set ℤ))) → Inside F := by
    induction S using Finset.induction_on with
    | empty =>
      intro F _ _ _ hd hu
      obtain ⟨n,hn⟩ := hd
      have h : Away F p := fun t ht hne => hu t ht hne (Finset.notMem_empty _)
      rcases hp.eq_two_or_odd' with h2|ho
      · subst p
        exact ⟨_,by positivity,two_embed n F hn h⟩
      · exact ⟨_,pow_pos hp.pos _,odd_embed p ho n F hn h⟩
    | @insert q s hq ih =>
      intro F _ _ _ hd hu
      by_cases h : q.Prime ∧ q ≠ p
      · letI : Fact q.Prime := ⟨h.1⟩
        obtain ⟨n,hn⟩ := hd
        exact induction_step p q h.2 s ih F n hn hu
      · apply ih F hd
        intro t ht htp htS
        have hn : t ≠ q := by rintro rfl; exact h ⟨ht,htp⟩
        exact hu t ht htp (by simp [hn,htS])
  obtain ⟨S,hs⟩ := exists_finset_span_unramifiedIn K
  apply hrec S K _ (fun t ht _ htS => hs t ht htS)
  rw [← IsGalois.card_aut_eq_finrank]
  exact IsPGroup.iff_card.mp hG
end NFPrimary

namespace NumberFieldText.Ch9

set_option maxHeartbeats 1400000 in
/-- The p-primary case of cyclotomic containment for abelian number fields. -/
theorem exists_cyclotomic_algHom_of_isPGroup
    (K : Type u) [Field K] [NumberField K] [IsAbelianGalois ℚ K]
    (p : ℕ) [Fact p.Prime] (hG : IsPGroup p (K ≃ₐ[ℚ] K)) :
    ∃ n : ℕ, 0 < n ∧
      ∃ (E : Type) (_ : Field E) (_ : Algebra ℚ E),
        IsCyclotomicExtension {n} ℚ E ∧ Nonempty (K →ₐ[ℚ] E) :=
  by
    obtain ⟨n,hn,h⟩ := NFPrimary.primary p K hG
    letI : NeZero n := ⟨hn.ne'⟩
    exact ⟨n,hn,CyclotomicField n ℚ,inferInstance,inferInstance,
      CyclotomicField.isCyclotomicExtension _ _,h⟩

end NumberFieldText.Ch9
