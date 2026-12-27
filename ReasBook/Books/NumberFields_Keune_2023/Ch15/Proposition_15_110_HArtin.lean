/-
Copyright (c) 2026 Yankun Wang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yankun Wang
-/
module

public import NumberFields_Keune_2023.Ch15.Proposition_15_110_HDual

@[expose] public noncomputable section
universe u
open scoped NumberField nonZeroDivisors IsMulCommutative Pointwise
open IsDedekindDomain Filter Topology Module
namespace NumberField.NFHilbert
set_option backward.isDefEq.respectTransparency false
variable {K L : Type u} [Field K] [NumberField K] [Field L] [NumberField L] [Algebra K L]

open Modulus NFChange NFExist NFReciprocity NFTransport NFDescent _root_.IntermediateField ArtinAtModulus
variable [FiniteDimensional K L] [IsAbelianGalois K L]

lemma mk_surj (K : Type u) [Field K] [NumberField K] :
    Function.Surjective (ClassGroup.mk (R := 𝓞 K) K) := by
  intro c
  refine ClassGroup.induction K (P := fun a => ∃ I : (FractionalIdeal (𝓞 K)⁰ K)ˣ,
    ClassGroup.mk K I = a) ?_ c
  intro I
  exact ⟨I,rfl⟩

set_option maxHeartbeats 1800000 in
lemma equiv_artin (h : NumberField.IsHilbertClassField K L) :
    ∃ e : ClassGroup (𝓞 K) ≃* Gal(L/K), ∀ I : (FractionalIdeal (𝓞 K)⁰ K)ˣ,
      e (ClassGroup.mk K I) = full K L I := by
  let q := ClassGroup.mk (R := 𝓞 K) K
  have hq : q.ker ≤ (full K L).ker := fun I hi => (full_one h I).mpr hi
  let f := q.liftOfSurjective (mk_surj K) ⟨full K L,hq⟩
  have he (I : (FractionalIdeal (𝓞 K)⁰ K)ˣ) : f (q I) = full K L I :=
    q.liftOfRightInverse_comp_apply _ (Function.rightInverse_surjInv (mk_surj K))
      (G₃ := Gal(L/K)) ⟨full K L,hq⟩ I
  have hi : Function.Injective f := by
    apply f.ker_eq_bot_iff.mp
    apply bot_unique
    intro c hc
    obtain ⟨I,rfl⟩ := mk_surj K c
    exact Subgroup.mem_bot.mpr ((full_one h I).mp ((he I).symm.trans hc))
  have hs : Function.Surjective f := by
    intro σ
    obtain ⟨I,hI⟩ := (hilbert_artin h).2.1 σ
    exact ⟨q I,(he I).trans hI⟩
  exact ⟨MulEquiv.ofBijective f ⟨hi,hs⟩,he⟩

lemma prime_eval (h : NumberField.IsHilbertClassField K L)
    {e : ClassGroup (𝓞 K) ≃* Gal(L/K)}
    (he : ∀ I : (FractionalIdeal (𝓞 K)⁰ K)ˣ, e (ClassGroup.mk K I) = full K L I)
    (p : HeightOneSpectrum (𝓞 K)) :
    Abelianization.of (e (primeClass K p)) = generalizedFrobenius K L p := by
  rw [primeClass,← ClassGroup.mk_mk0 K,he]
  exact (hilbert_artin h).2.2 p (h.2.1 p)

end NumberField.NFHilbert
