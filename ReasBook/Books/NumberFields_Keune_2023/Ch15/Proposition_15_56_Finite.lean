/-
Copyright (c) 2026 Yankun Wang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yankun Wang
-/
module

public import NumberFields_Keune_2023.Ch15.Proposition_15_56_Small
public import NumberFields_Keune_2023.Ch15.Proposition_15_56_Degrees
public import NumberFields_Keune_2023.Ch15.Proposition_15_56_Reduction
public import NumberFields_Keune_2023.Ch7.Theorem_7_84_SplitsCompletely

@[expose] public noncomputable section
universe u
open scoped NumberField nonZeroDivisors IsMulCommutative Pointwise
open IsDedekindDomain Filter Topology Module
namespace NumberField.NFSplit
set_option backward.isDefEq.respectTransparency false
variable {K L : Type u} [Field K] [NumberField K] [Field L] [NumberField L] [Algebra K L]

open Modulus MulAction _root_.IntermediateField
variable [FiniteDimensional K L] [IsAbelianGalois K L]

set_option maxHeartbeats 1800000 in
lemma finite_base {V E : Type u} [Field V] [NumberField V] [Field E] [NumberField E]
    [Algebra K V] [Algebra K E] [Algebra V E] [Algebra L E]
    [IsScalarTower K V E] [IsScalarTower K L E] [FiniteDimensional K V] [FiniteDimensional V E]
    [IsAbelianGalois V E]
    (m : Modulus K) (hm : m.IsRepresentableModulo L) (p : Ideal (𝓞 K)) [p.IsMaximal]
    (h : ∀ χ ∈ DirichletChar.conormKernel m L, (primitiveCharacter χ).IsTrivialAtPrime p)
    (hi : Function.Injective ((AlgEquiv.restrictNormalHom L).comp
      (AlgEquiv.restrictScalarsHom K) : Gal(E/V) →* Gal(L/K)))
    {q : ℕ} (hq : q.Prime) (he : finrank V E = q) (hz : (primitiveRoots q V).Nonempty)
    (R : Ideal (𝓞 V)) [R.IsMaximal] [R.LiesOver p]
    (Q : Ideal (𝓞 E)) [Q.IsMaximal] [Q.LiesOver R] :
    stabilizer Gal(E/V) Q = ⊥ := by
  letI : Fact q.Prime := ⟨hq⟩
  letI : IsCyclic Gal(E/V) := isCyclic_of_prime_card ((IsGalois.card_aut_eq_finrank V E).trans he)
  let r : HeightOneSpectrum (𝓞 V) := (HeightOneSpectrum.equivMaximalSpectrum
    (RingOfIntegers.not_isField V)).symm ⟨R,inferInstance⟩
  let P : HeightOneSpectrum (𝓞 K) := (HeightOneSpectrum.equivMaximalSpectrum
    (RingOfIntegers.not_isField K)).symm ⟨p,inferInstance⟩
  let t : HeightOneSpectrum (𝓞 E) := (HeightOneSpectrum.equivMaximalSpectrum
    (RingOfIntegers.not_isField E)).symm ⟨Q,inferInstance⟩
  letI : t.asIdeal.LiesOver r.asIdeal := inferInstanceAs (Q.LiesOver R)
  letI : r.asIdeal.LiesOver P.asIdeal := inferInstanceAs (R.LiesOver p)
  have hn : 1 < finrank V E := he.symm ▸ hq.one_lt
  have hz' : (primitiveRoots (finrank V E) V).Nonempty := he.symm ▸ hz
  apply cyclic_finite hn hz' r _ t
  refine transfer (F := V) (E := E) m hm ((AlgEquiv.restrictNormalHom L).comp (AlgEquiv.restrictScalarsHom K)) (fun _ => rfl) hi hn hz' {r} ∅ ?_ (fun v hv => hv.elim)
  rintro χ hχ _ rfl
  exact transfer_prime (primitiveCharacter χ) P (h χ hχ) r

set_option maxHeartbeats 1800000 in
lemma impossible_prime {F : Type u} [Field F] [NumberField F] [Algebra K F] [Algebra F L]
    [IsScalarTower K F L] [FiniteDimensional K F] [FiniteDimensional F L] [IsAbelianGalois F L] (m : Modulus K) (hm : m.IsRepresentableModulo L)
    (p : Ideal (𝓞 K)) [p.IsMaximal]
    (h : ∀ χ ∈ DirichletChar.conormKernel m L, (primitiveCharacter χ).IsTrivialAtPrime p)
    (P : Ideal (𝓞 L)) [P.IsMaximal] [P.LiesOver p] :
    ∀ {q : ℕ}, q.Prime → finrank F L = q → stabilizer Gal(L/F) P = ⊤ → False := by
  intro q hq hf ht
  obtain ⟨E,fe,ne,ae,ge,A,B,a,hs,hb,he,hz⟩ := auxiliary hq hf
  letI : Algebra L E := (A.val.comp a.toAlgHom).toRingHom.toAlgebra
  letI : IsScalarTower F L E := IsScalarTower.of_algebraMap_eq (R := F) (S := L) (A := E)
    (fun x => (A.val.comp a.toAlgHom).commutes x |>.symm)
  letI : Algebra K E := ((algebraMap F E).comp (algebraMap K F)).toAlgebra
  letI : IsScalarTower K F E := IsScalarTower.of_algebraMap_eq (R := K) (S := F) (A := E) fun _ => rfl
  letI : IsScalarTower K L E := IsScalarTower.of_algebraMap_eq (R := K) (S := L) (A := E)
    (fun x => by rw [IsScalarTower.algebraMap_apply K F E,IsScalarTower.algebraMap_apply K F L,
      ← IsScalarTower.algebraMap_apply F L E])
  letI : IsScalarTower K B E := IsScalarTower.of_algebraMap_eq (R := K) (S := B) (A := E)
    (fun x => by rw [IsScalarTower.algebraMap_apply K F E,IsScalarTower.algebraMap_apply K F B,
      ← IsScalarTower.algebraMap_apply F B E])
  letI : FiniteDimensional L E := Module.Finite.of_restrictScalars_finite F L E
  letI : IsAbelianGalois L E := IsAbelianGalois.tower_top F L E
  letI : Algebra.IsIntegral (𝓞 L) (𝓞 E) := IsIntegralClosure.isIntegral_algebra _ E
  letI : Algebra.IsIntegral (𝓞 B) (𝓞 E) := IsIntegralClosure.isIntegral_algebra _ E
  obtain ⟨Q,hQ,hQP⟩ := Ideal.exists_maximal_ideal_liesOver_of_isIntegral (S := 𝓞 E) P
  let R := Q.under (𝓞 B)
  letI : R.IsMaximal := Ideal.IsMaximal.under _ _
  letI : Q.LiesOver R := ⟨rfl⟩
  letI : Q.LiesOver p := Ideal.LiesOver.trans Q P p
  letI : R.LiesOver p := Ideal.LiesOver.tower_bot Q R p
  have hbot := finite_base m hm p h (joint_injective A B a hs (fun _ => rfl)) hq he hz R Q
  have hc := compare (K := F) P R Q hbot
  rw [ht,Subgroup.card_top,IsGalois.card_aut_eq_finrank,hf] at hc
  exact hb.not_ge hc

open scoped Classical in
lemma finite_full (m : Modulus K) (hm : m.IsRepresentableModulo L)
    (p : Ideal (𝓞 K)) [p.IsMaximal]
    (h : ∀ χ ∈ DirichletChar.conormKernel m L, (primitiveCharacter χ).IsTrivialAtPrime p)
    (P : Ideal (𝓞 L)) [P.IsMaximal] [P.LiesOver p] :
    stabilizer Gal(L/K) P = ⊥ := by
  by_contra hn
  obtain ⟨q,hq,F,hf,ht⟩ := prime_part P hn
  exact impossible_prime (F := F) m hm p h P hq hf ht

end NumberField.NFSplit
