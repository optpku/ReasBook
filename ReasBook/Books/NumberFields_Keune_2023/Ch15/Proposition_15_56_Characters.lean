/-
Copyright (c) 2026 Yankun Wang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yankun Wang
-/
module

public import NumberFields_Keune_2023.Ch15.Remark_15_11_Kernel
public import NumberFields_Keune_2023.Ch13.Proposition_13_104_Conductor
public import NumberFields_Keune_2023.Ch13.Proposition_13_99_PrimeValue

@[expose] public noncomputable section
universe u
open scoped NumberField nonZeroDivisors IsMulCommutative Pointwise
open IsDedekindDomain Filter Topology Module
namespace NumberField.NFSplit
set_option backward.isDefEq.respectTransparency false
variable {K L : Type u} [Field K] [NumberField K] [Field L] [NumberField L] [Algebra K L]

open Modulus NFChange NFTransport NFReciprocity
variable [FiniteDimensional K L] [IsAbelianGalois K L]

lemma on_kernel (m : Modulus K) (ψ : DirichletChar K m)
    (hh : ∀ I : (m.induce L).coprimeSubgroup, ψ (RayClassGroup.mk m (m.normHom L I)) = 1) :
    ψ ∈ DirichletChar.conormKernel m L := by
  apply (DirichletChar.mem_conormKernel_iff m L).mpr
  apply MonoidHom.ext
  intro z
  obtain ⟨I,rfl⟩ := QuotientGroup.mk_surjective z
  exact hh I

set_option maxHeartbeats 1800000 in
/-- Evaluate each Galois character at the conductor of its representative at
the stated level, even when the auxiliary Artin modulus is larger. -/
lemma representative {m d : Modulus K} (hm : m.IsRepresentableModulo L)
    (hmd : m ≤ d) (hd : d.IsArtinMapFor L (full K L)) (ξ : Gal(L/K) →* ℂˣ) :
    ∃ χ ∈ DirichletChar.conormKernel m L, ∀ (I : d.coprimeSubgroup)
      (J : (conductor χ).coprimeSubgroup), I.val = J.val →
      ξ (full K L I.val) = primitiveCharacter χ (RayClassGroup.mk _ J) := by
  let γ := (d.dualArtin L (full K L) hd.1 ξ).val
  have hg : γ ∈ DirichletChar.conormKernel d L :=
    on_kernel d γ ((NFCharacter.norm_iff d hd γ).mp (d.dualArtin L (full K L) hd.1 ξ).property)
  have hc : conductor γ ≤ m := (le_iff_dvd _ _).mpr (hm d γ hg)
  let χ := (primitiveCharacter γ).comp (RayClassGroup.transition hc)
  have he : rayCharacterPullback m χ = rayCharacterPullback d γ :=
    (NFCharacter.pullback_transition hc (primitiveCharacter γ)).trans
      (rayCharacterPullback_eq_of_induces (primitiveCharacter_induces γ))
  have hχ : χ ∈ DirichletChar.conormKernel m L := by
    apply on_kernel
    exact (NFTransport.trivial (dual d hd ξ).val m χ he).mp (dual d hd ξ).property
  refine ⟨χ,hχ,?_⟩
  have hh : χ.comp (RayClassGroup.transition hmd) = γ :=
    rayCharacterPullback_injective d ((NFCharacter.pullback_transition hmd χ).trans he)
  intro I J hij
  have hi := primitiveCharacter_induces χ
    (⟨I.val,coprimeSubgroup_le hmd I.property⟩ : m.coprimeSubgroup)
  change γ (RayClassGroup.mk d I) = _
  rw [← hh]
  exact hi.trans (congrArg (fun b => primitiveCharacter χ (RayClassGroup.mk _ b))
    (Subtype.ext hij))

open scoped Classical in
lemma free {d : Modulus K} (ψ : DirichletChar K d)
    (p : HeightOneSpectrum (𝓞 K)) (hp : ψ.IsTrivialAtPrime p.asIdeal) :
    ¬ p.asIdeal ∣ d.finitePart := by
  rintro h
  obtain ⟨I,hI,_⟩ := hp
  have he := I.property p ((finiteExponent_pos_iff_dvd d p).mpr h)
  rw [hI,FractionalIdeal.count_maximal,if_pos rfl] at he
  exact one_ne_zero he

set_option maxHeartbeats 1800000 in
lemma transfer_prime {F : Type u} [Field F] [NumberField F] [Algebra K F] [FiniteDimensional K F]
    {d : Modulus K} (ψ : DirichletChar K d)
    (p : HeightOneSpectrum (𝓞 K)) (hp : ψ.IsTrivialAtPrime p.asIdeal)
    (q : HeightOneSpectrum (𝓞 F)) [q.asIdeal.LiesOver p.asIdeal] :
    (DirichletChar.conorm d F ψ).IsTrivialAtPrime q.asIdeal := by
  have hq : ¬ q.asIdeal ∣ (d.induce F).finitePart := by
    intro hd
    apply free ψ p hp
    rw [Ideal.dvd_iff_le,induce_finitePart,Ideal.map_le_iff_le_comap] at hd
    exact Ideal.dvd_iff_le.mpr (hd.trans_eq (q.asIdeal.over_def p.asIdeal).symm)
  letI := q.isMaximal
  letI := p.isMaximal
  let J : (d.induce F).coprimeSubgroup := ⟨_,prime_mem _ q hq⟩
  refine ⟨J,rfl,?_⟩
  obtain ⟨I,hI,hi⟩ := hp
  have hN : d.normHom F J = I ^ q.asIdeal.inertiaDeg (𝓞 K) := by
    apply Subtype.ext
    apply Units.ext
    change (relNorm K F (Units.mk0 (q.asIdeal : FractionalIdeal (𝓞 F)⁰ F)
      (by simpa using q.ne_bot))).val = (I.val ^ q.asIdeal.inertiaDeg (𝓞 K)).val
    rw [relNorm_coeIdeal K F q.asIdeal q.ne_bot,
      Ideal.relNorm_eq_pow_of_isMaximal q.asIdeal p.asIdeal,FractionalIdeal.coeIdeal_pow,
      Units.val_pow_eq_pow_val,hI]
  change ψ (RayClassGroup.mk d (d.normHom F J)) = 1
  change ψ (RayClassGroup.mk d I) = 1 at hi
  rw [hN,map_pow,map_pow,hi,one_pow]
end NumberField.NFSplit
