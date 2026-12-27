/-
Copyright (c) 2026 Yankun Wang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yankun Wang
-/
module

public import NumberFields_Keune_2023.Ch15.Theorem_15_81_ConductorUnits
public import NumberFields_Keune_2023.Ch15.Theorem_15_59
public import Mathlib.RingTheory.Unramified.Locus

/-! # Theorem 15.51 · Keune, *Number Fields* -/

@[expose] public section

open scoped NumberField
open IsDedekindDomain

namespace NumberField

universe u

/-- Every finite prime ramifying in an abelian extension divides its
conductor. -/
theorem dvd_extensionConductor_finitePart_of_ramified
    {K L : Type u} [Field K] [Field L] [NumberField K] [NumberField L]
    [Algebra K L] [IsAbelianGalois K L] (f : Modulus K) (hf : f.IsExtensionConductor L)
    (p : HeightOneSpectrum (𝓞 K)) (hp : ¬ Algebra.IsUnramifiedIn (𝓞 L) p.asIdeal) :
    p.asIdeal ∣ f.finitePart := by
  by_contra h
  apply hp
  letI : Algebra.IsIntegral (𝓞 K) (𝓞 L) := IsIntegralClosure.isIntegral_algebra _ L
  letI : FaithfulSMul (𝓞 K) (𝓞 L) := FaithfulSMul.of_field_isFractionRing _ _ K L
  obtain ⟨Q⟩ := Ideal.nonempty_primesOver (S := 𝓞 L) p.asIdeal
  let q : HeightOneSpectrum (𝓞 L) := ⟨Q.val,Q.property.1,Ideal.ne_bot_of_mem_primesOver p.ne_bot Q.property⟩
  letI : q.asIdeal.LiesOver p.asIdeal := Q.property.2
  obtain ⟨a,ha,hb⟩ := HeightOneSpectrum.exists_adicCompletion_algebra (K := K) (L := L) p q
  letI := Modulus.NFLocalRay.local_finite p q
  obtain ⟨θ,hθ⟩ := NFIndex.exists_symbol L p
  apply (isUnramifiedIn_iff_completionUnits_le_normGroup p q).mpr
  rw [← ker_of_isFiniteArtinAt (𝔮 := q) θ hθ]
  exact NFUnram.kernel_at_good p hf.1 h θ hθ

/-- Every infinite prime ramifying in an abelian extension divides its
conductor. -/
theorem mem_extensionConductor_infinitePart_of_ramified
    {K L : Type u} [Field K] [Field L] [NumberField K] [NumberField L]
    [Algebra K L] [IsAbelianGalois K L] (f : Modulus K) (hf : f.IsExtensionConductor L)
    (w : InfinitePlace K) (hw : ¬ w.IsUnramifiedIn L) : w ∈ f.infinitePart := by
  by_contra h
  exact hw (InfinitePlace.isUnramifiedIn_of_isAbelianGalois_of_notMem_infinitePart f hf w h)

end NumberField
