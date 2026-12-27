/-
Copyright (c) 2026 Yankun Wang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yankun Wang
-/
module

public import NumberFields_Keune_2023.Ch14.Lemma_14_13
public import NumberFields_Keune_2023.Ch14.Lemma_14_12
public import NumberFields_Keune_2023.Ch14.Exercise_14_40_LocalNorm

@[expose] public noncomputable section
open IsDedekindDomain
open scoped NumberField
namespace NumberField.NFHasse
universe u
variable {K L : Type u} [Field K] [Field L] [NumberField K] [NumberField L]
  [Algebra K L] [FiniteDimensional K L] [IsGalois K L]
set_option backward.isDefEq.respectTransparency false

set_option maxHeartbeats 1200000 in
lemma everywhere {a : Kˣ} (ha : a ∈ normUnitsSubgroup K L) :
    IsLocalNormEverywhere K L a := by
  obtain ⟨b,rfl⟩ := ha
  constructor
  · intro p q hq alg hcont ht
    letI := Modulus.NFLocalRay.local_finite p q
    obtain ⟨c,hc⟩ := exists_global_element_with_local_norm p q b.val
    let y : (p.adicCompletion K)ˣ := Units.map (algebraMap K (p.adicCompletion K))
      (Units.map (Algebra.norm K : L →* K) b)
    have hn : algebraMap L (q.adicCompletion L) c ≠ 0 := by
      intro h
      apply y.ne_zero
      change algebraMap K (p.adicCompletion K) (Algebra.norm K b.val) = 0
      rw [← hc,h,Algebra.norm_zero]
    exact ⟨Units.mk0 _ hn,Units.ext hc⟩
  · intro v w hw
    obtain ⟨c,hc⟩ := exists_global_unit_with_infinite_local_norm v w b
    exact ⟨Units.map (algebraMap L w.Completion) c,hc⟩

set_option maxHeartbeats 1200000 in
lemma prime_power [IsCyclic Gal(L/K)] {a : Kˣ} (ha : IsLocalNormEverywhere K L a)
    (p : HeightOneSpectrum (𝓞 K)) (t : ℕ) (hp : p.asIdeal ^ t ≠ ⊥) (ht : 1 ≤ t) :
    a ∈ Modulus.normUnitsOneModSubgroup (Modulus.ofIdeal (p.asIdeal ^ t) hp) L := by
  letI : Module.Finite (𝓞 K) (𝓞 L) := IsIntegralClosure.finite (𝓞 K) K L (𝓞 L)
  obtain ⟨⟨Q,hQ,hQp⟩⟩ := Ideal.nonempty_primesOver (S := 𝓞 L) p.asIdeal
  let q : HeightOneSpectrum (𝓞 L) := ⟨Q,hQ,Ideal.ne_bot_of_mem_primesOver p.ne_bot ⟨hQ,hQp⟩⟩
  letI : q.asIdeal.LiesOver p.asIdeal := hQp
  obtain ⟨alg,hs,hst⟩ := HeightOneSpectrum.exists_adicCompletion_algebra (K := K) (L := L) p q
  letI := alg
  letI := hs
  letI := hst
  apply Modulus.NFLocalRay.reflect p q t hp ht
  exact (show Algebra.normGroup (p.adicCompletion K) (q.adicCompletion L) ≤
    Modulus.finiteLocalNormSubgroup p q t from le_sup_left) (ha.1 p q)

end NumberField.NFHasse
