/-
Copyright (c) 2026 Yankun Wang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yankun Wang
-/
module

public import NumberFields_Keune_2023.Ch9.Proposition_9_17_Gauss
public import NumberFields_Keune_2023.Ch9.Remark_9_4

@[expose] public noncomputable section
open scoped NumberField
open NumberField Ideal UniqueFactorizationMonoid
set_option backward.isDefEq.respectTransparency false
namespace NFQuad
set_option maxHeartbeats 1600000 in
lemma square_forces_dvd (n : ℕ) [NeZero n] (L : Type*) [Field L] [NumberField L]
    [IsCyclotomicExtension {n} ℚ L] (p : ℕ) [Fact p.Prime]
    (m : ℤ) (hm : Squarefree m) (hd : (p : ℤ) ∣ m) (x : L) (hx : x ^ 2 = (m : L)) : p ∣ n := by
  by_contra hn
  have hp := Nat.prime_iff_prime_int.mp (Fact.out : p.Prime)
  obtain ⟨P,hP,ho⟩ := NFUnique.prime_over L p
  let J := Ideal.span ({(p:ℤ)} : Set ℤ)
  let I := J.map (algebraMap ℤ (𝓞 L))
  have hi : I = Ideal.span {(p : 𝓞 L)} := by
    unfold I J
    rw [Ideal.map_span, Set.image_singleton,map_natCast]
  have hi0 : I ≠ ⊥ := by
    rw [hi];apply Ideal.span_singleton_eq_bot.not.mpr
    exact_mod_cast (Fact.out : p.Prime).ne_zero
  have hle : I ≤ P := Ideal.map_le_of_le_comap (P.over_def J).le
  have hp0 : P ≠ ⊥ := ne_bot_of_le_ne_bot hi0 hle
  have hpP : (p : 𝓞 L) ∈ P := hle (by rw [hi];exact Ideal.subset_span (Set.mem_singleton _))
  have hxint : IsIntegral ℤ x := IsIntegral.of_pow (by decide : 0 < 2) (by
    rw [hx]; exact isIntegral_intCast m)
  let y : 𝓞 L := ⟨x,hxint⟩
  have hy : y^2 = (m : 𝓞 L) := by
    apply (IsFractionRing.injective (𝓞 L) L)
    rw [map_pow,map_intCast]
    exact hx
  obtain ⟨k,hk⟩ := hd
  have hc : ¬ (p:ℤ) ∣ k := by
    rintro ⟨l,hl⟩
    exact hp.not_unit (hm _ ⟨l,by rw [hk,hl,mul_assoc]⟩)
  obtain ⟨a,b,hab⟩ := hp.irreducible.coprime_iff_not_dvd.mpr hc
  have hyP : y ∈ P := by
    apply Ideal.IsPrime.mem_of_pow_mem (inferInstance : P.IsPrime) 2
    rw [hy,hk,Int.cast_mul,Int.cast_natCast]
    exact P.mul_mem_right _ hpP
  have hmP : (m : 𝓞 L) ∈ P^2 := by
    rw [← hy,pow_two,pow_two]; exact Ideal.mul_mem_mul hyP hyP
  have hpp : (p : 𝓞 L)^2 ∈ P^2 := by
    rw [pow_two,pow_two];exact Ideal.mul_mem_mul hpP hpP
  have he : (p:𝓞 L) = (a:𝓞 L) * (p:𝓞 L)^2 + (b:𝓞 L) * (m:𝓞 L) := by
    have h := congrArg (fun z : ℤ => (z : 𝓞 L)) hab
    push_cast at h
    rw [hk,Int.cast_mul,Int.cast_natCast]
    linear_combination -(p : 𝓞 L) * h
  have hdvd : P^2 ∣ I := by
    rw [Ideal.dvd_iff_le,hi,Ideal.span_singleton_le_iff_mem,he]
    exact (P^2).add_mem ((P^2).mul_mem_left _ hpp) ((P^2).mul_mem_left _ hmP)
  have hf : FiniteMultiplicity P I := finiteMultiplicity_of_emultiplicity_eq_natCast
    (emultiplicity_eq_count_normalizedFactors (Ideal.prime_of_isPrime hp0 inferInstance).irreducible hi0)
  have hge := hf.le_multiplicity_of_pow_dvd hdvd
  have h1 := IsCyclotomicExtension.Rat.ramificationIdx_eq_of_not_dvd p L P hn
  rw [Ideal.IsDedekindDomain.ramificationIdx_eq_multiplicity J P hi0] at h1
  exact (by decide : ¬ (2 : ℕ) ≤ 1) (hge.trans_eq h1)
end NFQuad
