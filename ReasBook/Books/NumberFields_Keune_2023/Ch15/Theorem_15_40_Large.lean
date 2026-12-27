/-
Copyright (c) 2026 Yankun Wang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yankun Wang
-/
module

public import NumberFields_Keune_2023.Ch15.Theorem_15_39
public import NumberFields_Keune_2023.Ch14.Theorem_14_39_Representatives
public import NumberFields_Keune_2023.Ch15.Theorem_15_13

@[expose] public noncomputable section
universe u
open scoped NumberField nonZeroDivisors IsMulCommutative
open IsDedekindDomain
namespace NumberField.NFExist
open Modulus
set_option backward.isDefEq.respectTransparency false
variable {K L : Type u} [Field K] [Field L] [NumberField K] [NumberField L]
    {S : Set (HeightOneSpectrum (𝓞 K))} {n : ℕ}

open NFHasse NFDescent

lemma common_level (Y : Subgroup (globalRayCharacters K)) (hY : Finite Y) :
    ∃ m : Modulus K, Y ≤ m.conductorSubgroup := by
  letI : Fintype Y := Fintype.ofFinite _
  choose c hc using (fun y : Y => y.val.property)
  let m := Finset.univ.sup c
  refine ⟨m,?_⟩
  intro χ hχ
  let y : Y := ⟨χ,hχ⟩
  exact level_mono (show c y ≤ m from Finset.le_sup (Finset.mem_univ y)) (hc y)

set_option maxHeartbeats 2000000 in
open scoped Classical in
lemma large_set (hn : 0 < n) (d : Modulus K) :
    ∃ s : Finset (HeightOneSpectrum (𝓞 K)),
      (∀ p : HeightOneSpectrum (𝓞 K), (n : 𝓞 K) ∈ p.asIdeal → p ∈ s) ∧
      (∀ p : HeightOneSpectrum (𝓞 K), p.asIdeal ∣ d.finitePart → p ∈ s) ∧
      ∀ I, ∃ a, outside s I = divisor s a := by
  obtain ⟨s,hs⟩ := clear_classes (MonoidHom.id (FractionalIdeal (𝓞 K)⁰ K)ˣ)
  have ht := Ideal.finite_factors d.finitePart_ne_bot
  have hn' : Ideal.span {(n : 𝓞 K)} ≠ ⊥ :=
    mt Ideal.span_singleton_eq_bot.mp (Nat.cast_ne_zero.mpr hn.ne')
  have hu := Ideal.finite_factors hn'
  let t := s ∪ ht.toFinset ∪ hu.toFinset
  refine ⟨t,fun p hp => Finset.mem_union_right _ (hu.mem_toFinset.mpr
    (Ideal.dvd_span_singleton.mpr hp)),fun p hp =>
    Finset.mem_union_left _ (Finset.mem_union_right _ (ht.mem_toFinset.mpr hp)),?_⟩
  exact hs t (fun p hp => Finset.mem_union_left _ (Finset.mem_union_left _ hp))

set_option maxHeartbeats 2000000 in
lemma deep_level (s : Finset (HeightOneSpectrum (𝓞 K))) (d : Modulus K)
    (hd : ∀ p : HeightOneSpectrum (𝓞 K), p.asIdeal ∣ d.finitePart → p ∈ s) (r : ℕ) :
    ∃ m : Modulus K, d ≤ m ∧ m.infinitePart = Set.univ ∧
      (∀ p : HeightOneSpectrum (𝓞 K), p.asIdeal ∣ m.finitePart ↔ p ∈ s) ∧
      (∀ p ∈ s, r ≤ m.finiteExponent p) := by
  let I := ∏ p ∈ s, p.asIdeal
  have hI : I ≠ ⊥ := Finset.prod_ne_zero_iff.mpr fun p _ => p.ne_bot
  let m : Modulus K := ⟨I^(r+1) * d.finitePart,
    mul_ne_zero (pow_ne_zero _ hI) d.finitePart_ne_bot,Set.univ⟩
  have hs (p : HeightOneSpectrum (𝓞 K)) (hp : p ∈ s) : p.asIdeal ∣ I :=
    Finset.dvd_prod_of_mem _ hp
  refine ⟨m,⟨dvd_mul_left _ _,Set.subset_univ _⟩,rfl,fun p => ?_,fun p hp => ?_⟩
  · constructor
    · intro hp
      rcases p.prime.dvd_or_dvd hp with h|h
      · have h' := p.prime.dvd_of_dvd_pow h
        obtain ⟨q,hq,hdq⟩ := (p.prime.dvd_finsetProd_iff (fun q : HeightOneSpectrum (𝓞 K) => q.asIdeal)).mp h'
        have e : p = q := HeightOneSpectrum.ext (q.isMaximal.eq_of_le p.isPrime.ne_top
          (Ideal.dvd_iff_le.mp hdq)).symm
        exact e.symm ▸ hq
      · exact hd p h
    · intro hp
      exact dvd_mul_of_dvd_left ((hs p hp).trans (dvd_pow_self _ (Nat.succ_ne_zero _))) _
  · have he : p.asIdeal ^ (r+1) ∣ m.finitePart :=
      dvd_mul_of_dvd_left (pow_dvd_pow_of_dvd (hs p hp) _) _
    rw [← Associates.mk_le_mk_iff_dvd,Associates.mk_pow] at he
    exact (Nat.le_succ _).trans ((Associates.prime_pow_dvd_iff_le
      (Associates.mk_ne_zero.mpr m.finitePart_ne_bot)
      (Associates.irreducible_mk.mpr p.irreducible)).mp he)

end NumberField.NFExist
