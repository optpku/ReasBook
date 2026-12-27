/-
Copyright (c) 2026 Yankun Wang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yankun Wang
-/
module

public import NumberFields_Keune_2023.Ch9.Lemma_9_5_Total
public import NumberFields_Keune_2023.Ch9.Lemma_9_5_Jump
public import NumberFields_Keune_2023.Ch9.Lemma_9_2
public import Mathlib.GroupTheory.SpecificGroups.Cyclic

@[expose] public section

universe u v

open scoped NumberField
namespace NFUnique
open NumberFieldText.Ch9

def Away (K : Type*) [Field K] [NumberField K] (p : ℕ) : Prop :=
  ∀ q : ℕ, q.Prime → q ≠ p → Algebra.IsUnramifiedIn (𝓞 K) (Ideal.span ({(q:ℤ)} : Set ℤ))

lemma only_of_away (K : Type*) [Field K] [NumberField K] (p : ℕ)
    (h : Away K p) (hd : Module.finrank ℚ K ≠ 1) : onlyPrimeRamifies K p := by
  have hh : ∀ q : ℕ, q.Prime →
      ¬ Algebra.IsUnramifiedIn (𝓞 K) (Ideal.span ({(q:ℤ)} : Set ℤ)) → q = p :=
    fun q hq hr => Classical.byContradiction fun he => hr (h q hq he)
  obtain ⟨r,hr,hbad⟩ := NumberField.exists_not_isUnramifiedIn (K := K) (𝒪 := 𝓞 K) hd
  intro q hq
  refine ⟨hh q hq, fun he => ?_⟩
  rwa [he, ← hh r hr hbad]

lemma prime_over (L : Type*) [Field L] [NumberField L] (p : ℕ) [Fact p.Prime] :
    ∃ Q : Ideal (𝓞 L), Q.IsMaximal ∧ Q.LiesOver (Ideal.span ({(p : ℤ)} : Set ℤ)) := by
  have hp := Nat.prime_iff_prime_int.mp (Fact.out : p.Prime)
  let I : Ideal ℤ := Ideal.span {(p:ℤ)}
  have hI : I ≠ ⊥ := Ideal.span_singleton_eq_bot.not.mpr hp.ne_zero
  letI hi : I.IsPrime := (Ideal.span_singleton_prime hp.ne_zero).mpr hp
  letI : I.IsMaximal := hi.isMaximal hI
  exact Ideal.exists_maximal_ideal_liesOver_of_isIntegral (S := 𝓞 L) I

set_option maxHeartbeats 1700000 in
lemma tower_eq (L : Type*) [Field L] [NumberField L] [IsAbelianGalois ℚ L]
    (p : ℕ) [Fact p.Prime] (ho : Odd p) (h : Away L p)
    (F : IntermediateField ℚ L) (hd : Module.finrank ℚ F = p) :
    differentIdeal ℤ (𝓞 L) ^ p =
      differentIdeal (𝓞 F) (𝓞 L) ^ p *
        (Ideal.span ({(p : 𝓞 L)} : Set (𝓞 L))) ^ (2 * (p - 1)) := by
  have hp : p.Prime := Fact.out
  letI : IsAbelianGalois ℚ F := IsAbelianGalois.of_algHom F.val
  have hu : Away F p := by
    intro q hq hne
    have hq' := Nat.prime_iff_prime_int.mp hq
    apply (NumberField.not_dvd_discr_iff_isUnramifiedIn F (𝓞 F) hq').mp
    exact fun hdvd => (NumberField.not_dvd_discr_iff_isUnramifiedIn L (𝓞 L) hq').mpr
      (h q hq hne) (dvd_trans hdvd (NumberField.discr_dvd_discr F L))
  obtain ⟨P, hP, hPr⟩ := prime_over F p
  obtain ⟨ht, hn⟩ := total F p P (inertia_top F p P hu)
  rw [hd] at ht
  have ha := only_of_away F p hu (by rw [hd]; exact hp.ne_one)
  have hb := (secondRamificationGroup_discr_of_onlyPrimeRamifies F p ho hd ha P ht).2
  exact rel_pow L F p (diff_pow F p P hn hb ht
    ((trace_iff F (P^2) (p^2) (pow_pos hp.pos 2)).mp (trace_low F p P hd ht)))
end NFUnique

open scoped NumberField

namespace NFUnique

set_option maxHeartbeats 1700000 in
open scoped Classical in
lemma compare_jump (L : Type*) [Field L] [NumberField L] [IsAbelianGalois ℚ L]
    (p : ℕ) [Fact p.Prime] (Q : Ideal (𝓞 L)) [Q.IsMaximal]
    (hn : Ideal.absNorm Q = p)
    (ht : Q.inertia Gal(L/ℚ) = ⊤)
    (hc : Nat.card Gal(L/ℚ) = p ^ 2)
    (hcy : ¬ IsCyclic Gal(L/ℚ))
    (v : IsDedekindDomain.HeightOneSpectrum (𝓞 L)) (hv : v.asIdeal = Q)
    (x : 𝓞 L) (hx : v.intValuation x = WithZero.exp (-1 : ℤ))
    (r : ℤ) (hr : (r : 𝓞 L) ∉ Q)
    (hgen : ∀ y : 𝓞 L, (r : 𝓞 L) * y ∈ Algebra.adjoin ℤ ({x} : Set (𝓞 L)))
    (heq : ∀ F E : IntermediateField ℚ L, Module.finrank ℚ F = p →
      Module.finrank ℚ E = p →
      differentIdeal (𝓞 F) (𝓞 L)^p = differentIdeal (𝓞 E) (𝓞 L)^p) : False := by
  classical
  have hp : 0 < p := (Fact.out : p.Prime).pos
  have hp2 : 2 ≤ p := (Fact.out : p.Prime).two_le
  have hcardQ : Nat.card (𝓞 L ⧸ Q) = p := by
    exact hn
  letI : Finite (𝓞 L ⧸ Q) :=
    Nat.finite_of_card_ne_zero (by rw [hcardQ]; exact hp.ne')
  letI : Fintype (𝓞 L ⧸ Q) := Fintype.ofFinite _
  obtain ⟨n, hpos, hnTop, ⟨σ, hσ⟩, τ, hτ, htau⟩ :=
    jump L p Q hc hn ht (step L p Q hc hn v hv x hx)
  have hs : σ ≠ 1 := by
    intro h
    apply hσ
    rw [h]
    exact Subgroup.one_mem _
  obtain ⟨F, hFd, hFc, hF⟩ := fixed_of_element L p hc hcy σ hs
  obtain ⟨E, hEd, hEc, hE⟩ := fixed_of_element L p hc hcy τ hτ
  let A : Finset Gal(L/F) := Finset.univ.erase 1
  let B : Finset Gal(L/E) := Finset.univ.erase 1
  let f : Gal(L/F) → 𝓞 L := fun a => x - a • x
  let g : Gal(L/E) → 𝓞 L := fun b => x - b • x
  have hAc : A.card = p - 1 := by
    rw [show A = Finset.univ.erase (1 : Gal(L/F)) from rfl,
      Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ,
      ← Nat.card_eq_fintype_card, hFc]
  have hBc : B.card = p - 1 := by
    rw [show B = Finset.univ.erase (1 : Gal(L/E)) from rfl,
      Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ,
      ← Nat.card_eq_fintype_card, hEc]
  have hc' : A.card = B.card := hAc.trans hBc.symm
  have ha : 0 < A.card := by
    rw [hAc]
    omega
  have hf : ∀ a ∈ A, f a ∉ v.asIdeal^(n + 1) := by
    intro a haA
    have ha1 : a ≠ 1 := (Finset.mem_erase.mp haA).1
    have haInertia : a.restrictScalars ℚ ∈ Q.inertia Gal(L/ℚ) := by
      rw [ht]
      exact Subgroup.mem_top _
    rw [hv]
    intro hfa
    have h : (a.restrictScalars ℚ) • x - x ∈ Q^(n + 1) := by
      rw [restrict_smul L F a x]
      simpa only [f, neg_sub] using (Q^(n + 1)).neg_mem hfa
    have haHigh : a.restrictScalars ℚ ∈ (Q^(n + 1)).inertia Gal(L/ℚ) :=
      Ideal.inertia_mem_pow_of_uniformizer_congr Q v hv hx
        (a.restrictScalars ℚ) haInertia n h
    have hle : Subgroup.zpowers (a.restrictScalars ℚ) ≤
        (Q^(n + 1)).inertia Gal(L/ℚ) :=
      Subgroup.zpowers_le.mpr haHigh
    rw [hF a ha1] at hle
    exact hσ (Subgroup.zpowers_le.mp hle)
  have hg : ∀ b ∈ B, g b ∈ v.asIdeal^(n + 1) := by
    intro b hbB
    have hb1 : b ≠ 1 := (Finset.mem_erase.mp hbB).1
    have hle : Subgroup.zpowers (b.restrictScalars ℚ) ≤
        (Q^(n + 1)).inertia Gal(L/ℚ) := by
      rw [hE b hb1]
      exact Subgroup.zpowers_le.mpr htau
    have hbHigh : b.restrictScalars ℚ ∈ (Q^(n + 1)).inertia Gal(L/ℚ) :=
      Subgroup.zpowers_le.mp hle
    have h : (b.restrictScalars ℚ) • x - x ∈ Q^(n + 1) := hbHigh x
    rw [restrict_smul L E b x] at h
    rw [hv]
    simpa only [g, neg_sub] using (Q^(n + 1)).neg_mem h
  have hr' : (r : 𝓞 L) ∉ v.asIdeal := by
    rw [hv]
    exact hr
  have hr0 : (r : 𝓞 L) ≠ 0 := by
    intro h
    exact hr (h ▸ Q.zero_mem)
  have hd := rel_div L F E x r hr0 hgen p (heq F E hFd hEd)
  exact prod_contra v A B f g n p hp hc' ha hf hg (r : 𝓞 L) hr' hd

end NFUnique
open NFUnique
namespace NumberFieldText.Ch9

set_option maxHeartbeats 1700000 in
open scoped Classical in
/-- An abelian number field of degree p² ramified only at the odd prime p
has cyclic Galois group. -/
theorem isCyclic_gal_primeSquare_of_onlyPrimeRamifies
    (L : Type u) [Field L] [NumberField L] [IsAbelianGalois ℚ L]
    (p : ℕ) [Fact p.Prime] (hp : Odd p) (hdeg : Module.finrank ℚ L = p ^ 2)
    (hRam : onlyPrimeRamifies L p) :
    IsCyclic (L ≃ₐ[ℚ] L) := by
  classical
  by_contra hcy
  have h : Away L p := by
    intro q hq hne
    exact Classical.byContradiction fun hr => hne ((hRam q hq).mp hr)
  obtain ⟨Q,hQ,hPr⟩ := prime_over L p
  have ht := inertia_top L p Q h
  obtain ⟨he,hn⟩ := total L p Q ht
  have hc : Nat.card Gal(L/ℚ) = p^2 := by rw [IsGalois.card_aut_eq_finrank, hdeg]
  have hQ0 : Q ≠ ⊥ := by
    intro hb
    apply (Fact.out : p.Prime).ne_zero
    rw [← hn,hb]
    simp
  let v : IsDedekindDomain.HeightOneSpectrum (𝓞 L) := ⟨Q,inferInstance,hQ0⟩
  obtain ⟨x,hx⟩ := v.intValuation_exists_uniformizer
  have h1 : x ∈ v.asIdeal ^ 1 ∧ x ∉ v.asIdeal ^ 2 := by
    rw [← v.intValuation_le_pow_iff_mem, ← v.intValuation_le_pow_iff_mem, hx]
    simp only [WithZero.exp_le_exp, Nat.cast_ofNat, Nat.cast_one]
    omega
  rw [pow_one] at h1
  obtain ⟨r,hr,hgen⟩ := localGenerator L p Q hn _ Module.finrank_pos he x h1.1 h1.2
  apply compare_jump L p Q hn ht hc hcy v rfl x hx r hr hgen
  intro F E hF hE
  have nz : Ideal.span ({(p:𝓞 L)} : Set (𝓞 L)) ≠ 0 := by
    rw [he]
    exact pow_ne_zero _ hQ0
  exact mul_right_cancel₀ (pow_ne_zero _ nz)
    ((tower_eq L p hp h F hF).symm.trans (tower_eq L p hp h E hE))

end NumberFieldText.Ch9
