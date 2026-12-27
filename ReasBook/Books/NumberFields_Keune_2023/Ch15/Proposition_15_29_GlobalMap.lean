/-
Copyright (c) 2026 Yankun Wang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yankun Wang
-/
module

public import NumberFields_Keune_2023.Ch15.Proposition_15_29_AdicCount
public import NumberFields_Keune_2023.Ch15.Remark_15_28_NthPowerOneMod
public import NumberFields_Keune_2023.Ch13.Lemma_13_18
public import NumberFields_Keune_2023.Ch14.Theorem_14_39_LocalIndex

@[expose] public noncomputable section
universe u
open scoped NumberField WithZero Topology
open IsDedekindDomain Filter
namespace NumberField.NFPowersGlobal
open Modulus Modulus.NFLocalRay
set_option backward.isDefEq.respectTransparency false
variable {K : Type u} [Field K] [NumberField K]
variable (S : Finset (HeightOneSpectrum (𝓞 K))) (n : ℕ) (m : Modulus K)

abbrev atPrime (p : HeightOneSpectrum (𝓞 K)) : Kˣ →* (p.adicCompletion K)ˣ :=
  Units.map (algebraMap K (p.adicCompletion K))

abbrev LocalProduct := ∀ p : S, unitsModNthPowers (p.val.adicCompletion K) n

def diag : Kˣ →* LocalProduct S n :=
  MonoidHom.pi fun p => (QuotientGroup.mk' (powMonoidHom n :
     (p.val.adicCompletion K)ˣ →* (p.val.adicCompletion K)ˣ).range).comp (atPrime p.val)

lemma at_diag (x : Kˣ) (p : S) : diag S n x p = 1 ↔
    atPrime p.val x ∈ (powMonoidHom n :
      (p.val.adicCompletion K)ˣ →* (p.val.adicCompletion K)ˣ).range := by
  exact QuotientGroup.eq_one_iff _

set_option maxHeartbeats 2200000 in
lemma deep (hn : 0 < n) (hζ : (primitiveRoots n K).Nonempty) :
    ∃ r : ℕ, 1 ≤ r ∧ ∀ p ∈ S, ∀ t ≥ r,
      (p.adicCompletionIntegers K).higherPrincipalUnitGroup t ≤
        (powMonoidHom n : (p.adicCompletion K)ˣ →* (p.adicCompletion K)ˣ).range := by
  have hd (p : HeightOneSpectrum (𝓞 K)) :
      ∃ r : ℕ, 1 ≤ r ∧ ∀ t ≥ r, (p.adicCompletionIntegers K).higherPrincipalUnitGroup t ≤
        (powMonoidHom n : (p.adicCompletion K)ˣ →* (p.adicCompletion K)ˣ).range := by
    let E := p.adicCompletion K
    let f := (powMonoidHom n : Eˣ →* Eˣ)
    have hne : Nat.card (unitsModNthPowers E n) ≠ 0 := by
      rw [local_card p hn hζ,HeightOneSpectrum.maxPowDividing,map_pow]
      exact mul_ne_zero (pow_ne_zero _ hn.ne') (pow_ne_zero _ (mt Ideal.absNorm_eq_zero_iff.mp p.ne_bot))
    letI : Finite (Eˣ ⧸ f.range) := Nat.finite_of_card_ne_zero hne
    letI := NFHasse.adic_compact p
    letI := NFHasse.adic_second_countable p
    exact NFHasse.high_units p f.range (NFHasse.open_range f (continuous_id.pow n))
  choose r hr he using hd
  exact ⟨S.sup r + 1,by omega,fun p hp t ht => he p t ((Finset.le_sup hp).trans (by omega))⟩

set_option maxHeartbeats 2200000 in
open scoped Classical in
lemma approximate (ht : ∀ p ∈ S, 1 ≤ m.finiteExponent p)
    (x : (p : S) → (p.val.adicCompletion K)ˣ) :
    ∃ y : Kˣ, ∀ p : S, atPrime p.val y / x p ∈
      (p.val.adicCompletionIntegers K).higherPrincipalUnitGroup (m.finiteExponent p.val) := by
  let X (p : HeightOneSpectrum (𝓞 K)) : (p.adicCompletion K)ˣ :=
    if h : p ∈ S then x ⟨p,h⟩ else 1
  let F (p : HeightOneSpectrum (𝓞 K)) := closeSet p (m.finiteExponent p) (X p)
  let A (v : InfinitePlace K) : Set v.Completion := {z | z ≠ 0}
  obtain ⟨y,hy,hA⟩ := exists_mixed_approx K S F A (fun p _ => close_open p _ _)
    (fun p _ => ⟨_,close_self p _ _⟩) (fun v => isOpen_ne_fun continuous_id continuous_const)
    (fun v => ⟨1,one_ne_zero⟩)
  obtain ⟨v⟩ := (inferInstance : Nonempty (InfinitePlace K))
  have h0 : y ≠ 0 := fun h => (hA v) (by rw [h,map_zero])
  refine ⟨Units.mk0 y h0,fun p => (principal p.val _ (ht _ p.property) _).mpr ?_⟩
  rw [Units.val_div_eq_div_val]
  have he : X p.val = x p := dif_pos p.property
  rw [← he]
  exact (hy p.val p.property).2

set_option maxHeartbeats 2200000 in
lemma finite_iff (hs : ∀ p : HeightOneSpectrum (𝓞 K), p.asIdeal ∣ m.finitePart ↔ p ∈ S)
    (x : Kˣ) : x ∈ m.oneModSubgroupFinitePart ↔ ∀ p : S, atPrime p.val x ∈
        (p.val.adicCompletionIntegers K).higherPrincipalUnitGroup (m.finiteExponent p.val) := by
  have ht (p) : 0 < m.finiteExponent p ↔ p ∈ S := by
    rw [Nat.pos_iff_ne_zero,finiteExponent,Associates.count_ne_zero_iff_dvd m.finitePart_ne_bot
      (HeightOneSpectrum.irreducible p),hs]
  have he (p : S) : atPrime p.val x ∈ (p.val.adicCompletionIntegers K).higherPrincipalUnitGroup
      (m.finiteExponent p.val) ↔ p.val.valuation K ((x:K) - 1) ≤
        WithZero.exp (-(m.finiteExponent p.val : ℤ)) := by
    rw [principal p.val _ ((ht _).mpr p.property)]
    change Valued.v (algebraMap K (p.val.adicCompletion K) (x:K) - 1) ≤ _ ↔ _
    have hx : Valued.v (algebraMap K (p.val.adicCompletion K) ((x:K) - 1)) =
        p.val.valuation K ((x:K) - 1) := p.val.valuedAdicCompletion_eq_valuation' _
    rw [← map_one (algebraMap K (p.val.adicCompletion K)),← map_sub,hx]
  rw [mem_oneModSubgroupFinitePart]
  exact ⟨fun h p => (he p).mpr (h _ ((ht _).mpr p.property)),
    fun h p hp => (he ⟨p,(ht _).mp hp⟩).mp (h _)⟩

variable {S n m}
set_option maxHeartbeats 2200000 in
lemma finite_map (ht : ∀ p ∈ S, 1 ≤ m.finiteExponent p)
    (hs : ∀ p : HeightOneSpectrum (𝓞 K), p.asIdeal ∣ m.finitePart ↔ p ∈ S)
    (hd : ∀ p ∈ S, (p.adicCompletionIntegers K).higherPrincipalUnitGroup (m.finiteExponent p) ≤
        (powMonoidHom n : (p.adicCompletion K)ˣ →* (p.adicCompletion K)ˣ).range) :
    Function.Surjective (diag S n) ∧ (diag S n).ker = (Modulus.nthPowerSubgroup n ⊔ m.oneModSubgroupFinitePart) := by
  constructor
  · intro z
    choose x hx using fun p : S => QuotientGroup.mk'_surjective
        (powMonoidHom n : (p.val.adicCompletion K)ˣ →* (p.val.adicCompletion K)ˣ).range (z p)
    obtain ⟨y,hy⟩ := approximate S m ht x
    refine ⟨y,funext fun p => ?_⟩
    have h := (QuotientGroup.eq_one_iff _).mpr (hd p.val p.property (hy p))
    rw [QuotientGroup.mk_div,div_eq_one] at h
    exact h.trans (hx p)
  · apply le_antisymm
    · intro u hu
      have hh (p : S) : ∃ a : (p.val.adicCompletion K)ˣ, a ^ n = atPrime p.val u :=
        (at_diag S n u p).mp (congrFun (MonoidHom.mem_ker.mp hu) p)
      choose x hx using hh
      obtain ⟨y,hy⟩ := approximate S m ht x
      have hm : u / y ^ n ∈ m.oneModSubgroupFinitePart := by
        rw [finite_iff S m hs]
        intro p
        rw [map_div,map_pow,← hx p,← div_pow,← inv_div]
        exact Subgroup.pow_mem _ (Subgroup.inv_mem _ (hy p)) _
      have hpow : y^n ∈ (Modulus.nthPowerSubgroup n : Subgroup Kˣ) := ⟨y,Subgroup.mem_top _,rfl⟩
      have hr : m.oneModSubgroupFinitePart ≤ Modulus.nthPowerSubgroup n ⊔ m.oneModSubgroupFinitePart := le_sup_right
      have hl : (Modulus.nthPowerSubgroup n : Subgroup Kˣ) ≤ Modulus.nthPowerSubgroup n ⊔ m.oneModSubgroupFinitePart := le_sup_left
      rw [← div_mul_cancel u (y^n)]
      exact Subgroup.mul_mem _ (hr hm) (hl hpow)
    · refine sup_le ?_ ?_
      · rintro _ ⟨y,_,rfl⟩
        exact MonoidHom.mem_ker.mpr (funext fun p =>
          (at_diag S n _ p).mpr ⟨atPrime p.val y,(map_pow (atPrime p.val) y n).symm⟩)
      · intro u hu
        exact MonoidHom.mem_ker.mpr (funext fun p =>
          (at_diag S n _ p).mpr (hd _ p.property ((finite_iff S m hs u).mp hu p)))

end NumberField.NFPowersGlobal
