/-
Copyright (c) 2026 Yankun Wang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yankun Wang
-/
module

public import NumberFields_Keune_2023.Ch14.Theorem_14_39_ArchIndex
public import NumberFields_Keune_2023.Ch14.Theorem_14_39_LocalIndex

@[expose] public noncomputable section
universe u
open scoped NumberField Pointwise
open IsDedekindDomain
namespace NumberField.NFHasse
open Modulus
set_option backward.isDefEq.respectTransparency false
variable {K L : Type u} [Field K] [Field L] [NumberField K] [NumberField L] [Algebra K L]
  [FiniteDimensional K L] [IsGalois K L] [IsCyclic Gal(L/K)]

set_option maxHeartbeats 1500000 in
lemma choose_factor (p : HeightOneSpectrum (𝓞 K)) (q : HeightOneSpectrum (𝓞 L))
    (hq : q.asIdeal.LiesOver p.asIdeal) :
    ∃ t : ℕ, 1 ≤ t ∧ ∀ hp : p.asIdeal ^ t ≠ ⊥,
      Nat.card ((ofIdeal _ hp).artinUnitQuotient L) =
        Nat.card (MulAction.stabilizer Gal(L/K) q.asIdeal) := by
  letI := hq
  obtain ⟨alg,hs,hst⟩ := HeightOneSpectrum.exists_adicCompletion_algebra (K := K) (L := L) p q
  letI := alg
  letI := hs
  letI := hst
  obtain ⟨n,hn,he⟩ := finite_factor p q
  exact ⟨n,hn,he n le_rfl⟩

set_option maxHeartbeats 1500000 in
open scoped Classical in
lemma product_level (Q : HeightOneSpectrum (𝓞 K) → HeightOneSpectrum (𝓞 L))
    (hQ : ∀ p, (Q p).asIdeal.LiesOver p.asIdeal) (s : Finset (HeightOneSpectrum (𝓞 K))) :
    ∃ m : Modulus K, (∀ p, 0 < m.finiteExponent p ↔ p ∈ s) ∧
      m.infinitePart = {v | ¬ v.IsUnramifiedIn L} ∧
      Nat.card (m.artinUnitQuotient L) =
        (∏ p ∈ s, Nat.card (MulAction.stabilizer Gal(L/K) (Q p).asIdeal)) *
          2 ^ Nat.card {v : InfinitePlace K // ¬ v.IsUnramifiedIn L} := by
  induction s using Finset.induction_on with
  | empty =>
    let S := {v : InfinitePlace K | ¬ v.IsUnramifiedIn L}
    let r := S.toFinite.toFinset
    have hr : (↑r : Set _) = S := Set.Finite.coe_toFinset _
    refine ⟨⟨⊤,top_ne_bot,↑r⟩,?_,hr,?_⟩
    · intro p
      simp only [Finset.notMem_empty,iff_false]
      intro hp
      exact p.isPrime.ne_top (top_unique
        (Ideal.dvd_iff_le.mp ((finiteExponent_pos_iff_dvd _ _).mp hp)))
    · have hs (v) (hv : v ∈ r) : ¬ v.IsUnramifiedIn L :=
        (show v ∈ S by rw [← hr];exact hv)
      have he : r.card = Nat.card S := by rw [← hr,Nat.card_coe_set_eq,Set.ncard_coe_finset]
      rw [Finset.prod_empty,one_mul,arch_count r hs, he]
      rfl
  | @insert p s hps ih =>
    obtain ⟨n,hn,hi,hc⟩ := ih
    obtain ⟨t,ht,he⟩ := choose_factor p (Q p) (hQ p)
    have hp : p.asIdeal ^ t ≠ ⊥ := pow_ne_zero _ p.ne_bot
    let P := ofIdeal _ hp
    have hcop : IsCoprime p.asIdeal n.finitePart := by
      apply Ideal.isCoprime_iff_sup_eq.mpr
      by_contra h
      exact hps ((hn p).mp ((finiteExponent_pos_iff_dvd _ _).mpr (Ideal.dvd_iff_le.mpr
        (le_sup_right.trans (p.isMaximal.eq_of_le h le_sup_left).ge))))
    have hd : Disjoint P n := by
      apply (disjoint_iff_gcd_eq_one _ _).mpr
      apply modulus_ext
      · exact (show IsCoprime (p.asIdeal ^ t) n.finitePart from hcop.pow_left).sup_eq
      · exact Set.empty_inter _
    have hP (v) : 0 < P.finiteExponent v ↔ v = p := by
      constructor
      · intro hv
        have hdv : v.asIdeal ∣ p.asIdeal ^ t := (finiteExponent_pos_iff_dvd _ _).mp hv
        exact HeightOneSpectrum.ext
          (p.isMaximal.eq_of_le v.isPrime.ne_top
            (Ideal.dvd_iff_le.mp (v.prime.dvd_of_dvd_pow hdv))).symm
      · rintro rfl
        unfold P
        rw [NFLocalRay.exp_prime]
        exact ht
    refine ⟨P ⊔ n,?_,?_,?_⟩
    · intro v
      rw [finiteExponent_sup_eq,lt_max_iff,hP,hn,Finset.mem_insert]
    · rw [infinitePart_sup,hi]
      exact Set.empty_union _
    · rw [multiply P n hd,hc,Finset.prod_insert hps,mul_assoc]
      exact congrArg (fun z => z * _) (he hp)

set_option maxHeartbeats 1500000 in
lemma force_kernel {A : Type*} [CommGroup A] (R U T : Subgroup A) (d : ℕ)
    (hT : T ≤ R ⊓ U) (hR : 0 < R.index)
    (hsmall : (R ⊔ U).index ≤ d) (hbig : T.relIndex U * d = R.index) :
    R ⊓ U ≤ T := by
  have hr := Subgroup.relIndex_mul_index (show R ≤ R ⊔ U from le_sup_left)
  rw [Subgroup.relIndex_sup_left] at hr
  have ht := Subgroup.relIndex_mul_relIndex T (R ⊓ U) U hT inf_le_right
  rw [Subgroup.inf_relIndex_right] at ht
  have hle : T.relIndex (R ⊓ U) * R.index ≤ 1 * R.index := by
    rw [one_mul]
    calc
      _ = T.relIndex U * (R ⊔ U).index := by rw [← hr,← mul_assoc,ht]
      _ ≤ T.relIndex U * d := Nat.mul_le_mul_left _ hsmall
      _ ≤ _ := hbig.le
  have hne : T.relIndex (R ⊓ U) ≠ 0 := by
    intro hh
    rw [hh,zero_mul] at ht
    rw [← ht,zero_mul] at hbig
    exact hR.ne hbig
  exact Subgroup.relIndex_eq_one.mp (Nat.le_antisymm
    (Nat.le_of_mul_le_mul_right hle hR) (Nat.pos_of_ne_zero hne))

end NumberField.NFHasse
