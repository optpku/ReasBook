/-
Copyright (c) 2026 Yankun Wang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yankun Wang
-/
module

public import NumberFields_Keune_2023.ReasLib.NumberTheory.NumberField.KroneckerDensity
public import Mathlib.RingTheory.Frobenius
public import Mathlib.FieldTheory.Galois.Abelian
public import Mathlib.FieldTheory.Finite.Basic

@[expose] public noncomputable section

namespace NumberField.CyclicCount

open scoped NumberField Pointwise nonZeroDivisors
open Ideal

set_option maxHeartbeats 2000000 in
lemma frob_generates {R S G : Type*}
    [CommRing R] [CommRing S] [IsDomain S] [IsNoetherianRing S]
    [Algebra R S] [Group G] [MulSemiringAction G S]
    [SMulCommClass G R S] [FaithfulSMul G S]
    (q : Ideal S) [q.IsMaximal] [Finite (S ⧸ q)]
    [(q.under R).IsMaximal] [Finite (R ⧸ q.under R)]
    [Algebra.IsUnramifiedAt R q]
    (σ : G) (h : IsArithFrobAt R σ q) :
    Subgroup.zpowers σ = MulAction.stabilizer G q := by
  classical
  letI := Ideal.Quotient.field q
  letI := Ideal.Quotient.field (q.under R)
  letI := Fintype.ofFinite (S ⧸ q)
  letI := Fintype.ofFinite (R ⧸ q.under R)
  let H := MulAction.stabilizer G q
  let r : H →* ((S ⧸ q) ≃ₐ[R ⧸ q.under R] (S ⧸ q)) :=
    Ideal.Quotient.stabilizerHom q (q.under R) G
  have hσ : (MulSemiringAction.toAlgEquiv R S σ).toAlgHom.IsArithFrobAt q := h
  have hQ : q.primeCompl ≤ S⁰ := by
    intro x hx
    change x ∉ q at hx
    apply mem_nonZeroDivisors_iff_ne_zero.mpr
    intro he
    exact hx (he.symm ▸ q.zero_mem)
  have hr : Function.Injective r := by
    rw [← MonoidHom.ker_eq_bot_iff]
    apply eq_bot_iff.mpr
    intro τ hτ
    change r τ = 1 at hτ
    have hdiff (x : S) : τ.val • x - x ∈ q := by
      rw [← Ideal.Quotient.eq]
      exact DFunLike.congr_fun hτ (Ideal.Quotient.mk q x)
    have hτσ : (MulSemiringAction.toAlgEquiv R S (τ.val * σ)).toAlgHom.IsArithFrobAt q := by
      intro x
      change (τ.val * σ) • x - x ^ Nat.card (R ⧸ q.under R) ∈ q
      rw [mul_smul]
      have hx : σ • x - x ^ Nat.card (R ⧸ q.under R) ∈ q := hσ x
      simpa only [sub_add_sub_cancel] using
        q.add_mem (hdiff (σ • x)) hx
    have heq := hτσ.eq_of_isUnramifiedAt hσ hQ
    have he : τ.val * σ = σ := by
      exact FaithfulSMul.eq_of_smul_eq_smul
        (fun x : S => DFunLike.congr_fun heq x)
    change τ = 1
    apply Subtype.ext
    change τ.val = 1
    exact mul_right_cancel (he.trans (one_mul σ).symm)
  let s : H := ⟨σ, h.mem_stabilizer⟩
  have hs : r s =
      FiniteField.frobeniusAlgEquivOfAlgebraic (R ⧸ q.under R) (S ⧸ q) := by
    apply AlgEquiv.ext
    intro y
    obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective y
    change Ideal.Quotient.mk q (σ • x) = _
    rw [FiniteField.coe_frobeniusAlgEquivOfAlgebraic]
    simpa only [Nat.card_eq_fintype_card] using! hσ.mk_apply x
  apply le_antisymm
  · exact Subgroup.zpowers_le.mpr h.mem_stabilizer
  · intro τ hτ
    let t : H := ⟨τ, hτ⟩
    obtain ⟨n, hn⟩ :=
      (FiniteField.bijective_frobeniusAlgEquivOfAlgebraic_pow
        (R ⧸ q.under R) (S ⧸ q)).2 (r t)
    have ht : s ^ n.val = t := by
      apply hr
      rw [map_pow, hs]
      exact hn
    have hpow : σ ^ n.val = τ := by
      simpa only [Subgroup.coe_pow] using
        congrArg (fun g : H => g.val) ht
    rw [← hpow]
    exact Subgroup.npow_mem_zpowers σ n.val

end NumberField.CyclicCount

namespace NumberField.CyclicCount

open Module Filter Ideal
open scoped NumberField Pointwise

variable (K L : Type*) [Field K] [Field L]
  [NumberField K] [NumberField L] [Algebra K L]
  [IsAbelianGalois K L]

def goodPrimes : Set (Ideal (𝓞 K)) :=
  {p | p.IsMaximal ∧ Algebra.IsUnramifiedIn (𝓞 L) p}

def decomp (p : Ideal (𝓞 K)) : Subgroup Gal(L/K) :=
  ⨅ q : ↥(p.primesOver (𝓞 L)),
    MulAction.stabilizer Gal(L/K) q.val

lemma above_exists (p : Ideal (𝓞 K)) [p.IsMaximal] :
    ∃ q : Ideal (𝓞 L), q.IsMaximal ∧ q.LiesOver p := by
  have hinj : Function.Injective (algebraMap (𝓞 K) (𝓞 L)) :=
    FaithfulSMul.algebraMap_injective (𝓞 K) (𝓞 L)
  have hker : RingHom.ker (algebraMap (𝓞 K) (𝓞 L)) ≤ p := by
    rw [(RingHom.injective_iff_ker_eq_bot _).mp hinj]
    exact bot_le
  obtain ⟨q, hq, heq⟩ :=
    Ideal.exists_ideal_over_maximal_of_isIntegral p hker
  exact ⟨q, hq, ⟨heq.symm⟩⟩

set_option maxHeartbeats 2000000 in
lemma decomp_eq (p : Ideal (𝓞 K)) [p.IsMaximal]
    (q : Ideal (𝓞 L)) [hq : q.IsPrime] [hqp : q.LiesOver p] :
    decomp K L p = MulAction.stabilizer Gal(L/K) q := by
  unfold decomp
  apply le_antisymm
  · exact iInf_le _ (⟨q, hq, hqp⟩ : ↥(p.primesOver (𝓞 L)))
  · apply le_iInf
    rintro ⟨Q, hQ, hQp⟩
    letI : Q.IsPrime := hQ
    letI : Q.LiesOver p := hQp
    obtain ⟨σ, hσ⟩ :=
      Ideal.exists_smul_eq_of_isGaloisGroup p q Q Gal(L/K)
    intro τ hτ
    change τ ∈ MulAction.stabilizer Gal(L/K) Q
    rw [MulAction.mem_stabilizer_iff] at hτ ⊢
    calc
      τ • Q = τ • (σ • q) := by rw [hσ]
      _ = (τ * σ) • q := by rw [mul_smul]
      _ = (σ * τ) • q := by rw [IsMulCommutative.is_comm.comm τ σ]
      _ = σ • (τ • q) := by rw [mul_smul]
      _ = σ • q := by rw [hτ]
      _ = Q := hσ

private lemma maximal_ne_bot (p : Ideal (𝓞 K)) [p.IsMaximal] :
    p ≠ ⊥ := by
  apply Ring.ne_bot_of_isMaximal_of_not_isField (inferInstance : p.IsMaximal)
  exact RingOfIntegers.not_isField K

set_option maxHeartbeats 2000000 in
lemma decomp_le_iff (p : Ideal (𝓞 K)) [p.IsMaximal]
    (H : Subgroup Gal(L/K)) :
    decomp K L p ≤ H ↔
      Ideal.SplitsCompletely p (IntermediateField.fixedField H) := by
  have hp : p ≠ ⊥ := maximal_ne_bot K p
  rw [Ideal.splitsCompletely_def,
    Ideal.primesOver_split_iff_stabilizer_le_fixingSubgroup
      (S := 𝓞 L) hp (IntermediateField.fixedField H),
    IntermediateField.fixingSubgroup_fixedField]
  constructor
  · intro h q hq
    letI : q.IsPrime := hq.1
    letI : q.LiesOver p := hq.2
    rw [← decomp_eq K L p q]
    exact h
  · intro h
    obtain ⟨q, hq, hqp⟩ := above_exists K L p
    letI : q.IsMaximal := hq
    letI : q.LiesOver p := hqp
    rw [decomp_eq K L p q]
    exact h q ⟨inferInstance, hqp⟩

set_option maxHeartbeats 2000000 in
private lemma finite_residue_of_maximal
    (p : Ideal (𝓞 K)) [p.IsMaximal] :
    Finite p.ResidueField := by
  have hp : p ≠ ⊥ := maximal_ne_bot K p
  letI : NeZero p := ⟨hp⟩
  haveI : Finite (𝓞 K ⧸ p) := by
    first
    | infer_instance
    | apply Nat.finite_of_card_ne_zero
      rw [← Submodule.cardQuot_apply, ← Ideal.absNorm_apply]
      exact Ideal.absNorm_eq_zero_iff.not.mpr hp
  let f : (𝓞 K ⧸ p) × (𝓞 K ⧸ p) → p.ResidueField :=
    fun x => algebraMap (𝓞 K ⧸ p) p.ResidueField x.1 /
      algebraMap (𝓞 K ⧸ p) p.ResidueField x.2
  apply Finite.of_surjective f
  intro x
  obtain ⟨a, b, hb, h⟩ :=
    IsFractionRing.div_surjective (𝓞 K ⧸ p) x
  refine ⟨(a, b), ?_⟩
  exact h

set_option maxHeartbeats 2000000 in
lemma finite_exceptions :
    {p : Ideal (𝓞 K) |
      p.IsMaximal ∧ ¬ Algebra.IsUnramifiedIn (𝓞 L) p}.Finite := by
  classical
  let u : Ideal (𝓞 L) → Ideal (𝓞 K) := fun q => q.under (𝓞 K)
  apply ((NumberField.finite_bad K L).image u).subset
  rintro p ⟨hp, hbad⟩
  letI : p.IsMaximal := hp
  unfold Algebra.IsUnramifiedIn at hbad
  push Not at hbad
  obtain ⟨q, hq, hqp, hram⟩ := hbad
  letI : q.IsPrime := hq
  letI : q.LiesOver p := hqp
  have hu : q.under (𝓞 K) = p := (Ideal.over_def q p).symm
  haveI : (q.under (𝓞 K)).IsMaximal := by
    rw [hu]
    exact hp
  haveI : Finite (q.under (𝓞 K)).ResidueField :=
    finite_residue_of_maximal K (q.under (𝓞 K))
  haveI : PerfectField (q.under (𝓞 K)).ResidueField := inferInstance
  have hqm : q.IsMaximal := by
    apply Ideal.IsMaximal.of_liesOver_isMaximal q p
  have he : q.ramificationIdx (𝓞 K) ≠ 1 := by
    intro heq
    apply hram
    exact (Ideal.ramificationIdx_eq_one_iff
      (q := q) (R := 𝓞 K)).mp heq
  exact ⟨q, ⟨hqm, he⟩, hu⟩

end NumberField.CyclicCount
