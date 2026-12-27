/-
Copyright (c) 2026 Yankun Wang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yankun Wang
-/
module

public import NumberFields_Keune_2023.Ch15.Exercise_15_98_Transfer
public import NumberFields_Keune_2023.Ch15.Proposition_15_95
public import NumberFields_Keune_2023.Ch15.Remark_15_97_IdealGroup
public import Mathlib.FieldTheory.Galois.Basic
public import NumberFields_Keune_2023.Ch15.Proposition_15_95_Frobenius
public import Mathlib.FieldTheory.Finite.Basic
public import Mathlib.NumberTheory.RamificationInertia.Galois
public import Mathlib.NumberTheory.RamificationInertia.Unramified
public import Mathlib.RingTheory.Flat.TorsionFree
public import Mathlib.GroupTheory.GroupAction.Quotient

@[expose] public section

open scoped NumberField Pointwise nonZeroDivisors
open IsDedekindDomain MulAction

noncomputable section

universe u

namespace Subgroup

variable {G : Type u} [Group G]

theorem transfer_apply_of_eq_diff (H : Subgroup G) [H.FiniteIndex] (T : H.LeftTransversal)
    (σ : G) :
    transfer H (Abelianization.of σ) =
      leftTransversals.diff (Abelianization.of : H →* Abelianization H) T (σ • T) := by
  rw [Subgroup.transfer_apply_of, MonoidHom.transfer_def _ T]

end Subgroup

namespace NumberField

variable (K L : Type u) [Field K] [NumberField K] [Field L] [NumberField L] [Algebra K L]
  [FiniteDimensional K L] [IsGalois K L]

private theorem frobenius_order_generates_decomp
    (p : HeightOneSpectrum (𝓞 K)) (Q : Ideal.primesOver p.asIdeal (𝓞 L))
    (hp : Algebra.IsUnramifiedIn (𝓞 L) p.asIdeal)
    [Finite ((𝓞 L) ⧸ Q.val)] :
    let σ := arithFrobAt (𝓞 K) Gal(L/K) Q.val
    orderOf σ = Q.val.inertiaDeg (𝓞 K) ∧
      Subgroup.zpowers σ = MulAction.stabilizer Gal(L/K) Q.val := by
  classical
  letI : Module.Finite (𝓞 K) (𝓞 L) := IsIntegralClosure.finite (𝓞 K) K L (𝓞 L)
  letI : FaithfulSMul (𝓞 K) (𝓞 L) := FaithfulSMul.of_field_isFractionRing _ _ K L
  letI : p.asIdeal.IsMaximal := p.isMaximal
  letI : Q.val.IsMaximal := (show Q.val.IsPrime from inferInstance).isMaximal (Ideal.ne_bot_of_liesOver_of_ne_bot p.ne_bot Q.val)
  letI : Field ((𝓞 K) ⧸ p.asIdeal) := Ideal.Quotient.field _
  letI : Field ((𝓞 L) ⧸ Q.val) := Ideal.Quotient.field _
  letI : Finite ((𝓞 K) ⧸ p.asIdeal) := Ring.HasFiniteQuotients.finiteQuotient p.ne_bot
  letI : Fintype ((𝓞 K) ⧸ p.asIdeal) := Fintype.ofFinite _
  letI : Module.Finite ((𝓞 K) ⧸ p.asIdeal) ((𝓞 L) ⧸ Q.val) :=
    Module.Finite.of_restrictScalars_finite (𝓞 K) _ _
  let σ := arithFrobAt (𝓞 K) Gal(L/K) Q.val
  let D := MulAction.stabilizer Gal(L/K) Q.val
  let σD : D := ⟨σ, IsArithFrobAt.arithFrobAt_mem_stabilizer (𝓞 K) Gal(L/K) Q.val⟩
  let ρ := Ideal.Quotient.stabilizerHom Q.val p.asIdeal Gal(L/K)
  have hin : Nat.card (Q.val.inertia Gal(L/K)) = 1 := by
    rw [Ideal.card_inertia_eq_ramificationIdxIn (G := Gal(L/K)) p.asIdeal Q.val,
      Ideal.ramificationIdxIn_eq_ramificationIdx p.asIdeal Q.val Gal(L/K),
      hp.ramificationIdx_eq_one (show Q.val.LiesOver p.asIdeal from inferInstance)]
  have hρinj : Function.Injective ρ := by
    apply (injective_iff_map_eq_one ρ).mpr
    intro d hd
    have hdker : d ∈ ρ.ker := hd
    have hd' : (d : Gal(L/K)) ∈ Q.val.inertia Gal(L/K) := by
      rw [← Ideal.Quotient.map_ker_stabilizer_subtype Q.val p.asIdeal Gal(L/K)]
      exact ⟨d,hdker,rfl⟩
    rw [Subgroup.eq_bot_of_card_eq _ hin, Subgroup.mem_bot] at hd'
    exact Subtype.ext hd'
  have hρσ : ρ σD = FiniteField.frobeniusAlgEquivOfAlgebraic
      ((𝓞 K) ⧸ p.asIdeal) ((𝓞 L) ⧸ Q.val) := by
    apply AlgEquiv.ext
    rintro ⟨x⟩
    change (Ideal.Quotient.stabilizerHom Q.val p.asIdeal Gal(L/K) σD)
      (Ideal.Quotient.mk Q.val x) = _
    rw [Ideal.Quotient.stabilizerHom_apply, FiniteField.coe_frobeniusAlgEquivOfAlgebraic]
    have hh := (IsArithFrobAt.arithFrobAt (𝓞 K) Gal(L/K) Q.val).mk_apply x
    change Ideal.Quotient.mk Q.val (σ • x) =
      (Ideal.Quotient.mk Q.val x) ^ Nat.card ((𝓞 K) ⧸ Q.val.under (𝓞 K)) at hh
    rw [← Q.val.over_def p.asIdeal, Nat.card_eq_fintype_card] at hh
    exact hh
  have hord : orderOf σD = Q.val.inertiaDeg (𝓞 K) := by
    rw [← orderOf_injective ρ hρinj, hρσ, FiniteField.orderOf_frobeniusAlgEquivOfAlgebraic,
      ← Ideal.inertiaDeg_eq_of_isMaximal p.asIdeal Q.val]
  have hcard : Nat.card D = Q.val.inertiaDeg (𝓞 K) := by
    rw [Ideal.card_stabilizer_eq (G := Gal(L/K)) p.asIdeal Q.val,
      Ideal.ramificationIdxIn_eq_ramificationIdx p.asIdeal Q.val Gal(L/K),
      hp.ramificationIdx_eq_one (show Q.val.LiesOver p.asIdeal from inferInstance), one_mul,
      Ideal.inertiaDegIn_eq_inertiaDeg p.asIdeal Q.val Gal(L/K)]
  have htop : Subgroup.zpowers σD = ⊤ := by
    apply Subgroup.eq_top_of_card_eq
    rw [Nat.card_zpowers,hord,hcard]
  refine ⟨?_,?_⟩
  · exact (Subgroup.orderOf_coe σD).trans hord
  · apply le_antisymm
    · exact Subgroup.zpowers_le.mpr σD.property
    · intro a ha
      have hmem : (⟨a,ha⟩ : D) ∈ Subgroup.zpowers σD := by rw [htop]; trivial
      obtain ⟨n,hn⟩ := hmem
      exact ⟨n,congrArg Subtype.val hn⟩

private def contractPrime (E : IntermediateField K L) (p : HeightOneSpectrum (𝓞 K))
    (P : Ideal.primesOver p.asIdeal (𝓞 L)) : Ideal.primesOver p.asIdeal (𝓞 E) :=
  ⟨P.val.under (𝓞 E), inferInstance, ⟨by
    rw [Ideal.under_under, ← P.val.over_def p.asIdeal]⟩⟩

private def translatePrime (p : HeightOneSpectrum (𝓞 K))
    (g : Gal(L/K)) (P : Ideal.primesOver p.asIdeal (𝓞 L)) :
    Ideal.primesOver p.asIdeal (𝓞 L) :=
  ⟨g • P.val, inferInstance, inferInstance⟩

private theorem fixingSubgroup_smul_eq (E : IntermediateField K L) (h : E.fixingSubgroup)
    (P : Ideal (𝓞 L)) :
    IntermediateField.fixingSubgroupEquiv E h • P = (h.val : Gal(L/K)) • P := by
  rfl

private theorem contractPrime_fixing (E : IntermediateField K L)
    (p : HeightOneSpectrum (𝓞 K)) (h : Gal(L/K)) (hh : h ∈ E.fixingSubgroup)
    (P : Ideal.primesOver p.asIdeal (𝓞 L)) :
    contractPrime K L E p (translatePrime K L p h P) = contractPrime K L E p P := by
  apply Subtype.ext
  change (h • P.val).under (𝓞 E) = P.val.under (𝓞 E)
  rw [← fixingSubgroup_smul_eq K L E ⟨h,hh⟩ P.val, Ideal.under_smul]

private def primeContractionCoset (E : IntermediateField K L) (p : HeightOneSpectrum (𝓞 K))
    (Q : Ideal.primesOver p.asIdeal (𝓞 L)) :
    Gal(L/K) ⧸ E.fixingSubgroup → Ideal.primesOver p.asIdeal (𝓞 E) :=
  Quotient.lift (fun g : Gal(L/K) ↦ contractPrime K L E p (translatePrime K L p g⁻¹ Q)) (by
    intro a b hab
    have hm : a⁻¹ * b ∈ E.fixingSubgroup := QuotientGroup.eq.mp (Quotient.sound hab)
    have hi : b⁻¹ * a ∈ E.fixingSubgroup := by
      simpa using E.fixingSubgroup.inv_mem hm
    calc
      contractPrime K L E p (translatePrime K L p a⁻¹ Q) =
        contractPrime K L E p (translatePrime K L p (b⁻¹*a) (translatePrime K L p a⁻¹ Q)) :=
          (contractPrime_fixing K L E p _ hi _).symm
      _ = contractPrime K L E p (translatePrime K L p b⁻¹ Q) := by
        apply congrArg (contractPrime K L E p)
        apply Subtype.ext
        change (b⁻¹*a) • (a⁻¹ • Q.val) = b⁻¹ • Q.val
        simp [mul_smul])

private theorem primeContractionCoset_smul (E : IntermediateField K L)
    (p : HeightOneSpectrum (𝓞 K)) (Q : Ideal.primesOver p.asIdeal (𝓞 L))
    (d : Gal(L/K)) (hd : d • Q.val = Q.val) (g : Gal(L/K)) :
    primeContractionCoset K L E p Q (d • (g : Gal(L/K) ⧸ E.fixingSubgroup)) =
      primeContractionCoset K L E p Q g := by
  have hi : d⁻¹ • Q.val = Q.val := by
    calc
      d⁻¹ • Q.val = d⁻¹ • (d • Q.val) := by rw [hd]
      _ = Q.val := inv_smul_smul d Q.val
  change contractPrime K L E p (translatePrime K L p (d*g)⁻¹ Q) =
    contractPrime K L E p (translatePrime K L p g⁻¹ Q)
  apply congrArg (contractPrime K L E p)
  apply Subtype.ext
  change (d*g)⁻¹ • Q.val = g⁻¹ • Q.val
  rw [mul_inv_rev, mul_smul, hi]

private def primeContractionOrbit (E : IntermediateField K L) (p : HeightOneSpectrum (𝓞 K))
    (Q : Ideal.primesOver p.asIdeal (𝓞 L)) (σ : Gal(L/K))
    (hD : Subgroup.zpowers σ = MulAction.stabilizer Gal(L/K) Q.val) :
    Quotient (orbitRel (Subgroup.zpowers σ) (Gal(L/K) ⧸ E.fixingSubgroup)) →
      Ideal.primesOver p.asIdeal (𝓞 E) :=
  Quotient.lift (primeContractionCoset K L E p Q) (by
    rintro a b ⟨d,hd⟩
    subst a
    induction b using Quotient.inductionOn with
    | _ g =>
      have hq : (d : Gal(L/K)) • Q.val = Q.val := by
        let a : Gal(L/K) := d.val
        have hm : a ∈ Subgroup.zpowers σ := d.property
        rwa [hD] at hm
      exact primeContractionCoset_smul K L E p Q d hq g)

set_option maxHeartbeats 1000000 in
private noncomputable def orbitPrimesEquiv (E : IntermediateField K L)
    (p : HeightOneSpectrum (𝓞 K)) (Q : Ideal.primesOver p.asIdeal (𝓞 L))
    (σ : Gal(L/K)) (hD : Subgroup.zpowers σ = MulAction.stabilizer Gal(L/K) Q.val) :
    Quotient (orbitRel (Subgroup.zpowers σ) (Gal(L/K) ⧸ E.fixingSubgroup)) ≃
      Ideal.primesOver p.asIdeal (𝓞 E) := by
  classical
  letI : p.asIdeal.IsMaximal := p.isMaximal
  letI : Module.Finite (𝓞 K) (𝓞 L) := IsIntegralClosure.finite (𝓞 K) K L (𝓞 L)
  letI : Module.Finite (𝓞 E) (𝓞 L) := IsIntegralClosure.finite (𝓞 E) E L (𝓞 L)
  refine Equiv.ofBijective (primeContractionOrbit K L E p Q σ hD) ⟨?_,?_⟩
  · intro a b
    induction a using Quotient.inductionOn with
    | _ a =>
      induction b using Quotient.inductionOn with
      | _ b =>
        induction a using Quotient.inductionOn with
        | _ g =>
          induction b using Quotient.inductionOn with
          | _ k =>
            intro he
            change contractPrime K L E p (translatePrime K L p g⁻¹ Q) =
              contractPrime K L E p (translatePrime K L p k⁻¹ Q) at he
            let P₁ : Ideal.primesOver p.asIdeal (𝓞 L) := translatePrime K L p g⁻¹ Q
            let P₂ : Ideal.primesOver p.asIdeal (𝓞 L) := translatePrime K L p k⁻¹ Q
            have he' : P₁.val.under (𝓞 E) = P₂.val.under (𝓞 E) := congrArg Subtype.val he
            obtain ⟨s,hs⟩ := Algebra.IsInvariant.exists_smul_of_under_eq (𝓞 E) (𝓞 L)
              Gal(L/E) P₁.val P₂.val he'
            let h := (IntermediateField.fixingSubgroupEquiv E).symm s
            have hP : P₂.val = h.val • P₁.val := by
              rw [← fixingSubgroup_smul_eq K L E h P₁.val]
              simpa [h] using hs
            let d := k * h.val * g⁻¹
            have hd : d ∈ Subgroup.zpowers σ := by
              rw [hD, mem_stabilizer_iff]
              change (k * h.val * g⁻¹) • Q.val = Q.val
              rw [mul_smul, mul_smul]
              change k • (h.val • P₁.val) = Q.val
              rw [← hP]
              rw [show P₂.val = k⁻¹ • Q.val from rfl]
              exact smul_inv_smul k Q.val
            apply Quotient.sound
            apply (orbitRel (Subgroup.zpowers σ) (Gal(L/K) ⧸ E.fixingSubgroup)).symm
            refine ⟨⟨d,hd⟩,?_⟩
            change ((d*g : Gal(L/K)) : Gal(L/K) ⧸ E.fixingSubgroup) = (k : Gal(L/K) ⧸ E.fixingSubgroup)
            apply QuotientGroup.eq.mpr
            have hh : (d*g)⁻¹ * k = h.val⁻¹ := by dsimp [d]; group
            rw [hh]
            exact E.fixingSubgroup.inv_mem h.property
  · intro q
    haveI : q.val.IsMaximal := (show q.val.IsPrime from inferInstance).isMaximal
      (Ideal.ne_bot_of_liesOver_of_ne_bot p.ne_bot q.val)
    letI : FaithfulSMul (𝓞 E) (𝓞 L) := FaithfulSMul.of_field_isFractionRing _ _ E L
    obtain ⟨⟨P,hP,hPq⟩⟩ := (inferInstance : Nonempty (Ideal.primesOver q.val (𝓞 L)))
    letI : P.IsPrime := hP
    letI : P.LiesOver q.val := hPq
    letI : P.LiesOver p.asIdeal := Ideal.LiesOver.trans P q.val p.asIdeal
    obtain ⟨s,hs⟩ := Ideal.exists_smul_eq_of_isGaloisGroup p.asIdeal Q.val P Gal(L/K)
    refine ⟨Quotient.mk _ ((s⁻¹ : Gal(L/K)) : Gal(L/K) ⧸ E.fixingSubgroup),?_⟩
    apply Subtype.ext
    change ((s⁻¹)⁻¹ • Q.val).under (𝓞 E) = q.val
    rw [inv_inv, hs, ← P.over_def q.val]

private theorem arithFrob_return (E : IntermediateField K L)
    (p : HeightOneSpectrum (𝓞 K)) (P : Ideal.primesOver p.asIdeal (𝓞 L))
    (hp : Algebra.IsUnramifiedIn (𝓞 L) p.asIdeal)
    (σ : Gal(L/K)) (hσ : IsArithFrobAt (𝓞 K) σ P.val)
    [Finite ((𝓞 L) ⧸ P.val)] :
    (arithFrobAt (𝓞 E) Gal(L/E) P.val).restrictScalars K =
      σ ^ (P.val.under (𝓞 E)).inertiaDeg (𝓞 K) := by
  letI : Module.Finite (𝓞 K) (𝓞 E) := IsIntegralClosure.finite (𝓞 K) K E (𝓞 E)
  letI : Module.Finite (𝓞 K) (𝓞 L) := IsIntegralClosure.finite (𝓞 K) K L (𝓞 L)
  letI : Module.Finite (𝓞 E) (𝓞 L) := IsIntegralClosure.finite (𝓞 E) E L (𝓞 L)
  let q := contractPrime K L E p P
  letI : p.asIdeal.IsMaximal := p.isMaximal
  letI : q.val.IsMaximal := (show q.val.IsPrime from inferInstance).isMaximal
    (Ideal.ne_bot_of_liesOver_of_ne_bot p.ne_bot q.val)
  let τ := arithFrobAt (𝓞 E) Gal(L/E) P.val
  have hτ : IsArithFrobAt (𝓞 E) τ P.val := IsArithFrobAt.arithFrobAt _ _ _
  have hcard : Nat.card ((𝓞 K) ⧸ p.asIdeal) ^ q.val.inertiaDeg (𝓞 K) =
      Nat.card ((𝓞 E) ⧸ q.val) := Ideal.cardQuot_pow_inertiaDeg p.asIdeal q.val
  have hσpow (n : ℕ) (x : 𝓞 L) :
      Ideal.Quotient.mk P.val ((σ ^ n) • x) =
        (Ideal.Quotient.mk P.val x) ^ (Nat.card ((𝓞 K) ⧸ p.asIdeal) ^ n) := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [pow_succ', mul_smul]
      change Ideal.Quotient.mk P.val (σ • ((σ ^ n) • x)) = _
      have h := hσ.mk_apply ((σ ^ n) • x)
      change Ideal.Quotient.mk P.val (σ • ((σ ^ n) • x)) =
        Ideal.Quotient.mk P.val ((σ ^ n) • x) ^ Nat.card ((𝓞 K) ⧸ P.val.under (𝓞 K)) at h
      rw [h, ← P.val.over_def p.asIdeal, ih, ← pow_mul, pow_succ]
  let n := q.val.inertiaDeg (𝓞 K)
  have hn (x : 𝓞 L) : τ.restrictScalars K • x - (σ ^ n) • x ∈ P.val := by
    apply Ideal.Quotient.eq.mp
    rw [hσpow, hcard]
    exact hτ.mk_apply x
  have hmem : τ.restrictScalars K * (σ ^ n)⁻¹ ∈ P.val.inertia Gal(L/K) := by
    intro x
    simpa [mul_smul] using hn ((σ ^ n)⁻¹ • x)
  have hIn : Nat.card (P.val.inertia Gal(L/K)) = 1 :=
    (Ideal.card_inertia_eq_ramificationIdxIn (G := Gal(L/K)) p.asIdeal P.val).trans
      ((Ideal.ramificationIdxIn_eq_ramificationIdx p.asIdeal P.val Gal(L/K)).trans
        (hp.ramificationIdx_eq_one (show P.val.LiesOver p.asIdeal from inferInstance)))
  rw [Subgroup.eq_bot_of_card_eq _ hIn, Subgroup.mem_bot] at hmem
  exact mul_inv_eq_one.mp hmem

private theorem periodic_coset_iff (E : IntermediateField K L) (σ g : Gal(L/K)) (n : ℕ) :
    Function.IsPeriodicPt (σ • ·) n (g : Gal(L/K) ⧸ E.fixingSubgroup) ↔
      g⁻¹ * σ ^ n * g ∈ E.fixingSubgroup := by
  have hi (x : Gal(L/K) ⧸ E.fixingSubgroup) (n : ℕ) :
      (fun y : Gal(L/K) ⧸ E.fixingSubgroup => σ • y)^[n] x = (σ ^ n) • x := by
    induction n with
    | zero => simp
    | succ n ih => rw [Function.iterate_succ_apply', ih, pow_succ', mul_smul]
  change (fun y : Gal(L/K) ⧸ E.fixingSubgroup => σ • y)^[n] (g : Gal(L/K) ⧸ E.fixingSubgroup) =
    (g : Gal(L/K) ⧸ E.fixingSubgroup) ↔ _
  rw [hi]
  change ((σ ^ n * g : Gal(L/K)) : Gal(L/K) ⧸ E.fixingSubgroup) = (g : Gal(L/K) ⧸ E.fixingSubgroup) ↔ _
  rw [eq_comm, QuotientGroup.eq, mul_assoc]

set_option maxHeartbeats 1000000 in
private theorem frobenius_period_and_return (E : IntermediateField K L)
    (p : HeightOneSpectrum (𝓞 K)) (Q : Ideal.primesOver p.asIdeal (𝓞 L))
    (hp : Algebra.IsUnramifiedIn (𝓞 L) p.asIdeal) [Finite ((𝓞 L) ⧸ Q.val)]
    (g : Gal(L/K)) :
    let σ := arithFrobAt (𝓞 K) Gal(L/K) Q.val
    let P : Ideal.primesOver p.asIdeal (𝓞 L) := translatePrime K L p g⁻¹ Q
    let q := contractPrime K L E p P
    letI : Finite ((𝓞 L) ⧸ P.val) := Ring.HasFiniteQuotients.finiteQuotient (Ideal.ne_bot_of_liesOver_of_ne_bot p.ne_bot P.val)
    let t := Function.minimalPeriod (σ • ·) (g : Gal(L/K) ⧸ E.fixingSubgroup)
    t = q.val.inertiaDeg (𝓞 K) ∧
      (arithFrobAt (𝓞 E) Gal(L/E) P.val).restrictScalars K = g⁻¹ * σ^t * g := by
  classical
  letI : Module.Finite (𝓞 K) (𝓞 E) := IsIntegralClosure.finite (𝓞 K) K E (𝓞 E)
  letI : Module.Finite (𝓞 K) (𝓞 L) := IsIntegralClosure.finite (𝓞 K) K L (𝓞 L)
  letI : Module.Finite (𝓞 E) (𝓞 L) := IsIntegralClosure.finite (𝓞 E) E L (𝓞 L)
  letI : FaithfulSMul (𝓞 K) (𝓞 L) := FaithfulSMul.of_field_isFractionRing _ _ K L
  letI : FaithfulSMul (𝓞 E) (𝓞 L) := FaithfulSMul.of_field_isFractionRing _ _ E L
  let σ := arithFrobAt (𝓞 K) Gal(L/K) Q.val
  let P : Ideal.primesOver p.asIdeal (𝓞 L) := translatePrime K L p g⁻¹ Q
  let q := contractPrime K L E p P
  let t := Function.minimalPeriod (σ • ·) (g : Gal(L/K) ⧸ E.fixingSubgroup)
  let f := q.val.inertiaDeg (𝓞 K)
  letI : Finite ((𝓞 L) ⧸ P.val) :=
    Ring.HasFiniteQuotients.finiteQuotient (Ideal.ne_bot_of_liesOver_of_ne_bot p.ne_bot P.val)
  letI : p.asIdeal.IsMaximal := p.isMaximal
  letI : q.val.IsMaximal := (show q.val.IsPrime from inferInstance).isMaximal
    (Ideal.ne_bot_of_liesOver_of_ne_bot p.ne_bot q.val)
  letI : P.val.LiesOver q.val := ⟨rfl⟩
  have hc : IsArithFrobAt (𝓞 K) (g⁻¹ * σ * g) P.val := by
    simpa [P, σ, translatePrime] using (IsArithFrobAt.arithFrobAt (𝓞 K) Gal(L/K) Q.val).conj g⁻¹
  have he := arithFrob_return K L E p P hp (g⁻¹ * σ * g) hc
  have hret : (arithFrobAt (𝓞 E) Gal(L/E) P.val).restrictScalars K = g⁻¹ * σ ^ f * g := by
    rw [show g⁻¹ * σ ^ f * g = (g⁻¹ * σ * g)^f from by simpa only [inv_inv] using
      (conj_pow (a := g⁻¹) (b := σ) (i := f)).symm]
    exact he
  have htf : t ∣ f := by
    have hm : g⁻¹ * σ ^ f * g ∈ E.fixingSubgroup := by
      rw [← hret]
      exact ((IntermediateField.fixingSubgroupEquiv E).symm
        (arithFrobAt (𝓞 E) Gal(L/E) P.val)).property
    exact ((periodic_coset_iff K L E σ g f).mpr hm).minimalPeriod_dvd
  have hmem : g⁻¹ * σ ^ t * g ∈ E.fixingSubgroup :=
    (periodic_coset_iff K L E σ g t).mp (Function.isPeriodicPt_minimalPeriod _ _)
  let h : E.fixingSubgroup := ⟨g⁻¹ * σ ^ t * g,hmem⟩
  let τ := IntermediateField.fixingSubgroupEquiv E h
  have hs : τ • P.val = P.val := by
    rw [fixingSubgroup_smul_eq K L E]
    change (g⁻¹ * σ ^ t * g) • P.val = P.val
    rw [show P.val = g⁻¹ • Q.val from rfl]
    have hst : σ ^ t ∈ MulAction.stabilizer Gal(L/K) Q.val :=
      (MulAction.stabilizer Gal(L/K) Q.val).pow_mem
        (IsArithFrobAt.arithFrobAt_mem_stabilizer (𝓞 K) Gal(L/K) Q.val) t
    have hh : σ ^ t • Q.val = Q.val := hst
    simp only [mul_smul, smul_inv_smul, hh]
  have hidx : P.val.ramificationIdx (𝓞 E) = 1 := by
    have hU := hp.ramificationIdx_eq_one (show P.val.LiesOver p.asIdeal from inferInstance)
    rw [Ideal.ramificationIdx_tower (R := 𝓞 K) q.val P.val] at hU
    exact Nat.dvd_one.mp ⟨q.val.ramificationIdx (𝓞 K), by simpa [mul_comm] using hU.symm⟩
  let D := MulAction.stabilizer Gal(L/E) P.val
  let d : D := ⟨τ,hs⟩
  have hcard : Nat.card D = P.val.inertiaDeg (𝓞 E) := by
    rw [Ideal.card_stabilizer_eq (G := Gal(L/E)) q.val P.val,
      Ideal.ramificationIdxIn_eq_ramificationIdx q.val P.val Gal(L/E), hidx, one_mul,
      Ideal.inertiaDegIn_eq_inertiaDeg q.val P.val Gal(L/E)]
  have hd : d ^ P.val.inertiaDeg (𝓞 E) = 1 := by rw [← hcard]; exact pow_card_eq_one'
  have hd' := congrArg (fun z : D ↦ (z.val : Gal(L/E)).restrictScalars K) hd
  have hpow : (g⁻¹ * σ ^ t * g) ^ P.val.inertiaDeg (𝓞 E) = 1 := by
    change (AlgEquiv.restrictScalarsHom K : Gal(L/E) →* Gal(L/K))
      ((d : Gal(L/E)) ^ P.val.inertiaDeg (𝓞 E)) =
      (AlgEquiv.restrictScalarsHom K : Gal(L/E) →* Gal(L/K)) 1 at hd'
    rw [map_pow,map_one] at hd'
    exact hd'
  have hpow' : σ ^ (t * P.val.inertiaDeg (𝓞 E)) = 1 := by
    rw [show (g⁻¹ * σ ^ t * g) ^ P.val.inertiaDeg (𝓞 E) =
      g⁻¹ * σ ^ (t * P.val.inertiaDeg (𝓞 E)) * g by
        simpa only [inv_inv,pow_mul] using (conj_pow (a := g⁻¹) (b := σ ^ t)
          (i := P.val.inertiaDeg (𝓞 E)))] at hpow
    calc
      _ = g * (g⁻¹ * σ ^ (t * P.val.inertiaDeg (𝓞 E)) * g) * g⁻¹ := by group
      _ = 1 := by rw [hpow]; group
  have hdiv := orderOf_dvd_iff_pow_eq_one.mpr hpow'
  rw [(frobenius_order_generates_decomp K L p Q hp).1,
    Ideal.inertiaDeg_eq_of_isGaloisGroup p.asIdeal Q.val P.val Gal(L/K),
    Ideal.inertiaDeg_tower (R := 𝓞 K) q.val P.val] at hdiv
  have hft : f ∣ t := (mul_dvd_mul_iff_right (P.val.inertiaDeg_pos (𝓞 E)).ne').mp
    (by simpa [mul_comm] using hdiv)
  have hEq : t = f := Nat.dvd_antisymm htf hft
  refine ⟨hEq,?_⟩
  change (arithFrobAt (𝓞 E) Gal(L/E) P.val).restrictScalars K = g⁻¹ * σ^t * g
  rw [hEq]
  exact hret

private def heightOneOver (E : IntermediateField K L)
    (p : HeightOneSpectrum (𝓞 K)) (q : Ideal.primesOver p.asIdeal (𝓞 E)) :
    HeightOneSpectrum (𝓞 E) :=
  ⟨q.val, inferInstance, Ideal.ne_bot_of_liesOver_of_ne_bot p.ne_bot q.val⟩

private theorem unramified_above (E : IntermediateField K L)
    (p : HeightOneSpectrum (𝓞 K)) (q : Ideal.primesOver p.asIdeal (𝓞 E))
    (hp : Algebra.IsUnramifiedIn (𝓞 L) p.asIdeal) :
    q.val.ramificationIdx (𝓞 K) = 1 ∧ Algebra.IsUnramifiedIn (𝓞 L) q.val := by
  letI : Module.Finite (𝓞 K) (𝓞 E) := IsIntegralClosure.finite (𝓞 K) K E (𝓞 E)
  letI : Module.Finite (𝓞 K) (𝓞 L) := IsIntegralClosure.finite (𝓞 K) K L (𝓞 L)
  letI : Module.Finite (𝓞 E) (𝓞 L) := IsIntegralClosure.finite (𝓞 E) E L (𝓞 L)
  letI : FaithfulSMul (𝓞 E) (𝓞 L) := FaithfulSMul.of_field_isFractionRing _ _ E L
  have hidx (P : Ideal.primesOver q.val (𝓞 L)) :
      q.val.ramificationIdx (𝓞 K) * P.val.ramificationIdx (𝓞 E) = 1 := by
    letI : P.val.LiesOver p.asIdeal := Ideal.LiesOver.trans P.val q.val p.asIdeal
    exact (Ideal.ramificationIdx_tower (R := 𝓞 K) q.val P.val).symm.trans
      (hp.ramificationIdx_eq_one (show P.val.LiesOver p.asIdeal from inferInstance))
  constructor
  · obtain ⟨P⟩ := Ideal.nonempty_primesOver (S := 𝓞 L) q.val
    exact Nat.dvd_one.mp ⟨P.val.ramificationIdx (𝓞 E), (hidx P).symm⟩
  · rw [Algebra.isUnramifiedIn_iff_forall_ramificationIdx_eq_one]
    intro P hP hPq
    let P' : Ideal.primesOver q.val (𝓞 L) := ⟨P,hP,hPq⟩
    have hz := hidx P'
    change q.val.ramificationIdx (𝓞 K) * P.ramificationIdx (𝓞 E) = 1 at hz
    exact Nat.dvd_one.mp ⟨q.val.ramificationIdx (𝓞 K), by rw [mul_comm]; exact hz.symm⟩

set_option maxHeartbeats 1400000 in
private theorem transfer_prime_square (E : IntermediateField K L)
    (Φ : GeneralizedArtinMap K L) (Ψ : GeneralizedArtinMap E L)
    (p : HeightOneSpectrum (𝓞 K)) (hp : Algebra.IsUnramifiedIn (𝓞 L) p.asIdeal) :
    (Abelianization.map (IntermediateField.fixingSubgroupEquiv E).toMonoidHom)
      (Subgroup.transfer E.fixingSubgroup
        (Φ.toFun ⟨HeightOneSpectrum.primeIdealUnit K p,
          primeIdealUnit_mem_unramifiedIdealGroup K L hp⟩)) =
    Ψ.toFun (unramifiedIdealGroupExtension K E L
      ⟨HeightOneSpectrum.primeIdealUnit K p,primeIdealUnit_mem_unramifiedIdealGroup K L hp⟩) := by
  classical
  letI : Module.Finite (𝓞 K) (𝓞 E) := IsIntegralClosure.finite (𝓞 K) K E (𝓞 E)
  letI : Module.Finite (𝓞 K) (𝓞 L) := IsIntegralClosure.finite (𝓞 K) K L (𝓞 L)
  letI : Module.Finite (𝓞 E) (𝓞 L) := IsIntegralClosure.finite (𝓞 E) E L (𝓞 L)
  letI : FaithfulSMul (𝓞 K) (𝓞 E) := FaithfulSMul.of_field_isFractionRing _ _ K E
  letI : FaithfulSMul (𝓞 K) (𝓞 L) := FaithfulSMul.of_field_isFractionRing _ _ K L
  letI : Module.IsTorsionFree (𝓞 K) (𝓞 E) := by infer_instance
  letI : p.asIdeal.IsMaximal := p.isMaximal
  obtain ⟨Q⟩ := Ideal.nonempty_primesOver (S := 𝓞 L) p.asIdeal
  letI : Finite ((𝓞 L) ⧸ Q.val) :=
    Ring.HasFiniteQuotients.finiteQuotient (Ideal.ne_bot_of_liesOver_of_ne_bot p.ne_bot Q.val)
  let σ := arithFrobAt (𝓞 K) Gal(L/K) Q.val
  let H := E.fixingSubgroup
  let O := Quotient (orbitRel (Subgroup.zpowers σ) (Gal(L/K) ⧸ H))
  letI : Fintype O := Fintype.ofFinite _
  let e := orbitPrimesEquiv K L E p Q σ (frobenius_order_generates_decomp K L p Q hp).2
  let b (q : Ideal.primesOver p.asIdeal (𝓞 E)) : unramifiedIdealGroup E L :=
    ⟨HeightOneSpectrum.primeIdealUnit E (heightOneOver K L E p q),
      primeIdealUnit_mem_unramifiedIdealGroup E L (unramified_above K L E p q hp).2⟩
  have hProd : unramifiedIdealGroupExtension K E L
      ⟨HeightOneSpectrum.primeIdealUnit K p,primeIdealUnit_mem_unramifiedIdealGroup K L hp⟩ =
      ∏ q : Ideal.primesOver p.asIdeal (𝓞 E), b q := by
    let c : unramifiedIdealGroup E L →* FractionalIdeal (𝓞 E)⁰ E :=
      (Units.coeHom _).comp (unramifiedIdealGroup E L).subtype
    have hc : Function.Injective c :=
      (show Function.Injective (Units.coeHom (FractionalIdeal (𝓞 E)⁰ E)) from Units.coeHom_injective).comp
        (unramifiedIdealGroup E L).subtype_injective
    apply hc
    rw [map_prod]
    change ((fractionalIdealExtensionHom K E (HeightOneSpectrum.primeIdealUnit K p)) :
      FractionalIdeal (𝓞 E)⁰ E) = ∏ q : Ideal.primesOver p.asIdeal (𝓞 E),
        (q.val : FractionalIdeal (𝓞 E)⁰ E)
    rw [fractionalIdealExtensionHom_apply,HeightOneSpectrum.coe_primeIdealUnit,
      FractionalIdeal.extendedHom_coeIdeal_eq_map]
    have he : p.asIdeal.map (algebraMap (𝓞 K) (𝓞 E)) =
        ∏ q : Ideal.primesOver p.asIdeal (𝓞 E), q.val := by
      rw [Ideal.map_algebraMap_eq_finsetProd_pow p.ne_bot, ← Finset.prod_set_coe]
      apply Fintype.prod_congr
      intro q
      rw [(unramified_above K L E p q hp).1, pow_one]
    rw [he]
    exact map_prod (FractionalIdeal.coeIdealHom (𝓞 E)⁰ E) _ _
  rw [Φ.map_primeIdealUnit p hp, generalizedFrobenius_eq_arithFrobAt K L p Q,
    Subgroup.transfer_apply_of, MonoidHom.transfer_eq_prod_quotient_orbitRel_zpowers_quot,
    map_prod, hProd, map_prod]
  refine Fintype.prod_equiv e _ _ ?_
  intro o
  let g := (Quotient.out o).out
  let P : Ideal.primesOver p.asIdeal (𝓞 L) := translatePrime K L p g⁻¹ Q
  let q := contractPrime K L E p P
  have hq : e o = q := by
    change primeContractionOrbit K L E p Q σ (frobenius_order_generates_decomp K L p Q hp).2 o = q
    conv_lhs => rw [← Quotient.out_eq o]
    change primeContractionCoset K L E p Q (Quotient.out o) = q
    rw [← QuotientGroup.out_eq' (Quotient.out o)]
    rfl
  have hper := (frobenius_period_and_return K L E p Q hp g).2
  have hcos : (g : Gal(L/K) ⧸ H) = Quotient.out o := QuotientGroup.out_eq' _
  rw [hcos] at hper
  letI : Finite ((𝓞 L) ⧸ P.val) :=
    Ring.HasFiniteQuotients.finiteQuotient (Ideal.ne_bot_of_liesOver_of_ne_bot p.ne_bot P.val)
  let PP : Ideal.primesOver (heightOneOver K L E p q).asIdeal (𝓞 L) :=
    ⟨P.val, inferInstance, ⟨rfl⟩⟩
  change Abelianization.map (IntermediateField.fixingSubgroupEquiv E).toMonoidHom
    (Abelianization.of _) = Ψ.toFun (b (e o))
  rw [hq, Abelianization.map_of, Ψ.map_primeIdealUnit (heightOneOver K L E p q) (unramified_above K L E p q hp).2,
    generalizedFrobenius_eq_arithFrobAt E L _ PP]
  apply congrArg Abelianization.of
  apply (AlgEquiv.restrictScalarsHom_injective K)
  exact hper.symm

set_option maxHeartbeats 500000 in

theorem transfer_comp_generalizedArtinMap (K' : IntermediateField K L)
    (Φ : GeneralizedArtinMap K L) (Φ' : GeneralizedArtinMap K' L) :
    (Abelianization.map (IntermediateField.fixingSubgroupEquiv K').toMonoidHom).comp
        ((Subgroup.transfer K'.fixingSubgroup).comp Φ.toFun) =
      Φ'.toFun.comp (unramifiedIdealGroupExtension K K' L) := by
  let A := (Abelianization.map (IntermediateField.fixingSubgroupEquiv K').toMonoidHom).comp
        ((Subgroup.transfer K'.fixingSubgroup).comp Φ.toFun)
  let B := Φ'.toFun.comp (unramifiedIdealGroupExtension K K' L)
  let S := A.eqLocus B
  have hS : unramifiedIdealGroup K L ≤ S.map (unramifiedIdealGroup K L).subtype := by
    refine (unramifiedIdealGroup_closure K L).trans_le ((Subgroup.closure_le _).mpr ?_)
    rintro _ ⟨p, hp, rfl⟩
    refine ⟨⟨_, primeIdealUnit_mem_unramifiedIdealGroup K L hp⟩, ?_, rfl⟩
    exact transfer_prime_square K L K' Φ Φ' p hp
  apply MonoidHom.ext
  intro y
  obtain ⟨z,hz,heq⟩ := hS y.property
  have hzy : z = y := Subtype.ext heq
  exact hzy ▸ hz

end NumberField
