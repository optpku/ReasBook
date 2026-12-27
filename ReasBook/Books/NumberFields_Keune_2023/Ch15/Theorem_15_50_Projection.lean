/-
Copyright (c) 2026 Yankun Wang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yankun Wang
-/
module

public import NumberFields_Keune_2023.Ch15.Theorem_15_50_Over

@[expose] public noncomputable section
universe u
open scoped NumberField nonZeroDivisors IsMulCommutative Pointwise
open IsDedekindDomain Filter Topology Module
namespace NumberField.NFChebotarev
set_option backward.isDefEq.respectTransparency false
variable {K L : Type u} [Field K] [NumberField K] [Field L] [NumberField L] [Algebra K L]

open Ideal MulAction
variable [FiniteDimensional K L] [IsGalois K L] (E : IntermediateField K L)
  (τ : Gal(L/E)) (he : E.fixingSubgroup = Subgroup.zpowers (τ.restrictScalars K))

set_option maxHeartbeats 1800000 in
include he in
lemma contraction (p : frobSet (τ.restrictScalars K))
    (q : aboveAt (τ.restrictScalars K) p.val) :
    q.val.under (𝓞 E) ∈ good E τ ∧ (q.val.under (𝓞 E)).under (𝓞 K) = p.val := by
  obtain ⟨hp,hu,_⟩ := p.property
  obtain ⟨hq,hqp,hσ⟩ := q.property
  let r := q.val.under (𝓞 E)
  letI : r.IsMaximal := (Ideal.comap_isPrime _ q.val).isMaximal
    (Ideal.IsIntegral.comap_ne_bot _ (NeZero.ne q.val))
  letI : q.val.LiesOver r := ⟨rfl⟩
  letI : r.LiesOver p.val := Ideal.LiesOver.tower_bot q.val r p.val
  have h : r.under (𝓞 K) = p.val := (r.over_def p.val).symm
  have hn : Ideal.absNorm r = Ideal.absNorm (r.under (𝓞 K)) :=
    (fixed_norm E he hu hσ r).trans (congrArg Ideal.absNorm h.symm)
  exact ⟨⟨⟨⟨inferInstance,unramified E hu r,q.val,hq,inferInstance,
    (change_frob E τ hn).mpr hσ⟩,hn⟩,h.symm ▸ hu⟩,h⟩

set_option maxHeartbeats 1800000 in
include he in
lemma projection_card (p : frobSet (τ.restrictScalars K)) :
    Nat.card {r : good E τ // project E τ r = p} =
      Nat.card (aboveAt (τ.restrictScalars K) p.val) := by
  let f : aboveAt (τ.restrictScalars K) p.val → {r : good E τ // project E τ r = p} :=
    fun q => ⟨⟨_,(contraction E τ he p q).1⟩,Subtype.ext (contraction E τ he p q).2⟩
  symm
  apply Nat.card_congr
  apply Equiv.ofBijective f
  constructor
  · intro q s h
    obtain ⟨hp,hu,_⟩ := p.property
    obtain ⟨hq,hqp,hσ⟩ := q.property
    obtain ⟨hs,hsp,_⟩ := s.property
    let r := q.val.under (𝓞 E)
    letI : r.IsMaximal := (contraction E τ he p q).1.1.1.1
    letI : q.val.LiesOver r := ⟨rfl⟩
    letI : s.val.LiesOver r := ⟨congrArg (fun a => a.val.val) h⟩
    letI : IsGaloisGroup Gal(L/E) (𝓞 E) (𝓞 L) := IsGaloisGroup.of_isFractionRing _ _ _ E L
    obtain ⟨g,hg⟩ := Ideal.exists_smul_eq_of_isGaloisGroup r q.val s.val Gal(L/E)
    have hmem : g ∈ stabilizer Gal(L/E) q.val := by rw [fixed_top E he hu hσ];trivial
    exact Subtype.ext ((mem_stabilizer_iff.mp hmem).symm.trans hg)
  · rintro ⟨r,hr⟩
    obtain ⟨⟨⟨hm,_,q,hq,hqr,hτ⟩,hn⟩,_⟩ := r.property
    have h : r.val.under (𝓞 K) = p.val := congrArg Subtype.val hr
    have hqp : q.LiesOver p.val := by rw [← h]; exact Ideal.LiesOver.trans q r.val _
    exact ⟨⟨q,hq,hqp,(change_frob E τ hn).mp hτ⟩,Subtype.ext (Subtype.ext (q.over_def r.val).symm)⟩

end NumberField.NFChebotarev
