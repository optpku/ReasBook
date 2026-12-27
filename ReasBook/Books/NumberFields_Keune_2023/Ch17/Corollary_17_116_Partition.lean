/-
Copyright (c) 2026 Yankun Wang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yankun Wang
-/
module

public import NumberFields_Keune_2023.Ch17.Theorem_17_77
public import NumberFields_Keune_2023.Ch17.Definition_17_60
public import NumberFields_Keune_2023.Ch17.Corollary_17_116_Generator
public import NumberFields_Keune_2023.Ch12.Proposition_12_84_Upsilon
public import Mathlib.NumberTheory.NumberField.Ideal.Basic
public import Mathlib.FieldTheory.Finite.Basic
public import Mathlib.RingTheory.Multiplicity
public import Mathlib.Algebra.Ring.GeomSum
public import Mathlib.FieldTheory.Galois.Basic
public import Mathlib.RingTheory.Ideal.Norm.RelNorm

@[expose] public noncomputable section
open scoped NumberField nonZeroDivisors Pointwise
namespace NumberField.Different
open Module IntermediateField
universe u v
set_option backward.isDefEq.respectTransparency false

variable {K L : Type u} [Field K] [Field L] [NumberField K] [NumberField L]
    [Algebra K L] [FiniteDimensional K L] [IsGalois K L]

-- The conductor comparison restricts scalars along the tower.
set_option maxHeartbeats 850000 in
variable (K) in
lemma conductor_coherent {x c : 𝓞 L} (hc : ∀ y : 𝓞 L, c*y ∈ Algebra.adjoin ℤ {x}) :
    c ∈ conductor (𝓞 K) x := by
  rw [mem_conductor_iff]
  intro b
  exact Algebra.adjoin_le (S := (Algebra.adjoin (𝓞 K) {x}).restrictScalars ℤ)
    (Set.singleton_subset_iff.mpr (Algebra.self_mem_adjoin_singleton _ _)) (hc b)

set_option maxHeartbeats 850000 in
variable (K) in
open scoped Classical in
lemma generator_formula {x c : 𝓞 L} (hc : ∀ y : 𝓞 L, c*y ∈ Algebra.adjoin ℤ {x}) (hc0 : c ≠ 0) :
    ∃ δ : 𝓞 L, conductor (𝓞 K) x * differentIdeal (𝓞 K) (𝓞 L) = Ideal.span {δ} ∧
      (δ : L) = ∏ σ ∈ (Finset.univ : Finset Gal(L/K)).erase 1, ((x:L) - σ x) := by
  let T := IntermediateField.adjoin K {(x:L)}
  have mem (t : 𝓞 L) (ht : t ∈ Algebra.adjoin ℤ {x}) : (t:L) ∈ T := by
    induction ht using Algebra.adjoin_induction with
    | mem z hz =>
      obtain rfl := Set.mem_singleton_iff.mp hz
      exact IntermediateField.subset_adjoin K _ (Set.mem_singleton _)
    | algebraMap a => simpa using T.intCast_mem a
    | add z t _ _ hz ht => exact add_mem hz ht
    | mul z t _ _ hz ht => exact mul_mem hz ht
  have hcm := mem c (by simpa using hc 1)
  have hL (y : 𝓞 L) : (y:L) ∈ T := by
    have h := T.div_mem (mem _ (hc y)) hcm
    have h0 : (c:L) ≠ 0 := fun h => hc0 (Subtype.ext h)
    change ((c:L) * (y:L)) / (c:L) ∈ T at h
    rwa [mul_div_cancel_left₀ _ h0] at h
  have top : Algebra.adjoin K {(x:L)} = ⊤ := by
    rw [← IntermediateField.adjoin_toSubalgebra,eq_top_iff]
    intro z _
    obtain ⟨b,d,_,rfl⟩ := IsFractionRing.div_surjective (𝓞 L) z
    exact T.div_mem (hL b) (hL d)
  refine ⟨_,conductor_mul_differentIdeal (𝓞 K) K L x top,?_⟩
  exact (algebraMap_aeval_derivative_minpoly_eq_field (A:=𝓞 K) (F:=K) (E:=L) x).trans
    (NumberFieldText.Ch17.aeval_derivative_minpoly_eq_prod_automorphisms (F:=K) (x:L) top)

set_option maxHeartbeats 850000 in
open scoped Classical in
lemma product_fixed (H : Subgroup Gal(L/K)) (x : L) :
    (∏ σ ∈ (Finset.univ : Finset Gal(L/↥(fixedField H))).erase 1, (x - σ x)) =
      ∏ σ ∈ (Finset.univ.filter fun g : Gal(L/K) => g ∈ H).erase 1, (x - σ x) := by
  let M := fixedField H
  have he : M.fixingSubgroup = H := fixingSubgroup_fixedField H
  refine Finset.prod_bij (fun σ _ => σ.restrictScalars K) ?_ ?_ ?_ (fun _ _ => rfl)
  · intro σ hσ
    refine Finset.mem_erase.mpr ⟨fun h => (Finset.mem_erase.mp hσ).1 ?_,
      Finset.mem_filter.mpr ⟨Finset.mem_univ _,?_⟩⟩
    · exact AlgEquiv.ext fun y => DFunLike.congr_fun h y
    · exact he.le (M.fixingSubgroupEquiv.symm σ).property
  · intro σ hσ τ hτ e
    exact AlgEquiv.ext fun y => DFunLike.congr_fun e y
  · intro τ hτ
    obtain ⟨hne,h⟩ := Finset.mem_erase.mp hτ
    have ht : τ ∈ M.fixingSubgroup := by rw [he];exact (Finset.mem_filter.mp h).2
    refine ⟨M.fixingSubgroupEquiv ⟨τ,ht⟩,Finset.mem_erase.mpr
      ⟨fun e => hne ?_,Finset.mem_univ _⟩,rfl⟩
    exact AlgEquiv.ext fun y => DFunLike.congr_fun e y

variable {p : ℕ}
local notation "U" => subgroupsOfOrder Gal(L/K) p
local notation "OF[" H "]" => 𝓞 (fixedField H)
local notation "D[" R "," S "]" => differentIdeal (𝓞 R) (𝓞 S)

set_option maxHeartbeats 850000 in
open scoped Classical in
lemma factor_conductor (hp : p.Prime) (hexp : ∀ g : Gal(L/K), g ^ p = 1)
    {x c : 𝓞 L} (hc : ∀ y : 𝓞 L, c*y ∈ Algebra.adjoin ℤ {x}) (hc0 : c ≠ 0) :
    conductor (𝓞 K) x * D[K,L] =
      (∏ H ∈ U, conductor OF[H] x) * ∏ H ∈ U, D[↥(fixedField H),L] := by
  obtain ⟨δ,hδ,he⟩ := generator_formula K hc hc0
  choose d hd hd' using fun H : Subgroup Gal(L/K) => generator_formula (fixedField H) hc hc0
  rw [hδ,← Finset.prod_mul_distrib,Finset.prod_congr rfl (fun H _ => hd H),
    Ideal.prod_span_singleton]
  suffices δ = ∏ H ∈ U, d H by rw [this]
  apply Subtype.ext
  change (δ:L) = algebraMap (𝓞 L) L (∏ H ∈ U, d H)
  rw [he,map_prod]
  have h : ∀ g ∈ Finset.univ.erase (1:Gal(L/K)), Subgroup.zpowers g ∈ U :=
    fun g hg => (mem_subgroupsOfOrder _ _).mpr (card_zpowers_of_exponent_prime hp hexp (Finset.mem_erase.mp hg).1)
  rw [← Finset.prod_fiberwise_of_maps_to h]
  refine Finset.prod_congr rfl fun H hH => ?_
  rw [filter_zpowers_eq_erase_one hp hexp hH]
  exact ((hd' H).trans (product_fixed H (x:L))).symm

set_option maxHeartbeats 850000 in
lemma factor_different (hp : p.Prime) (hexp : ∀ g : Gal(L/K), g ^ p = 1) :
    D[K,L] = ∏ H ∈ U, D[↥(fixedField H),L] := by
  have local_eq (Q : Ideal (𝓞 L)) (hQ : Q.IsMaximal) :
      ∃ A B : Ideal (𝓞 L), ¬ A ≤ Q ∧ ¬ B ≤ Q ∧
        A * D[K,L] = B * ∏ H ∈ U, D[↥(fixedField H),L] := by
    obtain ⟨x,c,hc,h⟩ := local_generator Q
      (Ring.ne_bot_of_isMaximal_of_not_isField hQ (RingOfIntegers.not_isField L))
    refine ⟨_,_,fun ha => hc (ha (conductor_coherent K h)),?_,
      factor_conductor hp hexp h (fun e => hc (e.symm ▸ Q.zero_mem))⟩
    intro hh
    obtain ⟨H,_,hl⟩ := hQ.isPrime.prod_le.mp hh
    exact hc (hl (conductor_coherent (fixedField H) h))
  apply le_antisymm
  · intro z hz
    apply mem_of_local_multiples
    intro Q hQ
    obtain ⟨A,B,ha,_,he⟩ := local_eq Q hQ
    obtain ⟨a,ha,hq⟩ := SetLike.not_le_iff_exists.mp ha
    exact ⟨a,hq,Ideal.mul_le_left (I:=B) (he ▸ Ideal.mul_mem_mul ha hz)⟩
  · intro z hz
    apply mem_of_local_multiples
    intro Q hQ
    obtain ⟨A,B,_,hb,he⟩ := local_eq Q hQ
    obtain ⟨b,hb,hq⟩ := SetLike.not_le_iff_exists.mp hb
    exact ⟨b,hq,Ideal.mul_le_left (I:=A) (he.symm ▸ Ideal.mul_mem_mul hb hz)⟩

local notation "disc[" M "]" => Ideal.discriminant (𝓞 K) K M

set_option maxHeartbeats 850000 in
attribute [local instance] FractionRing.liftAlgebra in
lemma tower_factor (H : Subgroup Gal(L/K)) (hH : Nat.card H = p) :
    disc[L] = Ideal.relNorm (𝓞 K) D[↥(fixedField H),L] * disc[↥(fixedField H)] ^ p := by
  let F := fixedField H
  have hf : finrank (FractionRing (𝓞 F)) (FractionRing (𝓞 L)) = p := by
    rw [Algebra.IsAlgebraic.finrank_of_isFractionRing (𝓞 F) _ (𝓞 L),
      ← Algebra.IsAlgebraic.finrank_of_isFractionRing (𝓞 F) F (𝓞 L) L]
    exact (finrank_fixedField_eq_card H).trans hH
  rw [discriminant_eq_relNorm_differentIdeal (S:=𝓞 L),
    differentIdeal_eq_differentIdeal_mul_differentIdeal (𝓞 K) (𝓞 F) (𝓞 L),map_mul,
    ← Ideal.relNorm_relNorm (𝓞 K) (𝓞 F) (Ideal.map (algebraMap (𝓞 F) (𝓞 L)) _),
    Ideal.relNorm_algebraMap,hf,map_pow,discriminant_eq_relNorm_differentIdeal (S:=𝓞 F)]

set_option maxHeartbeats 850000 in
lemma product_discriminant (hp : p.Prime) (hcard : Nat.card Gal(L/K) = p ^ 2)
    (hexp : ∀ g : Gal(L/K), g ^ p = 1) :
    disc[L] = ∏ H ∈ U, disc[↥(fixedField H)] := by
  have h0 : disc[L] ≠ 0 := by
    rw [discriminant_eq_relNorm_differentIdeal (S:=𝓞 L)]
    exact mt Ideal.relNorm_eq_bot_iff.mp (different_nezero (𝓞 K) K L (𝓞 L))
  have h1 : (∏ H ∈ U, Ideal.relNorm (𝓞 K) D[↥(fixedField H),L]) = disc[L] := by
    rw [← map_prod,← factor_different hp hexp,
      discriminant_eq_relNorm_differentIdeal (S:=𝓞 L)]
  have h2 := Finset.prod_congr (s₁:=U) rfl
    (fun H h => tower_factor H ((mem_subgroupsOfOrder p H).mp h))
  rw [Finset.prod_const,card_subgroupsOfOrder hp hcard hexp,Finset.prod_mul_distrib,h1,
    Finset.prod_pow,pow_succ'] at h2
  exact (pow_left_inj hp.ne_zero).mp (mul_left_cancel₀ h0 h2)

end NumberField.Different
