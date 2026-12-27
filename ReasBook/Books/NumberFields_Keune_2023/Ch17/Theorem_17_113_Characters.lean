/-
Copyright (c) 2026 Yankun Wang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yankun Wang
-/
module

public import NumberFields_Keune_2023.Ch17.Theorem_17_109
public import NumberFields_Keune_2023.Ch17.Notation_17_112_CharacterConductor
public import NumberFields_Keune_2023.Ch17.Exercise_17_122_Discriminant
public import Mathlib.GroupTheory.FiniteAbelian.Duality
public import Mathlib.RingTheory.RootsOfUnity.AlgebraicallyClosed
public import Mathlib.Analysis.Complex.Polynomial.Basic
public import Mathlib.RingTheory.DedekindDomain.Factorization
public import Mathlib.RingTheory.Ideal.Norm.RelNorm

@[expose] public noncomputable section
universe u v
open scoped IsMulCommutative BigOperators
open IntermediateField IsLocalRing Module UniqueFactorizationMonoid
namespace NumberField.Ramification.LocalFormula
set_option backward.isDefEq.respectTransparency false
local notation "v₀" => ValuativeRel.valuation
local notation "O[" K "]" => Valuation.valuationSubring (v₀ K)
local notation "P[" K "]" => maximalIdeal O[K]
local notation "U[" K "]" => unitFiltration O[K]
open NumberFieldText.Ch17 _root_.LocalField.NFArtin _root_.LocalField.NFArithmetic Restriction
variable (F E : Type u) [Field F] [Field E] [Algebra F E]
    [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
    [ValuativeRel E] [TopologicalSpace E] [IsNonarchimedeanLocalField E]
    [FiniteDimensional F E] [IsAbelianGalois F E]
local notation "W[" K "," L "]" => upperRamification (ramificationFiltration K L) (inverseHerbrandInt K L)

set_option maxHeartbeats 620000 in
lemma level_iff_norm (K : IntermediateField F E)
    (hd : ∃ j : ℤ, U[F] j ≤ Algebra.normGroup F K) (i : ℕ) :
    O[F].conductorLevel K ≤ i ↔ U[F] (i:ℤ) ≤ Algebra.normGroup F K := by
  have hu (n : ℕ) : U[F] (n:ℤ) = O[F].higherPrincipalUnitGroup n := by
    rw [unitFiltration_of_nonneg _ (Int.natCast_nonneg n),Int.toNat_natCast]
  have hn : (O[F].conductorSet K).Nonempty := by
    obtain ⟨j,hj⟩ := hd
    refine ⟨j.toNat,?_⟩
    change O[F].higherPrincipalUnitGroup j.toNat ≤ Algebra.normGroup F K
    rw [← hu]
    exact (unitFiltration_antitone _ (by omega)).trans hj

  constructor
  · intro hi
    apply le_trans (unitFiltration_antitone O[F] (Int.ofNat_le.mpr hi))
    rw [hu]
    exact Nat.sInf_mem hn
  intro h
  rw [hu] at h
  exact Nat.sInf_le (s:=O[F].conductorSet K) h

section
variable [CharZero F]

set_option maxHeartbeats 620000 in
lemma mem_fixed_norm (H : Subgroup Gal(E/F)) (a : Fˣ) :
    a ∈ Algebra.normGroup F (fixedField H) ↔ arithmetic F E a ∈ H := by
  let K := fixedField H
  letI : IsAbelianGalois F K := .of_algHom K.val
  rw [← arithmetic_ker F K,MonoidHom.mem_ker,← arithmetic_restrict K E K.val]
  constructor
  · intro h
    have he : arithmetic F E a ∈ K.fixingSubgroup := by
      rw [IntermediateField.mem_fixingSubgroup_iff]
      intro x hx
      have h' := restrictAlong_commutes K.val (arithmetic F E a) (⟨x,hx⟩ : K)
      rw [h] at h'
      exact h'.symm
    rwa [show K.fixingSubgroup = H from fixingSubgroup_fixedField H] at he
  intro h
  apply AlgEquiv.ext
  intro x
  apply K.val.injective
  refine (restrictAlong_commutes K.val (arithmetic F E a) x).trans ?_
  exact (IntermediateField.mem_fixingSubgroup_iff K _).mp
    (by rw [show K.fixingSubgroup = H from fixingSubgroup_fixedField H]; exact h) x x.property

set_option maxHeartbeats 620000 in
lemma conductor_bound (H : Subgroup Gal(E/F)) (i : ℕ) :
    O[F].conductorLevel (fixedField H) ≤ i ↔ W[F,E] (i:ℤ) ≤ H := by
  let K := fixedField H
  letI : (v₀ F).HasExtension (v₀ E) := automatic
  letI : IsAbelianGalois F K := .of_algHom K.val
  obtain ⟨v,t,hK,hF⟩ := _root_.LocalField.NFArtin.extend F K
  rw [← unitFiltrationImage_eq_upperRamification F E _ (inverse_int_rel F E) _
    (show -1 ≤ (i:ℤ) by omega)]
  rw [show (arithmeticArtin F E).unitFiltrationImage (i:ℤ) =
    (U[F] (i:ℤ)).map (arithmetic F E) from rfl, Subgroup.map_le_iff_le_comap]
  have he : H.comap (arithmetic F E) = Algebra.normGroup F K :=
    Subgroup.ext fun a => (mem_fixed_norm F E H a).symm
  rw [he]
  exact level_iff_norm F E K (NormChain.deep F K) i

end

set_option maxHeartbeats 620000 in
/-- Specialize the norm criterion to the cyclic quotient defined by a
character. We do not assume the existence of a compatible reciprocity map. -/
lemma character_bound (χ : Gal(E/F) →* ℂˣ) (i : ℕ) :
    O[F].conductorLevel (fixedField χ.ker) ≤ i ↔ W[F,E] (i:ℤ) ≤ χ.ker := by
  let K := fixedField χ.ker
  letI : (v₀ F).HasExtension (v₀ E) := automatic
  letI : IsAbelianGalois F K := .of_algHom K.val
  letI : IsCyclic Gal(K/F) := cyclic_quotient F E χ
  obtain ⟨v,t,hK,hF⟩ := _root_.LocalField.NFArtin.extend F K
  change O[F].conductorLevel K ≤ i ↔
    ramificationFiltration F E (inverseHerbrandInt F E (i:ℤ)) ≤ χ.ker
  rw [← real_level F E _ (inverse_int_rel F E) (i:ℤ) (by omega),
    upper_ker F E χ.ker,cyclic_trivial F K _ (by omega)]
  exact level_iff_norm F E K (cyclic_deep F K) i

set_option maxHeartbeats 620000 in
lemma conductor_count [IsDedekindDomain O[F]] (χ : Gal(E/F) →* ℂˣ) :
    (normalizedFactors (NumberField.LocalField.characterConductor (F:=F) (E:=E) χ)).count P[F] =
      O[F].conductorLevel (fixedField χ.ker) := by
  letI := field_dvr F
  have hirr : Irreducible P[F] :=
    (Ideal.prime_of_isPrime (IsDiscreteValuationRing.not_a_field O[F]) inferInstance).irreducible
  change (normalizedFactors (P[F] ^ O[F].conductorLevel (fixedField χ.ker))).count P[F] = _
  rw [hirr.normalizedFactors_pow, normalize_eq, Multiset.count_replicate_self]

set_option maxHeartbeats 620000 in
open scoped Classical in
lemma char_sum {G : Type u} [CommGroup G] [Finite G] [Fintype (G →* ℂˣ)]
    (H : Subgroup G) :
    (∑ χ : G →* ℂˣ, if H ≤ χ.ker then (0:ℝ) else 1) =
      Nat.card G * (1 - 1 / (Nat.card H:ℝ)) := by
  letI : NeZero (Monoid.exponent G : ℂ) :=
    ⟨Nat.cast_ne_zero.mpr Monoid.exponent_ne_zero_of_finite⟩
  let K := (MonoidHom.restrictHom H ℂˣ).ker
  have hm (χ : G →* ℂˣ) : χ ∈ K ↔ H ≤ χ.ker := by
    change χ.restrict H = 1 ↔ _
    rw [MonoidHom.restrict_eq_one_iff]
    exact ⟨fun h x hx => h x hx,fun h _ hx => h hx⟩
  have hc : Nat.card K = H.index := CommGroup.card_restrictHom_ker ℂ H
  have hr : Nat.card (G →* ℂˣ) = Nat.card G :=
    CommGroup.card_monoidHom_of_hasEnoughRootsOfUnity G ℂ
  have he (χ : G →* ℂˣ) :
      (if H ≤ χ.ker then (0:ℝ) else 1) = 1 - (if χ ∈ K then (1:ℝ) else 0) := by
    simp only [hm]
    split <;> simp
  simp_rw [he]
  rw [Finset.sum_sub_distrib,Finset.sum_boole,Finset.sum_const,Finset.card_univ,
    nsmul_eq_mul,mul_one,← Fintype.card_subtype,← Nat.card_eq_fintype_card,← Nat.card_eq_fintype_card]
  change (Nat.card (G →* ℂˣ):ℝ) - Nat.card K = _
  rw [hr,hc,mul_sub,mul_one,mul_one_div]
  have hp : (Nat.card H:ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Nat.card_pos.ne'
  exact congrArg ((Nat.card G:ℝ) - ·) ((eq_div_iff hp).mpr (by exact_mod_cast H.index_mul_card))

set_option maxHeartbeats 620000 in
open scoped Classical in
lemma level_sum (χ : Gal(E/F) →* ℂˣ) :
    HasSum (fun i : ℕ => if W[F,E] (i:ℤ) ≤ χ.ker then (0:ℝ) else 1)
      (O[F].conductorLevel (fixedField χ.ker) : ℝ) := by
  let n := O[F].conductorLevel (fixedField χ.ker)
  have hsum : (∑ i ∈ Finset.range n, if W[F,E] (i:ℤ) ≤ χ.ker then (0:ℝ) else 1) = (n:ℝ) := by
    refine (Finset.sum_congr rfl (g:=fun _ => (1:ℝ)) ?_).trans (by simp)
    intro i hi
    rw [if_neg (fun h => (Finset.mem_range.mp hi).not_ge ((character_bound F E χ i).mpr h))]
  refine hsum ▸ hasSum_sum_of_ne_finset_zero (s:=Finset.range n) ?_
  exact fun i hi => if_pos ((character_bound F E χ i).mp
    (le_of_not_gt (mt Finset.mem_range.mpr hi)))

set_option maxHeartbeats 620000 in
open scoped Classical in
lemma sum_conductors [(v₀ F).HasExtension (v₀ E)]
    [IsDedekindDomain O[F]] [IsDedekindDomain O[E]] [Fintype (Gal(E/F) →* ℂˣ)] :
    (∑ χ : Gal(E/F) →* ℂˣ,
      (normalizedFactors (NumberField.LocalField.characterConductor (F:=F) (E:=E) χ)).count P[F]) =
      finrank (ResidueField O[F]) (ResidueField O[E]) * differentExponent F E := by
  let g := fun (χ : Gal(E/F) →* ℂˣ) (i : ℕ) =>
    if W[F,E] (i:ℤ) ≤ χ.ker then (0:ℝ) else 1
  have hd := local_different_exponent_eq_upper_ramification_sum F E _ (inverse_int_rel F E)
    (hasseArf_inverseHerbrandHasBreak (F:=F) (E:=E))
  have h (χ : Gal(E/F) →* ℂˣ) : HasSum (g χ) (O[F].conductorLevel (fixedField χ.ker) : ℝ) :=
    level_sum F E χ
  apply Nat.cast_injective (R:=ℝ)
  rw [Nat.cast_sum,Nat.cast_mul]
  simp_rw [conductor_count F E,← (h _).tsum_eq]
  rw [← Summable.tsum_finsetSum (f:=g) (fun i _ => (h i).summable)]
  simp_rw [g,char_sum]
  rw [tsum_mul_left,IsGalois.card_aut_eq_finrank,← NormSteps.ef F E,Nat.cast_mul, mul_comm
    (Nat.card (ramificationFiltration F E 0):ℝ),mul_assoc,hd]

end NumberField.Ramification.LocalFormula
