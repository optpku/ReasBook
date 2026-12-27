/-
Copyright (c) 2026 Yankun Wang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yankun Wang
-/
module

public import NumberFields_Keune_2023.Ch14.Theorem_14_39_OpenNorm
public import NumberFields_Keune_2023.Ch12.Theorem_12_46
public import NumberFields_Keune_2023.Ch17.AdicCompletionLocalField
public import Mathlib.Algebra.Group.Shrink
public import Mathlib.LinearAlgebra.Countable
public import Mathlib.Topology.Baire.LocallyCompactRegular

@[expose] public noncomputable section
universe u v
open scoped NumberField Pointwise Topology WithZero
open IsDedekindDomain Filter TopologicalSpace
namespace NumberField.NFHasse
open Modulus
set_option backward.isDefEq.respectTransparency false

set_option maxHeartbeats 2200000 in
lemma local_index {E : Type u} {F : Type v} [Field E] [ValuativeRel E] [TopologicalSpace E]
    [IsNonarchimedeanLocalField E] [Field F] [Algebra F E] [FiniteDimensional F E]
    [IsGalois F E] [IsCyclic Gal(E/F)] :
    Nat.card (Fˣ ⧸ Algebra.normGroup F E) = Nat.card Gal(E/F) := by
  letI : CommGroup Gal(E/F) := IsCyclic.commGroup
  let G := Shrink.{0} Gal(E/F)
  let e : G ≃* Gal(E/F) := Shrink.mulEquiv
  letI : Fintype G := Fintype.ofEquiv _ e.symm.toEquiv
  letI : IsCyclic G := isCyclic_of_surjective e.symm e.symm.surjective
  letI : MulSemiringAction G E := MulSemiringAction.compHom E e.toMonoidHom
  letI : IsGaloisGroup G F E := IsGaloisGroup.of_mulEquiv e (fun _ _ => rfl)
  obtain ⟨σ,hσ⟩ := IsCyclic.exists_generator (α := G)
  exact (LocalField.card_units_quotient_norm_range (F := F) (E := E) σ hσ).trans
    (Nat.card_congr e.toEquiv)

variable {K L : Type u} [Field K] [Field L] [NumberField K] [NumberField L]
  [Algebra K L] [FiniteDimensional K L] [IsGalois K L] [IsCyclic Gal(L/K)]
  (p : HeightOneSpectrum (𝓞 K)) (q : HeightOneSpectrum (𝓞 L))

set_option maxHeartbeats 2200000 in
lemma adic_second_countable : SecondCountableTopology (p.adicCompletion K)ˣ := by
  letI := HeightOneSpectrum.completionRankOne (K := K) p
  letI := Valued.toNontriviallyNormedField (p.adicCompletion K) ℤᵐ⁰
  letI : Countable K := Finsupp.Countable.of_moduleFinite (R := ℚ)
  letI : SeparableSpace (p.adicCompletion K) := SeparableSpace.of_denseRange _ (p.denseRange_algebraMap K)
  letI := UniformSpace.secondCountable_of_separable (p.adicCompletion K)
  exact (IsOpenUnits.isOpenEmbedding_unitsVal (M := p.adicCompletion K)).isEmbedding.secondCountableTopology

lemma adic_compact : LocallyCompactSpace (p.adicCompletion K) := by
  letI : ValuativeRel (p.adicCompletion K) :=
    ValuativeRel.ofValuation (Valued.v : Valuation (p.adicCompletion K) ℤᵐ⁰)
  letI := Ramification.adicCompletion_isNonarchimedeanLocalField p
  infer_instance

variable [q.asIdeal.LiesOver p.asIdeal] [Algebra (p.adicCompletion K) (q.adicCompletion L)]
  [ContinuousSMul (p.adicCompletion K) (q.adicCompletion L)]
  [IsScalarTower K (p.adicCompletion K) (q.adicCompletion L)]

set_option maxHeartbeats 2200000 in
lemma local_norm_card :
    Nat.card ((p.adicCompletion K)ˣ ⧸ Algebra.normGroup (p.adicCompletion K) (q.adicCompletion L)) =
      Nat.card (MulAction.stabilizer Gal(L/K) q.asIdeal) := by
  letI := NFLocalRay.local_finite p q
  letI := HeightOneSpectrum.isGalois_adicCompletion_of_dense (K := K) (L := L) p q
  obtain ⟨e,_⟩ := HeightOneSpectrum.exists_galoisEquiv_decompositionGroup p q
  letI : IsCyclic Gal(q.adicCompletion L / p.adicCompletion K) :=
    isCyclic_of_surjective e.symm e.symm.surjective
  letI : ValuativeRel (q.adicCompletion L) :=
    ValuativeRel.ofValuation (Valued.v : Valuation (q.adicCompletion L) ℤᵐ⁰)
  letI := Ramification.adicCompletion_isNonarchimedeanLocalField q
  exact local_index.trans (Nat.card_congr e.toEquiv)

set_option maxHeartbeats 2200000 in
lemma finite_factor :
    ∃ n : ℕ, 1 ≤ n ∧ ∀ t ≥ n, ∀ hp : p.asIdeal ^ t ≠ ⊥,
      Nat.card ((ofIdeal _ hp).artinUnitQuotient L) =
        Nat.card (MulAction.stabilizer Gal(L/K) q.asIdeal) := by
  let F := p.adicCompletion K
  let E := q.adicCompletion L
  let f := Units.map (Algebra.norm F : E →* F)
  have hc : Nat.card (Fˣ ⧸ f.range) = Nat.card (MulAction.stabilizer Gal(L/K) q.asIdeal) :=
    local_norm_card p q
  letI : Finite (Fˣ ⧸ f.range) := Nat.finite_of_card_ne_zero (by rw [hc];exact Nat.card_pos.ne')
  letI := adic_compact p
  letI := adic_compact q
  letI := adic_second_countable q
  have hf : Continuous f := by
    apply IsOpenUnits.isOpenEmbedding_unitsVal.isEmbedding.continuous_iff.mpr
    exact (NFLocalRay.norm_continuous p q).comp Units.continuous_val
  obtain ⟨n,hn,ht⟩ := high_units p f.range (open_range f hf)
  refine ⟨n,hn,?_⟩
  intro t h hp
  have he : finiteLocalNormSubgroup p q t = f.range := sup_eq_left.mpr (ht t h)
  rw [← hc,← he]
  exact Nat.card_congr (Equiv.ofBijective _ (NFLocalRay.bijective p q t hp (hn.trans h)))

end NumberField.NFHasse
