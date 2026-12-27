/-
Copyright (c) 2026 Yankun Wang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yankun Wang
-/
module

public import NumberFields_Keune_2023.Ch17.CompletionIntegerBasics
public import NumberFields_Keune_2023.Ch10.Theorem_10_112
public import NumberFields_Keune_2023.Ch17.Corollary_17_78_RamificationGroup
public import NumberFields_Keune_2023.Ch17.Lemma_17_107_Herbrand
public import Mathlib.RingTheory.Ideal.Pointwise

@[expose] public section

noncomputable section

open IsDedekindDomain Filter
open scoped WithZero NumberField Pointwise Topology

universe u

namespace NumberField.Ramification

variable {K L : Type u} [Field K] [Field L] [NumberField K] [NumberField L] [Algebra K L]
  [IsGalois K L]
variable {p : HeightOneSpectrum (𝓞 K)} {q : HeightOneSpectrum (𝓞 L)}
variable [Algebra (p.adicCompletion K) (q.adicCompletion L)]

structure LocalRamificationData (p : HeightOneSpectrum (𝓞 K)) (q : HeightOneSpectrum (𝓞 L))
    [Algebra (p.adicCompletion K) (q.adicCompletion L)] [ValuativeRel (q.adicCompletion L)] where
  /-- Restriction from the Galois group of the completions to the global decomposition group. -/
  restrict : Gal(q.adicCompletion L / p.adicCompletion K) ≃*
    MulAction.stabilizer Gal(L/K) q.asIdeal
  /-- The restriction commutes with the embedding of `L` in its completion. -/
  commutes : ∀ σ x, algebraMap L (q.adicCompletion L) ((restrict σ : Gal(L/K)) x) =
    σ (algebraMap L (q.adicCompletion L) x)
  /-- Local automorphisms preserve limits in the completion topology. -/
  continuous : ∀ σ : Gal(q.adicCompletion L / p.adicCompletion K), Continuous σ
  /-- The relation used in the filtration belongs to the given prime-adic valuation. -/
  compatible : (Valued.v : Valuation (q.adicCompletion L) ℤᵐ⁰).Compatible

/-- The restriction isomorphism supplied by the decomposition-group theorem. -/
def LocalRamificationData.ofCompletion [q.asIdeal.LiesOver p.asIdeal]
    [ValuativeRel (q.adicCompletion L)] [(Valued.v : Valuation (q.adicCompletion L) ℤᵐ⁰).Compatible]
    [ContinuousSMul (p.adicCompletion K) (q.adicCompletion L)]
    [IsScalarTower K (p.adicCompletion K) (q.adicCompletion L)] :
    LocalRamificationData p q :=
  let h := NumberField.HeightOneSpectrum.exists_galoisEquiv_decompositionGroup p q
  ⟨Classical.choose h, Classical.choose_spec h,
    fun σ ↦ NumberField.HeightOneSpectrum.continuous_adicCompletion_algEquiv (K := K) (L := L) p q σ,
    inferInstance⟩

private theorem adicClosedBall (γ : ℤᵐ⁰) (hγ : 0 < γ) :
    IsClosed {x : q.adicCompletion L | Valued.v x ≤ γ} := by
  let E := q.adicCompletion L
  obtain ⟨r, hr⟩ := q.valuedAdicCompletion_surjective L γ
  have h : {x : E | Valued.v x ≤ γ} = (fun x : E ↦ x / r) ⁻¹' (q.adicCompletionIntegers L : Set E) := by
    ext x
    change Valued.v x ≤ γ ↔ Valued.v (x / r) ≤ 1
    rw [map_div₀, hr, div_le_one₀ hγ]
  rw [h]
  exact (Valued.isClosed_valuationSubring E).preimage (continuous_id.div_const r)

section Comparison

variable [ValuativeRel (q.adicCompletion L)]

/-- Compare the image of the local inertia group at level `i` with the global inertia group.
The integral congruence cuts out a closed set, so it suffices to test it on global integers. -/
theorem localRamificationGroup_map [q.asIdeal.LiesOver p.asIdeal]
    (d : LocalRamificationData p q) (i : ℕ) :
    (ramificationFiltration (p.adicCompletion K) (q.adicCompletion L) (i : ℤ)).map
      ((MulAction.stabilizer Gal(L/K) q.asIdeal).subtype.comp d.restrict.toMonoidHom) =
        primeRamificationGroupAt (K := K) q.asIdeal (i : ℤ) := by
  letI := d.compatible
  let F := p.adicCompletion K
  let E := q.adicCompletion L
  let O := q.adicCompletionIntegers L
  let f := algebraMap (𝓞 L) E
  let n := ((i : ℤ) + 1).toNat
  have hO : (ValuativeRel.valuation E).valuationSubring = O :=
    (Valuation.isEquiv_iff_valuationSubring _ _).mp
      (ValuativeRel.isEquiv _ (Valued.v : Valuation E ℤᵐ⁰))
  have hf (σ : Gal(E/F)) (a : 𝓞 L) : f ((d.restrict σ : Gal(L/K)) • a) = σ (f a) := by
    dsimp only [f]
    rw [IsScalarTower.algebraMap_apply (𝓞 L) L E, IsScalarTower.algebraMap_apply (𝓞 L) L E]
    exact d.commutes σ (a : L)
  have hstable (σ : Gal(E/F)) : ∀ x ∈ O, σ x ∈ O := by
    intro x hx
    change x ∈ (O : Set E) at hx
    rw [adicCompletionIntegers_eq_closure_globalIntegers q] at hx
    have hclosed : IsClosed (σ ⁻¹' (O : Set E)) :=
      (Valued.isClosed_valuationSubring E).preimage (d.continuous σ)
    apply closure_minimal _ hclosed hx
    rintro _ ⟨a, rfl⟩
    change σ (f a) ∈ O
    rw [← hf]
    exact q.coe_mem_adicCompletionIntegers _
  have hdecomp (σ : Gal(E/F)) : σ ∈ O.decompositionSubgroup F := by
    apply SetLike.ext
    intro x
    rw [ValuationSubring.mem_pointwise_smul_iff_inv_smul_mem]
    exact ⟨fun h ↦ by simpa using hstable σ (σ⁻¹ • x) h, fun h ↦ hstable σ⁻¹ x h⟩
  have hglobal (σ : Gal(E/F)) (a : 𝓞 L) :
      Valued.v (σ (f a) - f a) ≤ WithZero.exp (-(n : ℤ)) ↔
        (d.restrict σ : Gal(L/K)) • a - a ∈ q.asIdeal ^ n := by
    rw [← hf, ← map_sub f, completionIntegerValuation, q.intValuation_le_pow_iff_mem]
  let G (A : ValuationSubring E) : Subgroup Gal(E/F) :=
    ((IsLocalRing.maximalIdeal A ^ n).inertia (A.decompositionSubgroup F)).map
      (A.decompositionSubgroup F).subtype
  change (G (ValuativeRel.valuation E).valuationSubring).map _ = _
  rw [hO]
  ext g
  constructor
  · rintro ⟨σ, ⟨s, hs, rfl⟩, rfl⟩
    intro a
    apply (hglobal s.1 a).mp
    let t : O := ⟨f a, q.coe_mem_adicCompletionIntegers a⟩
    have h := (mem_completionMaximalIdeal_pow_iff q n _).mp (hs t)
    change Valued.v (s.1 (t : E) - (t : E)) ≤ _ at h
    exact h
  · intro hg
    have hg' : g ∈ q.asIdeal.inertia Gal(L/K) :=
      fun a ↦ Ideal.pow_le_self (by dsimp [n]; omega : n ≠ 0) (hg a)
    let t : MulAction.stabilizer Gal(L/K) q.asIdeal :=
      ⟨g, Ideal.inertia_le_stabilizer q.asIdeal hg'⟩
    let σ := d.restrict.symm t
    have hres : (d.restrict σ : Gal(L/K)) = g := congrArg Subtype.val (d.restrict.apply_symm_apply t)
    refine ⟨σ, ⟨⟨σ, hdecomp σ⟩, ?_, rfl⟩, hres⟩
    intro x
    apply (mem_completionMaximalIdeal_pow_iff q n _).mpr
    change Valued.v (σ (x : E) - (x : E)) ≤ _
    have hclosed : IsClosed {y : E | Valued.v (σ y - y) ≤ WithZero.exp (-(n : ℤ))} :=
      (adicClosedBall (q := q) _ WithZero.exp_pos).preimage ((d.continuous σ).sub continuous_id)
    have hx : (x : E) ∈ (O : Set E) := x.property
    rw [adicCompletionIntegers_eq_closure_globalIntegers q] at hx
    apply closure_minimal _ hclosed hx
    rintro _ ⟨a, rfl⟩
    apply (hglobal σ a).mpr
    rw [hres]
    exact hg a

/-- The restriction induces the isomorphism of lower ramification groups. -/
def completionRamificationGroup_isomorphism [q.asIdeal.LiesOver p.asIdeal]
    (d : LocalRamificationData p q) (i : ℕ) :
    ramificationFiltration (p.adicCompletion K) (q.adicCompletion L) (i : ℤ) ≃*
      primeRamificationGroupAt (K := K) q.asIdeal (i : ℤ) :=
  (Subgroup.equivMapOfInjective _
    ((MulAction.stabilizer Gal(L/K) q.asIdeal).subtype.comp d.restrict.toMonoidHom)
    (Subtype.val_injective.comp d.restrict.injective)).trans
      (MulEquiv.subgroupCongr (localRamificationGroup_map d i))

/-- The local and global lower ramification groups have the same order. -/
theorem card_ramificationGroup_eq [q.asIdeal.LiesOver p.asIdeal]
    (d : LocalRamificationData p q) (i : ℕ) :
    Nat.card (ramificationFiltration (p.adicCompletion K) (q.adicCompletion L) (i : ℤ)) =
      Nat.card (primeRamificationGroupAt (K := K) q.asIdeal (i : ℤ)) :=
  Nat.card_congr (completionRamificationGroup_isomorphism d i).toEquiv

end Comparison

def canonicalCompletionRamificationGroupEquiv [q.asIdeal.LiesOver p.asIdeal]
    [ContinuousSMul (p.adicCompletion K) (q.adicCompletion L)]
    [IsScalarTower K (p.adicCompletion K) (q.adicCompletion L)] (i : ℕ) :
    letI := ValuativeRel.ofValuation (Valued.v : Valuation (q.adicCompletion L) ℤᵐ⁰)
    ramificationFiltration (p.adicCompletion K) (q.adicCompletion L) (i : ℤ) ≃*
      primeRamificationGroupAt (K := K) q.asIdeal (i : ℤ) := by
  let V : Valuation (q.adicCompletion L) ℤᵐ⁰ := Valued.v
  letI := ValuativeRel.ofValuation V
  letI := Valuation.Compatible.ofValuation V
  exact completionRamificationGroup_isomorphism
    (LocalRamificationData.ofCompletion (p := p) (q := q)) i

end NumberField.Ramification
