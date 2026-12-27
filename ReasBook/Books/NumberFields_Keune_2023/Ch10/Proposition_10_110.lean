/-
Copyright (c) 2026 Yankun Wang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yankun Wang
-/
module

public import Mathlib.FieldTheory.IntermediateField.Adjoin.Defs
public import Mathlib.NumberTheory.NumberField.Completion.FinitePlace
public import Mathlib.Topology.Algebra.Module.FiniteDimension

@[expose] public section

open NumberField IsDedekindDomain

namespace NumberField.HeightOneSpectrum

section Compositum

variable {K L E F : Type*} [Field K] [Field L] [NontriviallyNormedField E] [CompleteSpace E]
    [Field F] [TopologicalSpace F] [IsTopologicalAddGroup F] [T2Space F]
    [Algebra K L] [Algebra K E] [Algebra K F] [Algebra L F] [Algebra E F]
    [IsScalarTower K L F] [IsScalarTower K E F]
    [ContinuousSMul E F] [FiniteDimensional K L]

private theorem image_basis_spans (hd : DenseRange (algebraMap L F)) :
    let b := Module.finBasis K L
    Submodule.span E (Set.range fun i => algebraMap L F (b i)) = ⊤ := by
  classical
  let b := Module.finBasis K L
  let V := Submodule.span E (Set.range fun i => algebraMap L F (b i))
  change V = ⊤
  haveI : Module.Finite E V := Module.Finite.span_of_finite _ (Set.finite_range _)
  refine eq_top_iff.mpr fun y _ => hd.induction_on y (V.closed_of_finiteDimensional) ?_
  intro x
  rw [← b.sum_repr x, map_sum]
  exact V.sum_mem fun i _ => by
    rw [← IsScalarTower.toAlgHom_apply K L F, map_smul, ← IsScalarTower.algebraMap_smul E]
    exact V.smul_mem _ (Submodule.subset_span ⟨i, rfl⟩)

include K in
/-- A completion spanned densely by a finite global extension is finite over its local base. -/
theorem finiteDimensional_of_dense_global_image (hd : DenseRange (algebraMap L F)) :
    FiniteDimensional E F := by
  let V := Submodule.span E (Set.range fun i => algebraMap L F (Module.finBasis K L i))
  have h : V = ⊤ := image_basis_spans (E := E) (K := K) hd
  haveI : Module.Finite E V := Module.Finite.span_of_finite _ (Set.finite_range _)
  exact Module.Finite.of_surjective V.subtype (fun x => ⟨⟨x, h ▸ Submodule.mem_top⟩, rfl⟩)

end Compositum

open WithZero

/-- A rank-one realisation of a discrete valuation suitable for finite-dimensional topology. -/
@[reducible] noncomputable def completionRankOne {R K : Type*} [CommRing R] [IsDedekindDomain R] [Field K]
    [Algebra R K] [IsFractionRing R K] (p : IsDedekindDomain.HeightOneSpectrum R) :
    (Valued.v : Valuation (p.adicCompletion K) ℤᵐ⁰).RankOne :=
  Valuation.IsRankOneDiscrete.rankOne _ (show 1 < (2 : NNReal) by norm_num)

private theorem adjoin_dense_local {R S : Type*} [CommRing R] [CommRing S]
    [IsDedekindDomain R] [IsDedekindDomain S] (K L : Type*) [Field K] [Field L]
    [Algebra R K] [IsFractionRing R K] [Algebra S L] [IsFractionRing S L]
    [Algebra K L] [FiniteDimensional K L] (𝔭 : HeightOneSpectrum R) (𝔮 : HeightOneSpectrum S)
    [Algebra (𝔭.adicCompletion K) (𝔮.adicCompletion L)]
    [ContinuousSMul (𝔭.adicCompletion K) (𝔮.adicCompletion L)]
    [IsScalarTower K (𝔭.adicCompletion K) (𝔮.adicCompletion L)] :
    IntermediateField.adjoin (𝔭.adicCompletion K) (Set.range (algebraMap L (𝔮.adicCompletion L))) = ⊤ := by
  letI := completionRankOne (K := K) 𝔭
  letI := Valued.toNontriviallyNormedField (𝔭.adicCompletion K) ℤᵐ⁰
  letI := finiteDimensional_of_dense_global_image (K := K) (E := 𝔭.adicCompletion K)
    (𝔮.denseRange_algebraMap L)
  let T := IntermediateField.adjoin (𝔭.adicCompletion K) (Set.range (algebraMap L (𝔮.adicCompletion L)))
  change T = ⊤
  refine eq_top_iff.mpr fun y _ => (𝔮.denseRange_algebraMap L).induction_on y
    T.toSubalgebra.toSubmodule.closed_of_finiteDimensional ?_
  exact fun x => IntermediateField.subset_adjoin _ _ ⟨x, rfl⟩

theorem adicCompletion_adjoin_global_eq_top
    (K L : Type*) [Field K] [Field L] [NumberField K] [NumberField L] [Algebra K L]
    (𝔭 : HeightOneSpectrum (𝓞 K)) (𝔮 : HeightOneSpectrum (𝓞 L))
    [𝔮.asIdeal.LiesOver 𝔭.asIdeal]
    [Algebra (𝔭.adicCompletion K) (𝔮.adicCompletion L)]
    [ContinuousSMul (𝔭.adicCompletion K) (𝔮.adicCompletion L)]
    [IsScalarTower K (𝔭.adicCompletion K) (𝔮.adicCompletion L)] :
    IntermediateField.adjoin (𝔭.adicCompletion K)
      (Set.range (algebraMap L (𝔮.adicCompletion L))) = ⊤ := by
  exact adjoin_dense_local K L 𝔭 𝔮

/-- The corresponding result over the fraction field of a general Dedekind domain. -/
theorem adicCompletion_adjoin_global_eq_top_dedekind
    {R S K L : Type*} [CommRing R] [CommRing S] [IsDedekindDomain R] [IsDedekindDomain S]
    [Field K] [Field L] [Algebra R S] [Algebra R K] [IsFractionRing R K]
    [Algebra S L] [IsFractionRing S L] [Algebra K L] [Algebra R L]
    [IsScalarTower R K L] [IsScalarTower R S L] [FiniteDimensional K L]
    [Algebra.IsSeparable K L] [IsIntegralClosure S R L]
    (𝔭 : HeightOneSpectrum R) (𝔮 : HeightOneSpectrum S)
    [𝔮.asIdeal.LiesOver 𝔭.asIdeal]
    [Algebra (𝔭.adicCompletion K) (𝔮.adicCompletion L)]
    [ContinuousSMul (𝔭.adicCompletion K) (𝔮.adicCompletion L)]
    [IsScalarTower K (𝔭.adicCompletion K) (𝔮.adicCompletion L)] :
    IntermediateField.adjoin (𝔭.adicCompletion K)
      (Set.range (algebraMap L (𝔮.adicCompletion L))) = ⊤ := by
  exact adjoin_dense_local K L 𝔭 𝔮

end NumberField.HeightOneSpectrum
