/-
Copyright (c) 2026 Yankun Wang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yankun Wang
-/
module

public import NumberFields_Keune_2023.Ch15.Proposition_15_77_LocalUpper
public import NumberFields_Keune_2023.Ch15.Proposition_15_77_Range
public import NumberFields_Keune_2023.Ch15.Theorem_15_78_Norm
public import Mathlib.GroupTheory.Index

/-! # Proposition 15.47 · Keune, *Number Fields* -/

@[expose] public section

open IsDedekindDomain
open scoped NumberField

namespace NumberField

universe u

/-- The index of the local norm group is the degree of the abelian extension
of the completions at the two primes. The local algebra structure is the
continuous extension of the given embedding of number fields. -/
theorem localNormSubgroup_index_eq_finrank
    {K L : Type u} [Field K] [Field L] [NumberField K] [NumberField L]
    [Algebra K L] [FiniteDimensional K L] [IsAbelianGalois K L]
    (p : HeightOneSpectrum (𝓞 K)) (q : completionPrimesAbove K L p)
    [Algebra (p.adicCompletion K) ((q : HeightOneSpectrum (𝓞 L)).adicCompletion L)]
    [ContinuousSMul (p.adicCompletion K) (q.val.adicCompletion L)]
    [IsScalarTower K (p.adicCompletion K) (q.val.adicCompletion L)]
    [FiniteDimensional (p.adicCompletion K) ((q : HeightOneSpectrum (𝓞 L)).adicCompletion L)]
    [IsAbelianGalois (p.adicCompletion K) ((q : HeightOneSpectrum (𝓞 L)).adicCompletion L)] :
    (localNormSubgroup (L := L) p q).index =
      Module.finrank (p.adicCompletion K) ((q : HeightOneSpectrum (𝓞 L)).adicCompletion L) := by
  letI : q.val.asIdeal.LiesOver p.asIdeal := q.property.2
  change (Algebra.normGroup (p.adicCompletion K) (q.val.adicCompletion L)).index = _
  obtain ⟨θ,hθ⟩ := NFIndex.exists_symbol L p
  apply Nat.dvd_antisymm
  · exact NFIndex.upper p _ (Nat.lt_succ_self (Module.finrank K L)) q.val
  · rw [← NFIndex.index_ker p q.val θ hθ]
    exact Subgroup.index_dvd_of_le (NFIndex.norm_kernel p q.val θ hθ)

end NumberField
