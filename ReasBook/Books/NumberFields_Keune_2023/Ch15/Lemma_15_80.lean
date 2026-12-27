/-
Copyright (c) 2026 Yankun Wang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yankun Wang
-/
module

public import NumberFields_Keune_2023.Ch15.Lemma_15_80_UnitIndex
public import NumberFields_Keune_2023.Ch15.Proposition_15_77
public import NumberFields_Keune_2023.Ch16.Notation_16_21
public import Mathlib.RingTheory.Unramified.Locus

/-! # Lemma 15.50 · Keune, *Number Fields* -/

@[expose] public section

open scoped NumberField
open IsDedekindDomain

universe u

namespace NumberField

/-- The finite prime p is unramified exactly when all units of its
completed integer ring are norms from the completed extension. -/
theorem isUnramifiedIn_iff_completionUnits_le_normGroup
    {K L : Type u} [Field K] [Field L] [NumberField K] [NumberField L]
    [Algebra K L] [FiniteDimensional K L] [IsAbelianGalois K L]
    (p : HeightOneSpectrum (𝓞 K)) (q : HeightOneSpectrum (𝓞 L))
    [q.asIdeal.LiesOver p.asIdeal]
    [Algebra (p.adicCompletion K) (q.adicCompletion L)]
    [ContinuousSMul (p.adicCompletion K) (q.adicCompletion L)]
    [IsScalarTower K (p.adicCompletion K) (q.adicCompletion L)]
    [FiniteDimensional (p.adicCompletion K) (q.adicCompletion L)] :
    Algebra.IsUnramifiedIn (𝓞 L) p.asIdeal ↔
      (p.adicCompletionIntegers K).units ≤ Algebra.normGroup (p.adicCompletion K) (q.adicCompletion L) := by
  letI := q.isMaximal
  let H := Algebra.normGroup (p.adicCompletion K) (q.adicCompletion L)
  let U := (p.adicCompletionIntegers K).units
  obtain ⟨θ,hθ⟩ := NFIndex.exists_symbol L p
  have hH : H.index = q.asIdeal.ramificationIdx (𝓞 K) * q.asIdeal.inertiaDeg (𝓞 K) := by
    unfold H
    rw [← ker_of_isFiniteArtinAt (𝔮 := q) θ hθ,NFIndex.index_ker p q θ hθ,
      NFIndex.rank_card p q,NFSplit.degree_at]
  have he := Subgroup.relIndex_mul_index (show H ≤ H ⊔ U from le_sup_left)
  rw [hH,show (H ⊔ U).index = q.asIdeal.inertiaDeg (𝓞 K) from NFUnram.units_index p q] at he
  letI : Module.Finite (𝓞 K) (𝓞 L) := IsIntegralClosure.finite (𝓞 K) K L (𝓞 L)
  have hi := Nat.eq_of_mul_eq_mul_right (q.asIdeal.inertiaDeg_pos (𝓞 K)) he
  rw [NFUnram.ram_iff p q,← hi,Subgroup.relIndex_eq_one,sup_le_iff]
  exact and_iff_right le_rfl

end NumberField
