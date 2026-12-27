/-
Copyright (c) 2026 Yankun Wang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yankun Wang
-/
module

public import NumberFields_Keune_2023.Ch15.Proposition_15_76
public import NumberFields_Keune_2023.Ch14.Theorem_14_39_LocalIndex

@[expose] public noncomputable section
universe u
open scoped NumberField nonZeroDivisors IsMulCommutative Pointwise
open IsDedekindDomain Filter Topology Module
namespace NumberField.NFIndex
set_option backward.isDefEq.respectTransparency false
variable {K L : Type u} [Field K] [NumberField K] [Field L] [NumberField L] [Algebra K L]

open scoped WithZero
open Modulus Modulus.NFLocalRay NFImage NFChange NFHasse NFReciprocity NFLocal NFExist MulAction _root_.IntermediateField
variable [FiniteDimensional K L]

set_option maxHeartbeats 1800000 in
lemma tower (F E M : Type u) [Field F] [Field E] [Field M]
    [Algebra F E] [Algebra E M] [Algebra F M] [IsScalarTower F E M]
    [FiniteDimensional F E] [FiniteDimensional E M]
    (hE : (Algebra.normGroup F E).index ∣ finrank F E)
    (hM : (Algebra.normGroup E M).index ∣ finrank E M) :
    (Algebra.normGroup F M).index ∣ finrank F M := by
  let g := Units.map (Algebra.norm F : E →* F)
  let f := Units.map (Algebra.norm E : M →* E)
  have he : Algebra.normGroup F M = f.range.map g := by
    rw [← MonoidHom.range_comp]
    have hc : g.comp f = Units.map (Algebra.norm F : M →* F) := by
      ext x
      exact Algebra.norm_norm (R := F) (S := E) (a := (x : M))
    rw [hc]
    rfl
  rw [he,Subgroup.index_map,← finrank_mul_finrank F E M,Nat.mul_comm (finrank F E)]
  exact mul_dvd_mul ((Subgroup.index_dvd_of_le le_sup_left).trans hM) hE

variable [IsAbelianGalois K L] (p : HeightOneSpectrum (𝓞 K)) (q : HeightOneSpectrum (𝓞 L))
  [q.asIdeal.LiesOver p.asIdeal] [Algebra (p.adicCompletion K) (q.adicCompletion L)]
  [ContinuousSMul (p.adicCompletion K) (q.adicCompletion L)]
  [IsScalarTower K (p.adicCompletion K) (q.adicCompletion L)]

lemma rank_card :
    finrank (p.adicCompletion K) (q.adicCompletion L) =
      Nat.card (stabilizer Gal(L/K) q.asIdeal) := by
  letI := local_finite p q
  letI := HeightOneSpectrum.isGalois_adicCompletion_of_dense (K := K) (L := L) p q
  obtain ⟨e,_⟩ := HeightOneSpectrum.exists_galoisEquiv_decompositionGroup p q
  exact (IsGalois.card_aut_eq_finrank _ _).symm.trans (Nat.card_congr e.toEquiv)

end NumberField.NFIndex
