/-
Copyright (c) 2026 Yankun Wang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yankun Wang
-/
module

public import NumberFields_Keune_2023.Ch15.Proposition_15_77_TowerMaps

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
open scoped Classical in
lemma upper (p : HeightOneSpectrum (𝓞 K)) (d : ℕ) :
    ∀ {M : Type u} [Field M] [NumberField M] [Algebra K M] [FiniteDimensional K M]
      [IsAbelianGalois K M], finrank K M < d → ∀ (q : HeightOneSpectrum (𝓞 M))
      [q.asIdeal.LiesOver p.asIdeal] [Algebra (p.adicCompletion K) (q.adicCompletion M)]
      [ContinuousSMul (p.adicCompletion K) (q.adicCompletion M)]
      [IsScalarTower K (p.adicCompletion K) (q.adicCompletion M)],
    (Algebra.normGroup (p.adicCompletion K) (q.adicCompletion M)).index ∣
      finrank (p.adicCompletion K) (q.adicCompletion M) := by
  induction d with
  | zero => intro M _ _ _ _ _ h; omega
  | succ d ih =>
    intro M _ _ _ _ _ h q _ _ _ _
    by_cases hc : IsCyclic Gal(M/K)
    · exact dvd_of_eq ((local_norm_card p q).trans (rank_card p q).symm)
    obtain ⟨E,hE,he⟩ := cyclic_step hc
    let r : HeightOneSpectrum (𝓞 E) := ⟨q.asIdeal.under (𝓞 E), Ideal.comap_isPrime _ _,
      Ideal.IsIntegral.comap_ne_bot (𝓞 E) q.ne_bot⟩
    letI : q.asIdeal.LiesOver r.asIdeal := ⟨rfl⟩
    letI : r.asIdeal.LiesOver p.asIdeal := Ideal.LiesOver.tower_bot q.asIdeal r.asIdeal p.asIdeal
    obtain ⟨a,ha,ha'⟩ := HeightOneSpectrum.exists_adicCompletion_algebra (K := K) (L := E) p r
    obtain ⟨b,hb,hb'⟩ := HeightOneSpectrum.exists_adicCompletion_algebra (K := E) (L := M) r q
    letI := adic_tower E p r q
    letI := local_finite p r
    letI := local_finite r q
    apply tower (p.adicCompletion K) (r.adicCompletion E) (q.adicCompletion M)
    · exact ih (M := E) (by omega) r
    · exact dvd_of_eq ((local_norm_card r q).trans (rank_card r q).symm)

end NumberField.NFIndex
