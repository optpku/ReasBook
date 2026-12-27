/-
Copyright (c) 2026 Yankun Wang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yankun Wang
-/
module

public import NumberFields_Keune_2023.Ch15.Proposition_15_76_DeletePrime
public import NumberFields_Keune_2023.Ch15.Proposition_15_76_ApproxNorm

@[expose] public noncomputable section
universe u
open scoped NumberField nonZeroDivisors IsMulCommutative Pointwise
open IsDedekindDomain Filter Topology Module
namespace NumberField.NFLocal
set_option backward.isDefEq.respectTransparency false
variable {K L : Type u} [Field K] [NumberField K] [Field L] [NumberField L] [Algebra K L]

open scoped WithZero
open Modulus Modulus.NFLocalRay NFImage NFChange NFHasse NFReciprocity
variable [FiniteDimensional K L]

set_option maxHeartbeats 1800000 in
/-- Compatibility for a square of embeddings. No identification of the
ambient field with a particular model of the compositum is needed. -/
lemma square {F M : Type u} [Field F] [Field M] [NumberField F] [NumberField M]
    [Algebra K F] [Algebra K M] [Algebra F M] [Algebra L M]
    [IsScalarTower K F M] [IsScalarTower K L M] [FiniteDimensional K F] [FiniteDimensional F M]
    [IsAbelianGalois K L] [IsAbelianGalois F M]
    (p : HeightOneSpectrum (𝓞 K)) (r : HeightOneSpectrum (𝓞 F))
    [r.asIdeal.LiesOver p.asIdeal]
    [Algebra (p.adicCompletion K) (r.adicCompletion F)]
    [ContinuousSMul (p.adicCompletion K) (r.adicCompletion F)]
    [IsScalarTower K (p.adicCompletion K) (r.adicCompletion F)]
    (θ : (p.adicCompletion K)ˣ →* Gal(L/K)) (θF : (r.adicCompletion F)ˣ →* Gal(M/F))
    (hθ : IsFiniteArtinAt p θ) (hθF : IsFiniteArtinAt r θF) (a : (r.adicCompletion F)ˣ) :
    AlgEquiv.restrictNormalHom L ((θF a).restrictScalars K) =
        θ (Units.map (Algebra.norm (p.adicCompletion K)) a) := by
  obtain ⟨n,P,φ,hn,hp,h⟩ := hθ
  obtain ⟨n',Q,ψ,hn',hr,h'⟩ := hθF
  obtain ⟨w,hw⟩ := lift_artin (F := F) (M := M) n hn.1.1
  obtain ⟨d,hd,hd'⟩ := avoid (w ⊔ n.induce F) r
  let m := d ⊔ (Q.fullCofactor ⊔ P.fullCofactor.induce F)
  have hm : ¬ r.asIdeal ∣ m.finitePart := by
    unfold m
    rw [← finiteExponent_pos_iff_dvd,finiteExponent_sup_eq,finiteExponent_sup_eq,lt_max_iff,lt_max_iff]
    rintro (H|H|H)
    · exact hd ((finiteExponent_pos_iff_dvd _ _).mp H)
    · exact Q.not_dvd_cofactor ((finiteExponent_pos_iff_dvd Q.fullCofactor r).mp H)
    · apply P.not_dvd_cofactor
      rw [Ideal.dvd_iff_le,(show r.asIdeal.LiesOver p.asIdeal from inferInstance).over]
      exact Ideal.map_le_iff_le_comap.mp (Ideal.dvd_iff_le.mp ((finiteExponent_pos_iff_dvd _ _).mp H))
  obtain ⟨b,hb,hrb,hpb⟩ := approximate_pair p r m hm a Q.t P.t
  unfold m at hb
  rw [oneMod_sup_eq_inf,oneMod_sup_eq_inf] at hb
  let c := Units.map (Algebra.norm K) b
  have hc : c ∈ P.fullCofactor.oneModSubgroup :=
    ⟨normUnit_congruence_core _ hb.2.2.1,normUnit_realPos_core _ hb.2.2.2⟩
  let J := r.normalizedPrincipalIdeal F b
  have hJ : J ∈ (w ⊔ n.induce F).coprimeSubgroup := hd' b hb.1
  have hj : J ∈ w.coprimeSubgroup := coprimeSubgroup_le
    ((le_iff_dvd _ _).mp (show w ≤ w ⊔ n.induce F from le_sup_left)) hJ
  have hj' : J ∈ (n.induce F).coprimeSubgroup := coprimeSubgroup_le
    ((le_iff_dvd _ _).mp (show n.induce F ≤ w ⊔ n.induce F from le_sup_right)) hJ
  have e := (hw J hj).2
  have he : relNorm K F J = p.normalizedPrincipalIdeal K c := norm_delete P r b hj'
  rw [he] at e
  have hr' := close_in_kernel r Q.ht hr a (Units.map (algebraMap F (r.adicCompletion F)).toMonoidHom b) hrb
  have hp' := close_in_kernel p P.ht hp (Units.map (Algebra.norm (p.adicCompletion K)) a)
    (Units.map (algebraMap K (p.adicCompletion K)).toMonoidHom c) hpb
  have e1 := (h' ⟨b,hb.2.1⟩).trans (shifted Q ψ hn' _)
  have e2 := (h ⟨c,hc⟩).trans (shifted P φ hn _)
  let g : Gal(M/F) →* Gal(L/K) := (AlgEquiv.restrictNormalHom L).comp (AlgEquiv.restrictScalarsHom K)
  change g (θF a) = _
  have e3 : θF a = (full F M J)⁻¹ := hr'.symm.trans e1
  have e4 : θ (Units.map (Algebra.norm (p.adicCompletion K)) a) =
      (full K L (p.normalizedPrincipalIdeal K c))⁻¹ := hp'.symm.trans e2
  rw [e3,e4,map_inv,e]
  <;> rfl

end NumberField.NFLocal
