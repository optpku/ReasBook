/-
Copyright (c) 2026 Yankun Wang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yankun Wang
-/
module

public import NumberFields_Keune_2023.Ch15.Lemma_15_80_OrderMap

@[expose] public noncomputable section
universe u
open scoped NumberField nonZeroDivisors IsMulCommutative Pointwise
open IsDedekindDomain Filter Topology Module
namespace NumberField.NFUnram
set_option backward.isDefEq.respectTransparency false
variable {K L : Type u} [Field K] [NumberField K] [Field L] [NumberField L] [Algebra K L]

open scoped WithZero
open Modulus Modulus.NFLocalRay NFImage NFChange NFHasse NFReciprocity NFLocal NFIndex NFSplit MulAction Multiplicative
variable [FiniteDimensional K L]

variable (p : HeightOneSpectrum (𝓞 K)) (q : HeightOneSpectrum (𝓞 L))
  [q.asIdeal.LiesOver p.asIdeal]

set_option maxHeartbeats 1800000 in
lemma global_ord (a : Lˣ) (ha : q.normalizedPrincipalIdeal L a ∈
    ((ofIdeal p.asIdeal p.ne_bot).induce L).coprimeSubgroup) :
    p.adicValuation K ((Units.map (Algebra.norm K) a).val : p.adicCompletion K) =
      (q.asIdeal.inertiaDeg (𝓞 K) : ℤ) * q.adicValuation L (a : q.adicCompletion L) := by
  let n := ofIdeal p.asIdeal p.ne_bot
  letI := p.isMaximal
  letI := q.isMaximal
  have he : relNorm K L (HeightOneSpectrum.primeIdealUnit L q) =
      HeightOneSpectrum.primeIdealUnit K p ^ q.asIdeal.inertiaDeg (𝓞 K) := by
    apply Units.ext
    rw [Units.val_pow_eq_pow_val,HeightOneSpectrum.coe_primeIdealUnit]
    refine (relNorm_coeIdeal K L q.asIdeal q.ne_bot).trans ?_
    rw [Ideal.relNorm_eq_pow_of_isMaximal q.asIdeal p.asIdeal,FractionalIdeal.coeIdeal_pow]
  have h := relNorm_mem_coprimeSubgroup n ha p ((finiteExponent_pos_iff_dvd n p).mpr (dvd_refl _))
  rw [HeightOneSpectrum.normalizedPrincipalIdeal,map_mul,map_zpow,he,relNorm_toPrincipalIdeal,
    Units.val_mul,FractionalIdeal.count_mul K p (Units.ne_zero _) (Units.ne_zero _),
    Units.val_zpow_eq_zpow_val,FractionalIdeal.count_zpow,Units.val_pow_eq_pow_val,
    HeightOneSpectrum.coe_primeIdealUnit,← zpow_natCast,FractionalIdeal.count_zpow,
    FractionalIdeal.count_self,mul_one] at h
  rw [HeightOneSpectrum.adicValuation_coe K p,valuation_toPrincipalIdeal,WithZero.log_exp,neg_neg]
  exact (eq_neg_of_add_eq_zero_left h).trans (by ring)

variable [Algebra (p.adicCompletion K) (q.adicCompletion L)]
  [ContinuousSMul (p.adicCompletion K) (q.adicCompletion L)]
  [IsScalarTower K (p.adicCompletion K) (q.adicCompletion L)]

set_option maxHeartbeats 1800000 in
lemma norm_order (a : (q.adicCompletion L)ˣ) :
    ord p (Units.map (Algebra.norm (p.adicCompletion K)) a) =
      ord q a ^ q.asIdeal.inertiaDeg (𝓞 K) := by
  obtain ⟨d,hd,he⟩ := avoid ((ofIdeal p.asIdeal p.ne_bot).induce L) q
  obtain ⟨b,hb,hx,hy⟩ := approximate_pair p q d hd a 1 1
  let c := Units.map (Algebra.norm K) b
  have h1 := close_ord p (Units.map (Algebra.norm (p.adicCompletion K)) a)
    (Units.map (algebraMap K (p.adicCompletion K)).toMonoidHom c) hy
  have h2 := close_ord q a (Units.map (algebraMap L (q.adicCompletion L)).toMonoidHom b) hx
  rw [← h1,← h2]
  change ofAdd (p.adicValuation K (c.val : p.adicCompletion K)) =
      ofAdd (q.adicValuation L (b : q.adicCompletion L)) ^ _
  rw [← ofAdd_nsmul,Int.nsmul_eq_mul]
  exact congrArg ofAdd (global_ord p q b (he b hb))

end NumberField.NFUnram
