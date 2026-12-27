/-
Copyright (c) 2026 Yankun Wang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yankun Wang
-/
module

public import NumberFields_Keune_2023.Ch12.Proposition_12_37_Galois

@[expose] public noncomputable section
open scoped Pointwise nonZeroDivisors NumberField
open IsDedekindDomain IsDedekindDomain.HeightOneSpectrum
universe u
namespace FractionalIdeal.NFSup
set_option backward.isDefEq.respectTransparency false

variable {R : Type u} [CommRing R] [IsDedekindDomain R] {E : Type u} [Field E]
    [Algebra R E] [IsFractionRing R E]

lemma prime_ind (I : (FractionalIdeal R⁰ E)ˣ) (p : (FractionalIdeal R⁰ E)ˣ → Prop)
    (one : p 1) (mul : ∀ a b, p a → p b → p (a * b))
    (pr : ∀ (v : HeightOneSpectrum R) (n : ℤ), p (primeIdealUnit E v ^ n)) : p I := by
  conv => arg 1; rw [← (countEquiv E).symm_apply_apply I]
  change p (∏ᶠ v : HeightOneSpectrum R,primeIdealUnit E v ^ (countEquiv E I).toAdd v)
  exact finprod_induction p one mul fun v => pr v _

lemma count_ext {I J : (FractionalIdeal R⁰ E)ˣ}
    (h : ∀ v, count E v I.val = count E v J.val) : I = J :=
  (countEquiv E).injective (Multiplicative.toAdd.injective (Finsupp.ext h))

variable {G : Type u} [Group G] [MulSemiringAction G R]

set_option maxHeartbeats 1300000 in
lemma act_ideal (g : G) (J : Ideal R) :
    g • (J : FractionalIdeal R⁰ E) = (↑(g • J) : FractionalIdeal R⁰ E) := by
  let e := MulSemiringAction.toRingEquiv G R g
  change ringEquivOfRingEquiv E E e (J : FractionalIdeal R⁰ E) =
    (Ideal.map e.toRingHom J : FractionalIdeal R⁰ E)
  ext x
  rw [← mem_coe,← val_eq_coe,ringEquivOfRingEquiv_apply_val,Submodule.mem_map]
  constructor
  · rintro ⟨y,hy,rfl⟩
    obtain ⟨z,hz,rfl⟩ := (mem_coeIdeal R⁰).1 hy
    exact (mem_coeIdeal R⁰).2 ⟨e z,Ideal.mem_map_of_mem _ hz,by simp⟩
  · intro hx
    obtain ⟨z,hz,rfl⟩ := (mem_coeIdeal R⁰).1 hx
    obtain ⟨y,hy,rfl⟩ := (Ideal.mem_map_iff_of_surjective _ e.surjective).1 hz
    exact ⟨algebraMap R E y,(mem_coeIdeal R⁰).2 ⟨y,hy,rfl⟩,by simp⟩

set_option maxHeartbeats 1300000 in
lemma act_count (g : G) (v : HeightOneSpectrum R) (I : (FractionalIdeal R⁰ E)ˣ) :
    count E (g • v) (g • I).val = count E v I.val := by
  classical
  refine prime_ind I (fun J => count E (g • v) (g • J).val = count E v J.val) ?_ ?_ ?_
  · simp [smul_one,count_one]
  · intro a b ha hb
    rw [smul_mul',Units.val_mul,count_mul _ _ (g • a).ne_zero (g • b).ne_zero,
      Units.val_mul,count_mul _ _ a.ne_zero b.ne_zero,ha,hb]
  · intro w n
    have h : g • primeIdealUnit E w = primeIdealUnit E (g • w) := Units.ext (act_ideal g w.asIdeal)
    rw [smul_zpow',h,Units.val_zpow_eq_zpow_val,Units.val_zpow_eq_zpow_val,
      count_zpow,count_zpow,coe_primeIdealUnit_count,coe_primeIdealUnit_count,
      count_maximal,count_maximal]
    simp

end FractionalIdeal.NFSup
