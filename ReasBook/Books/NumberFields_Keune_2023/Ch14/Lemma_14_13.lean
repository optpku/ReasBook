/-
Copyright (c) 2026 Yankun Wang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yankun Wang
-/
module

public import NumberFields_Keune_2023.Ch14.Lemma_14_13_FiniteLocalNorm

/-! # Lemma 14.3 · Keune, *Number Fields* -/

@[expose] public section

open scoped NumberField Topology

open IsDedekindDomain

noncomputable section

universe u

namespace NumberField

namespace Modulus

variable {K L : Type u} [Field K] [NumberField K] [Field L] [NumberField L] [Algebra K L]
  (𝔭 : HeightOneSpectrum (𝓞 K)) (𝔮 : HeightOneSpectrum (𝓞 L))
  [𝔮.asIdeal.LiesOver 𝔭.asIdeal] [Algebra (𝔭.adicCompletion K) (𝔮.adicCompletion L)]
  [ContinuousSMul (𝔭.adicCompletion K) (𝔮.adicCompletion L)]
  [IsScalarTower K (𝔭.adicCompletion K) (𝔮.adicCompletion L)]

set_option backward.isDefEq.respectTransparency false
namespace NFLocalRay

def closeSet (t : ℕ) (x : (𝔭.adicCompletion K)ˣ) : Set (𝔭.adicCompletion K) :=
  {y | y ≠ 0 ∧ Valued.v (y / x.val - 1) ≤ WithZero.exp (-(t : ℤ))}

lemma close_open (t : ℕ) (x : (𝔭.adicCompletion K)ˣ) :
    IsOpen (closeSet 𝔭 t x) :=
  isOpen_ne_fun continuous_id continuous_const |>.inter
    ((open_bound 𝔭 t).preimage ((continuous_id.div_const x.val).sub continuous_const))

lemma close_self (t : ℕ) (x : (𝔭.adicCompletion K)ˣ) : x.val ∈ closeSet 𝔭 t x :=
  ⟨x.ne_zero, by simp⟩

set_option maxHeartbeats 1800000 in
lemma approximate_unit (t : ℕ) (ht : 1 ≤ t) (x : (𝔭.adicCompletion K)ˣ) :
    ∃ b : Kˣ, Units.map (algebraMap K (𝔭.adicCompletion K)) b / x ∈
      (𝔭.adicCompletionIntegers K).higherPrincipalUnitGroup t := by
  obtain ⟨b,hb⟩ := (𝔭.denseRange_algebraMap K).exists_mem_open (close_open 𝔭 t x)
    ⟨x.val,close_self 𝔭 t x⟩
  have hn : b ≠ 0 := fun h => hb.1 (by rw [h,map_zero])
  exact ⟨Units.mk0 b hn,(principal 𝔭 t ht _).mpr (by rw [Units.val_div_eq_div_val];exact hb.2)⟩

variable [FiniteDimensional K L] [IsGalois K L] [IsCyclic Gal(L/K)]

set_option maxHeartbeats 1800000 in
lemma approximate_norm_unit (t : ℕ) (ht : 1 ≤ t)
    (x : (𝔭.adicCompletion K)ˣ)
    (hx : x ∈ Algebra.normGroup (𝔭.adicCompletion K) (𝔮.adicCompletion L)) :
    ∃ b ∈ normUnitsSubgroup K L, Units.map (algebraMap K (𝔭.adicCompletion K)) b / x ∈
      (𝔭.adicCompletionIntegers K).higherPrincipalUnitGroup t := by
  obtain ⟨a,rfl⟩ := hx
  let y : (𝔭.adicCompletion K)ˣ := Units.map (Algebra.norm (𝔭.adicCompletion K) :
      𝔮.adicCompletion L →* 𝔭.adicCompletion K) a
  obtain ⟨b,hb⟩ := approximate_norm 𝔭 𝔮 a.val _ (close_open 𝔭 t y) (close_self 𝔭 t y)
  have hn : b ≠ 0 := fun h => hb.1 (by rw [h,Algebra.norm_zero,map_zero])
  let z := Units.map (Algebra.norm K : L →* K) (Units.mk0 b hn)
  exact ⟨z,⟨Units.mk0 b hn,rfl⟩,(principal 𝔭 t ht _).mpr (by rw [Units.val_div_eq_div_val];exact hb.2)⟩

set_option maxHeartbeats 1800000 in
lemma reflect (t : ℕ) (hpow : 𝔭.asIdeal ^ t ≠ ⊥) (ht : 1 ≤ t) (x : Kˣ)
    (hx : Units.map (algebraMap K (𝔭.adicCompletion K)) x ∈ finiteLocalNormSubgroup 𝔭 𝔮 t) :
    x ∈ normUnitsOneModSubgroup (ofIdeal (𝔭.asIdeal ^ t) hpow) L := by
  let f : Kˣ →* (𝔭.adicCompletion K)ˣ := Units.map (algebraMap K (𝔭.adicCompletion K))
  obtain ⟨a,ha,b,hb,hab⟩ := (mem_finiteLocalNormSubgroup_iff 𝔭 𝔮).mp hx
  obtain ⟨z,hz,he⟩ := approximate_norm_unit 𝔭 𝔮 t ht a ha
  apply Subgroup.mem_sup.mpr
  refine ⟨z,hz,x/z,(global_iff 𝔭 t hpow ht _).mpr ?_,by rw [mul_comm,div_mul_cancel]⟩
  rw [map_div,← hab,show a * b / f z = b / (f z / a) by simp [div_eq_mul_inv,mul_comm,mul_assoc,mul_left_comm]]
  exact Subgroup.div_mem _ hb he

set_option maxHeartbeats 1800000 in
lemma bijective (t : ℕ) (hpow : 𝔭.asIdeal ^ t ≠ ⊥) (ht : 1 ≤ t) :
    Function.Bijective (finiteLocalNormQuotientMap 𝔭 𝔮 t hpow ht) := by
  let G := normUnitsOneModSubgroup (ofIdeal (𝔭.asIdeal ^ t) hpow) L
  let H := finiteLocalNormSubgroup 𝔭 𝔮 t
  let f : Kˣ →* (𝔭.adicCompletion K)ˣ := Units.map (algebraMap K (𝔭.adicCompletion K))
  constructor
  · apply (MonoidHom.ker_eq_bot_iff _).mp
    apply eq_bot_iff.mpr
    intro a ha
    obtain ⟨x,rfl⟩ := QuotientGroup.mk'_surjective G a
    change QuotientGroup.mk' H (f x) = 1 at ha
    change QuotientGroup.mk' G x = 1
    exact (QuotientGroup.eq_one_iff (N := G) x).mpr
      (reflect 𝔭 𝔮 t hpow ht x ((QuotientGroup.eq_one_iff (N := H) _).mp ha))
  · intro a
    obtain ⟨x,rfl⟩ := QuotientGroup.mk'_surjective H a
    obtain ⟨b,hb⟩ := approximate_unit 𝔭 t ht x
    refine ⟨QuotientGroup.mk' G b,?_⟩
    change QuotientGroup.mk' H (f b) = QuotientGroup.mk' H x
    rw [← div_eq_one,← map_div]
    exact (QuotientGroup.eq_one_iff (N := H) _).mpr
      ((show (𝔭.adicCompletionIntegers K).higherPrincipalUnitGroup t ≤ H from le_sup_right) hb)

end NFLocalRay

set_option maxHeartbeats 1800000 in
theorem normUnitsOneModQuotientMulEquiv [FiniteDimensional K L] [IsGalois K L]
    [IsCyclic Gal(L/K)] (t : ℕ) (hpow : 𝔭.asIdeal ^ t ≠ ⊥) (ht : 1 ≤ t) :
    ∃ e : artinUnitQuotient (ofIdeal (𝔭.asIdeal ^ t) hpow) L ≃*
        finiteLocalNormQuotient 𝔭 𝔮 t,
      ∀ α : Kˣ,
        e (QuotientGroup.mk α : artinUnitQuotient (ofIdeal (𝔭.asIdeal ^ t) hpow) L) =
          (QuotientGroup.mk (Units.map (algebraMap K (𝔭.adicCompletion K)) α) :
            finiteLocalNormQuotient 𝔭 𝔮 t) := by
  exact ⟨MulEquiv.ofBijective _ (NFLocalRay.bijective 𝔭 𝔮 t hpow ht),fun _ => rfl⟩

theorem bijective_finiteLocalNormQuotientMap [FiniteDimensional K L] [IsGalois K L]
    [IsCyclic Gal(L/K)] (t : ℕ) (hpow : 𝔭.asIdeal ^ t ≠ ⊥)
    (ht : 1 ≤ t) :
    Function.Bijective (finiteLocalNormQuotientMap 𝔭 𝔮 t hpow ht) :=
  NFLocalRay.bijective 𝔭 𝔮 t hpow ht

end Modulus

end NumberField
