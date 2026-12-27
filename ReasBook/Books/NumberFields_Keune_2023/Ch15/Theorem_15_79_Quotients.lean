/-
Copyright (c) 2026 Yankun Wang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yankun Wang
-/
module

public import NumberFields_Keune_2023.Ch15.Theorem_15_78

@[expose] public noncomputable section
universe u
open scoped NumberField nonZeroDivisors IsMulCommutative Pointwise
open IsDedekindDomain Filter Topology Module
namespace NumberField.NFSequence
set_option backward.isDefEq.respectTransparency false
variable {K L : Type u} [Field K] [NumberField K] [Field L] [NumberField L] [Algebra K L]

open Modulus NFLocal NFIndex MulAction _root_.IntermediateField
variable [FiniteDimensional K L] [IsAbelianGalois K L]

set_option maxHeartbeats 1800000 in
/-- The first and second arrows are induced by the norm and identity. -/
lemma quotients {A B : Type u} [CommGroup A] [CommGroup B]
    (U : Subgroup A) (V W : Subgroup B) (n : A →* B) (hu : U = V.comap n)
    (hv : V ≤ W) (hw : W = n.range) :
    ∃ (f : A ⧸ U →* B ⧸ V) (g : B ⧸ V →* B ⧸ W),
      (∀ a, f (QuotientGroup.mk' U a) = QuotientGroup.mk' V (n a)) ∧
      (∀ b, g (QuotientGroup.mk' V b) = QuotientGroup.mk' W b) ∧
      Function.Injective f ∧ f.range = g.ker ∧ Function.Surjective g := by
  let f := QuotientGroup.map U V n hu.le
  let g := QuotientGroup.map V W (MonoidHom.id B) hv
  refine ⟨f,g,fun _ => rfl,fun _ => rfl,?_,?_,?_⟩
  · intro x y
    obtain ⟨a,rfl⟩ := QuotientGroup.mk'_surjective U x
    obtain ⟨b,rfl⟩ := QuotientGroup.mk'_surjective U y
    intro h
    have h' : n a / n b ∈ V := QuotientGroup.eq_iff_div_mem.mp h
    rw [← map_div] at h'
    apply QuotientGroup.eq_iff_div_mem.mpr
    rw [hu]
    exact h'
  · ext x
    obtain ⟨b,rfl⟩ := QuotientGroup.mk'_surjective V x
    constructor
    · rintro ⟨y,hy⟩
      obtain ⟨a,rfl⟩ := QuotientGroup.mk'_surjective U y
      rw [← hy]
      apply (QuotientGroup.eq_one_iff (N := W) (n a)).mpr
      rw [hw]
      exact ⟨a,rfl⟩
    · intro h
      have hb : b ∈ W := (QuotientGroup.eq_one_iff b).mp h
      rw [hw] at hb
      obtain ⟨a,rfl⟩ := hb
      exact ⟨QuotientGroup.mk' U a,rfl⟩
  · intro y
    obtain ⟨b,rfl⟩ := QuotientGroup.mk'_surjective W y
    exact ⟨QuotientGroup.mk' V b,rfl⟩

set_option maxHeartbeats 1800000 in
lemma vertical (p : HeightOneSpectrum (𝓞 K)) (q : HeightOneSpectrum (𝓞 L))
    [q.asIdeal.LiesOver p.asIdeal] [Algebra (p.adicCompletion K) (q.adicCompletion L)]
    [ContinuousSMul (p.adicCompletion K) (q.adicCompletion L)]
    [IsScalarTower K (p.adicCompletion K) (q.adicCompletion L)]
    (A : FiniteArtinSymbol K L p) :
    ∃ e : ((p.adicCompletion K)ˣ ⧸ Algebra.normGroup (p.adicCompletion K) (q.adicCompletion L)) ≃*
          stabilizer Gal(L/K) q.asIdeal,
      ∀ a, (e (QuotientGroup.mk' _ a)).val = A.toFun a := by
  let h := ker_of_isFiniteArtinAt (𝔮 := q) A.toFun A.isArtin
  let g := symbol_range p q A.toFun A.isArtin
  refine ⟨((QuotientGroup.quotientMulEquivOfEq h.symm).trans
    (QuotientGroup.quotientKerEquivRange A.toFun)).trans (MulEquiv.subgroupCongr g),?_⟩
  intro a
  rfl

end NumberField.NFSequence
