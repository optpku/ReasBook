/-
Copyright (c) 2026 Yankun Wang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yankun Wang
-/
module

public import NumberFields_Keune_2023.Ch11.Theorem_11_42_Layer
public import Mathlib.LinearAlgebra.FreeModule.PID
public import Mathlib.Algebra.Module.Projective

@[expose] public noncomputable section
namespace NFUnits
open IsLocalRing Module Multiplicative
open scoped Pointwise WithZero
set_option backward.isDefEq.respectTransparency false
variable {p : ℕ} [hp : Fact p.Prime] {A : Type*} [CommRing A] [IsDomain A] [CharZero A]
  [IsDiscreteValuationRing A] [CharP (ResidueField A) p]
  {M : Type*} [AddCommGroup M] [Module ℤ_[p] M] (u : Multiplicative M →* A)

set_option maxHeartbeats 1500000 in
lemma rank [IsAdicComplete (maximalIdeal A) A] [Finite (ResidueField A)]
    [Algebra ℤ_[p] A] [IsTorsionFree ℤ_[p] A]
    (hi : Function.Injective u)
    (h : ∀ x : M, u (ofAdd x)-1 ∈ maximalIdeal A)
    (hs : ∀ a : A, a-1 ∈ maximalIdeal A → ∃ x : M, u (ofAdd x) = a)
    (L : Submodule ℤ_[p] M) (hd : ∀ x : M, x ∈ L ↔ (p:A)^2 ∣ u (ofAdd x)-1) :
    Module.Finite ℤ_[p] L ∧ IsTorsionFree ℤ_[p] L ∧ finrank ℤ_[p] L = finrank ℤ_[p] A := by
  haveI := finite_ring (p := p) A
  haveI := separated u hi h L
  haveI := torsion_free u hi L hd
  let I := maximalIdeal ℤ_[p]
  obtain ⟨e⟩ := layer u hi hs L hd
  have he := Nat.card_congr e.toEquiv
  have he' := mod_card (p := p) A
  rw [Ideal.smul_top_eq_map,PadicInt.maximalIdeal_eq_span_p,Ideal.map_span,
    Set.image_singleton,map_natCast,Nat.card_congr
      (Submodule.Quotient.restrictScalarsEquiv ℤ_[p] (Ideal.span {(p:A)})).toEquiv] at he'
  have hq := he.trans he'
  haveI : Finite (L ⧸ (I • (⊤ : Submodule ℤ_[p] L))) :=
    (Nat.card_pos_iff.mp (hq.symm ▸ pow_pos hp.out.pos _)).2
  haveI := fg (p := p) L
  refine ⟨inferInstance,inferInstance,?_⟩
  rw [mod_card (p := p) L] at hq
  exact pow_right_injective₀ hp.out.pos hp.out.ne_one hq

set_option maxHeartbeats 1500000 in
lemma project (L : Submodule ℤ_[p] M) [Module.Finite ℤ_[p] L] [IsTorsionFree ℤ_[p] L]
    {d : ℕ} (hr : finrank ℤ_[p] L = d) (k : ℕ) (hk : ∀ x : M, (p:ℤ_[p])^k • x ∈ L) :
    ∃ (f : M →ₗ[ℤ_[p]] (Fin d → ℤ_[p])) (s : (Fin d → ℤ_[p]) →ₗ[ℤ_[p]] M),
      (∀ y, f (s y) = y) ∧ ∀ x, f x = 0 → (p:ℤ_[p])^k • x = 0 := by
  let φ : M →ₗ[ℤ_[p]] L :=
    ((p:ℤ_[p])^k • (LinearMap.id : M →ₗ[ℤ_[p]] M)).codRestrict L hk
  let T := LinearMap.range φ
  have h1 : finrank ℤ_[p] T ≤ finrank ℤ_[p] L :=
    LinearMap.finrank_le_finrank_of_injective T.subtype_injective
  have h2 : finrank ℤ_[p] L ≤ finrank ℤ_[p] T := by
    apply LinearMap.finrank_le_finrank_of_injective (f := φ.rangeRestrict.comp L.subtype)
    intro x y he
    apply smul_right_injective L (pow_ne_zero k (Nat.cast_ne_zero.mpr hp.out.ne_zero : (p:ℤ_[p]) ≠ 0))
    exact Subtype.ext (congrArg (fun z : T => ((z:L):M)) he)
  have ht := (le_antisymm h1 h2).trans hr
  let e := ((Module.finBasis ℤ_[p] T).reindex (finCongr ht)).equivFun
  obtain ⟨g,hg⟩ := φ.rangeRestrict.exists_rightInverse_of_surjective φ.range_rangeRestrict
  refine ⟨e.toLinearMap.comp φ.rangeRestrict,g.comp e.symm.toLinearMap,?_,?_⟩
  · intro y
    change e ((φ.rangeRestrict.comp g) (e.symm y)) = y
    rw [hg,LinearMap.id_apply,e.apply_symm_apply]
  · intro x hx
    have hh := e.injective (show e (φ.rangeRestrict x) = e 0 from hx.trans (map_zero e).symm)
    exact congrArg (fun z : T => ((z:L):M)) hh

end NFUnits
