/-
Copyright (c) 2026 Yankun Wang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yankun Wang
-/
module

public import NumberFields_Keune_2023.Ch7.Remark_7_119
public import NumberFields_Keune_2023.Ch7.Proposition_7_116_Coordinate
public import Mathlib.FieldTheory.Finite.GaloisField
public import Mathlib.NumberTheory.RamificationInertia.Galois
public import Mathlib.RingTheory.Ideal.Quotient.HasFiniteQuotients

/-! # Proposition 7.60 · Keune, *Number Fields* -/

@[expose] public section

open scoped Pointwise

namespace NumberFieldText.Ch7
theorem tame_inertia_embeds_in_base_residue_units
    {R S G : Type*} [CommRing R] [IsDedekindDomain R] [Ring.HasFiniteQuotients R]
    [CommRing S] [IsDedekindDomain S] [Algebra R S] [Module.Finite R S]
    [Group G] [Finite G] [MulSemiringAction G S] [IsGaloisGroup G R S]
    (p : Ideal R) [p.IsMaximal] (q : Ideal S) [q.IsMaximal] [q.LiesOver p]
    [(((q ^ 2).inertia G).subgroupOf (MulAction.stabilizer G q)).Normal]
    [(((q ^ 2).inertia G).subgroupOf (q.inertia G)).Normal]
    (h : AbelianTameDecomposition (G := G) q) :
    ∃ D : Subgroup (R ⧸ p)ˣ,
      Nonempty (((q.inertia G) ⧸ (((q ^ 2).inertia G).subgroupOf (q.inertia G))) ≃* D) := by
  classical
  letI : Field (R ⧸ p) := Ideal.Quotient.field p
  letI : Field (S ⧸ q) := Ideal.Quotient.field q
  letI : SMulCommClass G R S := IsGaloisGroup.commutes
  obtain ⟨u,hu⟩ : ∃ u : q.inertia G →* (R ⧸ p)ˣ,
      u.ker = ((q^2).inertia G).subgroupOf (q.inertia G) := by
    by_cases hq : q = ⊥
    · refine ⟨1, ?_⟩
      have he : q^2 = q := by simp [hq]
      simp [he]
    have hp : p ≠ ⊥ := by
      rw [q.over_def p]
      exact Ideal.under_ne_bot R hq
    letI : Finite (R ⧸ p) := Ring.HasFiniteQuotients.finiteQuotient hp
    haveI : Module.Finite (R ⧸ p) (S ⧸ q) := Module.Finite.of_restrictScalars_finite R _ _
    letI : Finite (S ⧸ q) := Module.finite_of_finite (R ⧸ p)
    letI : Fintype (S ⧸ q) := Fintype.ofFinite _
    let v : IsDedekindDomain.HeightOneSpectrum S := ⟨q,inferInstance,hq⟩
    obtain ⟨π,hπ⟩ := v.intValuation_exists_uniformizer
    obtain ⟨f,hf,hker⟩ := Ideal.inertiaUnitsHom_generic (G := G) q (v := v) rfl π hπ
    have hp₁ : π ∈ q := by
      change π ∈ v.asIdeal
      rw [← pow_one v.asIdeal, ← v.intValuation_le_pow_iff_mem, hπ]
      simp
    have hp₂ : π ∉ q^2 := by
      change π ∉ v.asIdeal^2
      rw [← v.intValuation_le_pow_iff_mem, hπ]
      change ¬ WithZero.exp (-1 : ℤ) ≤ WithZero.exp (-2 : ℤ)
      simp only [WithZero.exp_le_exp]
      omega
    let D := MulAction.stabilizer G q
    have hsPow (τ : D) {i : ℕ} {a : S} (ha : a ∈ q^i) : (τ : G) • a ∈ q^i := by
      have he : (τ : G) • q^i = q^i := by
        rw [smul_pow', MulAction.mem_stabilizer_iff.mp τ.2]
      exact he ▸ Ideal.smul_mem_pointwise_smul (τ : G) a _ ha
    have hcoord (τ : D) : ∃ b : S, b ∉ q ∧ (τ : G) • π - b*π ∈ q^2 := by
      have ht : (τ : G) • π ∈ q^1 := hsPow τ (by simpa using hp₁)
      obtain ⟨b,e,he,hbe⟩ := Ideal.exists_mul_add_mem_pow_succ hq π ((τ : G) • π)
        (by simpa using hp₁) hp₂ ht
      have hbπ : (τ : G) • π - b*π ∈ q^2 := by
        rwa [← hbe,show π*b+e-b*π = e by ring]
      refine ⟨b,?_,hbπ⟩
      intro hb
      have hb' : b*π ∈ q^2 := by rw [pow_two]; exact Ideal.mul_mem_mul hb hp₁
      have hbad : (τ : G) • π ∈ q^2 := by
        convert Ideal.add_mem _ hbπ hb' using 1
        ring
      have hback := hsPow τ⁻¹ hbad
      exact hp₂ (by simpa using hback)
    -- Commutativity modulo the first ramification group implies that the scalar f(σ)
    -- is invariant under every element of the decomposition group.
    have hfixed (σ : q.inertia G) (τ : D) :
        Ideal.Quotient.stabilizerHom q p G τ (f σ : S ⧸ q) = (f σ : S ⧸ q) := by
      obtain ⟨a,ha,hfa,haπ⟩ := hf σ
      obtain ⟨b,hb,hbπ⟩ := hcoord τ
      let s : D := ⟨σ,Ideal.inertia_le_stabilizer q σ.2⟩
      let T := ((q^2).inertia G).subgroupOf D
      have hcomm : (QuotientGroup.mk (τ*s) : D ⧸ T) =
          (QuotientGroup.mk (s*τ) : D ⧸ T) := by
        simpa only [QuotientGroup.mk_mul] using h.is_comm.comm (QuotientGroup.mk τ : D ⧸ T) (QuotientGroup.mk s : D ⧸ T)
      have hδg : (τ*s)/(s*τ) ∈ T := QuotientGroup.eq_iff_div_mem.mp hcomm
      have hh : (((τ*s)/(s*τ) : D) : G) ∈ (q^2).inertia G := hδg
      have hδ := hh (((σ : G) * (τ : G)) • π)
      have hprod : (((τ*s)/(s*τ) : D) : G) * ((σ:G)*(τ:G)) = (τ:G)*(σ:G) := by
        exact congrArg Subtype.val (div_mul_cancel (τ*s) (s*τ))
      rw [← mul_smul, hprod, mul_smul, mul_smul] at hδ
      have h₁ := hsPow τ haπ
      rw [smul_sub,smul_mul'] at h₁
      have h₂ := Ideal.mul_mem_left (q^2) ((τ:G) • a) hbπ
      let s' : D := ⟨σ,Ideal.inertia_le_stabilizer q σ.2⟩
      have h₃ := hsPow s' hbπ
      change (σ:G) • ((τ:G) • π - b*π) ∈ q^2 at h₃
      rw [smul_sub,smul_mul'] at h₃
      have h₄ := Ideal.mul_mem_left (q^2) ((σ:G) • b) haπ
      have hbσ : (σ:G) • b - b ∈ q := σ.2 b
      have h₅ : a * (((σ:G) • b - b)*π) ∈ q^2 := by
        apply Ideal.mul_mem_left
        rw [pow_two]
        exact Ideal.mul_mem_mul hbσ hp₁
      have H : π * (((τ:G) • a - a)*b) ∈ q^2 := by
        convert Ideal.add_mem _ (Ideal.add_mem _ (Ideal.add_mem _
          (Ideal.sub_mem _ (Ideal.sub_mem _ hδ h₁) h₂) h₃) h₄) h₅ using 1
        ring
      have H' : ((τ:G) • a - a)*b ∈ q := Ideal.mem_prime_of_mul_mem_pow hq hp₂ H
      have H'' : (τ:G) • a - a ∈ q := (Ideal.IsPrime.mem_or_mem inferInstance H').resolve_right hb
      rw [← hfa, Ideal.Quotient.stabilizerHom_apply]
      exact Ideal.Quotient.eq.mpr H''
    let φ : (R ⧸ p)ˣ →* (S ⧸ q)ˣ := Units.map (algebraMap (R ⧸ p) (S ⧸ q))
    have hφ : Function.Injective φ := by
      intro x y he
      apply Units.ext
      apply (algebraMap (R ⧸ p) (S ⧸ q)).injective
      exact congrArg Units.val he
    have hr (σ : q.inertia G) : f σ ∈ φ.range := by
      haveI : IsGalois (R ⧸ p) (S ⧸ q) := inferInstance
      have hfix : (f σ : S ⧸ q) ∈ Set.range (algebraMap (R ⧸ p) (S ⧸ q)) := by
        apply (IsGalois.mem_range_algebraMap_iff_fixed (f σ : S ⧸ q)).mpr
        intro τ
        obtain ⟨τ',rfl⟩ := Ideal.Quotient.stabilizerHom_surjective G p q τ
        exact hfixed σ τ'
      obtain ⟨x,hx⟩ := hfix
      have hx0 : x ≠ 0 := by
        intro hz
        have hh := (f σ).ne_zero
        exact hh (by simpa [hz] using hx.symm)
      exact ⟨Units.mk0 x hx0, Units.ext hx⟩
    let j := f.codRestrict φ.range hr
    let e := MonoidHom.ofInjective hφ
    let u := e.symm.toMonoidHom.comp j
    refine ⟨u, ?_⟩
    rw [← hker]
    ext σ
    change e.symm (j σ) = 1 ↔ f σ = 1
    rw [← e.symm.map_one, e.symm.injective.eq_iff]
    exact Subtype.ext_iff
  exact ⟨u.range, ⟨(QuotientGroup.quotientMulEquivOfEq hu.symm).trans
    (QuotientGroup.quotientKerEquivRange u)⟩⟩

end NumberFieldText.Ch7
