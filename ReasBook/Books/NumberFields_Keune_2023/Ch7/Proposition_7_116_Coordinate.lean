/-
Copyright (c) 2026 Yankun Wang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yankun Wang
-/
module

public import Mathlib.RingTheory.Ideal.Norm.AbsNorm
public import Mathlib.RingTheory.DedekindDomain.IntegralClosure
public import Mathlib.FieldTheory.Finite.Basic
public import Mathlib.Algebra.Ring.GeomSum
public import Mathlib.Algebra.Group.Subgroup.Basic
public import Mathlib.Algebra.Group.Subgroup.Ker
public import Mathlib.Algebra.Group.Subgroup.Map
public import Mathlib.Algebra.Group.Units.Hom
public import Mathlib.FieldTheory.Galois.Basic
public import Mathlib.RingTheory.DedekindDomain.AdicValuation
public import Mathlib.RingTheory.DedekindDomain.Basic
public import Mathlib.RingTheory.Ideal.Defs
public import Mathlib.RingTheory.Ideal.Pointwise
public import Mathlib.RingTheory.Ideal.Quotient.HasFiniteQuotients
public import Mathlib.RingTheory.IntegralClosure.IsIntegralClosure.Defs
public import Mathlib.RingTheory.Localization.FractionRing

@[expose] public section

noncomputable section

open scoped Pointwise

namespace Ideal

section RamificationCoordinates

variable {S G : Type*} [CommRing S] [IsDedekindDomain S] [Group G] [MulSemiringAction G S]

private theorem uniformizer_pow_mem_notMem {q : Ideal S} {v : IsDedekindDomain.HeightOneSpectrum S}
    (hv : v.asIdeal = q) {π : S} (hπ : v.intValuation π = WithZero.exp (-1 : ℤ)) (i : ℕ) :
    π ^ i ∈ q ^ i ∧ π ^ i ∉ q ^ (i+1) := by
  subst q
  rw [← v.intValuation_le_pow_iff_mem, ← v.intValuation_le_pow_iff_mem, map_pow, hπ]
  rw [← WithZero.exp_nsmul, nsmul_eq_mul, mul_neg_one]
  simp only [WithZero.exp_le_exp, Nat.cast_add, Nat.cast_one]
  omega

private theorem powCard_sub_powCard_mem_pow_succ (q : Ideal S) [q.IsMaximal] [Fintype (S ⧸ q)]
    (x y : S) (k : ℕ) (hk : 0 < k) (h : x - y ∈ q ^ k) :
    x ^ Fintype.card (S ⧸ q) - y ^ Fintype.card (S ⧸ q) ∈ q^(k+1) := by
  letI : Field (S ⧸ q) := Ideal.Quotient.field q
  have hxy : Ideal.Quotient.mk q x = Ideal.Quotient.mk q y := by
    exact Ideal.Quotient.eq.mpr ((Ideal.pow_le_self (Nat.ne_of_gt hk)) h)
  rw [← geom_sum₂_mul, pow_succ']
  apply Ideal.mul_mem_mul _ h
  apply Ideal.Quotient.eq_zero_iff_mem.mp
  simp only [map_sum,map_mul,map_pow,hxy, ← pow_add]
  have hcon (i : ℕ) (hi : i ∈ Finset.range (Fintype.card (S ⧸ q))) :
      i + (Fintype.card (S ⧸ q) - 1 - i) = Fintype.card (S ⧸ q) - 1 := by
    have hi' := Finset.mem_range.mp hi
    omega
  rw [Finset.sum_congr rfl (fun i hi ↦ congrArg (fun n : ℕ => (Ideal.Quotient.mk q y)^n) (hcon i hi))]
  simp [nsmul_eq_mul]

private theorem exists_fixed_residue_lift (q : Ideal S) [q.IsMaximal] [Fintype (S ⧸ q)]
    (σ : G) (hσ : σ ∈ q.inertia G) (N : ℕ) (a : S) :
    ∃ b : S, a - b ∈ q ∧ σ • b - b ∈ q^(N+1) := by
  letI : Field (S ⧸ q) := Ideal.Quotient.field q
  induction N with
  | zero => exact ⟨a, by simp, by simpa using (hσ a)⟩
  | succ N ih =>
      obtain ⟨b, hab, hb⟩ := ih
      refine ⟨b ^ Fintype.card (S ⧸ q), ?_, ?_⟩
      · apply Ideal.Quotient.eq.mp
        rw [map_pow, FiniteField.pow_card]
        exact Ideal.Quotient.eq.mpr hab
      · rw [smul_pow']
        exact powCard_sub_powCard_mem_pow_succ q _ _ (N+1) (by omega) hb

private theorem smul_mem_ideal_pow (q : Ideal S) (σ : G) (hσ : σ ∈ q.inertia G)
    {i : ℕ} {a : S} (ha : a ∈ q ^ i) : σ • a ∈ q ^ i := by
  have hs := MulAction.mem_stabilizer_iff.mp (Ideal.inertia_le_stabilizer q hσ)
  have ht : σ • (q^i) = q^i := by rw [smul_pow', hs]
  exact ht ▸ Ideal.smul_mem_pointwise_smul σ a _ ha

/-- Inertia is determined modulo a prime power by its value at a uniformizer. -/
theorem inertia_mem_pow_of_uniformizer_congr (q : Ideal S) [q.IsMaximal] [Fintype (S ⧸ q)]
    (v : IsDedekindDomain.HeightOneSpectrum S) (hv : v.asIdeal = q) {π : S}
    (hπ : v.intValuation π = WithZero.exp (-1 : ℤ)) (σ : G) (hσ : σ ∈ q.inertia G) (N : ℕ)
    (h : σ • π - π ∈ q ^ (N + 1)) : σ ∈ (q ^ (N + 1)).inertia G := by
  have hq0 : q ≠ ⊥ := hv ▸ v.ne_bot
  have hδ_pow (i : ℕ) : σ • π^i - π^i ∈ q^(N+1) := by
    apply Ideal.Quotient.eq.mp
    rw [smul_pow', map_pow, map_pow, Ideal.Quotient.eq.mpr h]
  have happrox (i : ℕ) (a : S) : ∃ b : S, a-b ∈ q^i ∧ σ • b-b ∈ q^(N+1) := by
    induction i with
    | zero => exact ⟨0, by simp, by simp⟩
    | succ i ih =>
        obtain ⟨b,hb,hσb⟩ := ih
        have hp := uniformizer_pow_mem_notMem hv hπ i
        obtain ⟨d,e,he,hde⟩ := Ideal.exists_mul_add_mem_pow_succ hq0 (π^i) (a-b) hp.1 hp.2 hb
        obtain ⟨c,hc,hσc⟩ := exists_fixed_residue_lift q σ hσ N d
        refine ⟨b+π^i*c, ?_, ?_⟩
        · rw [show a-(b+π^i*c)=e+π^i*(d-c) by linear_combination hde.symm]
          exact Ideal.add_mem _ he (by rw [pow_succ]; exact Ideal.mul_mem_mul hp.1 hc)
        · apply Ideal.Quotient.eq.mp
          rw [smul_add, smul_mul', map_add, map_add, map_mul, map_mul, Ideal.Quotient.eq.mpr hσb,
            Ideal.Quotient.eq.mpr (hδ_pow i), Ideal.Quotient.eq.mpr hσc]
  intro a
  obtain ⟨b,hb,hσb⟩ := happrox (N+1) a
  have hσab := smul_mem_ideal_pow q σ hσ hb
  rw [smul_sub] at hσab
  rw [show σ • a - a = (σ • a - σ • b) + (σ • b - b) - (a-b) by ring]
  exact Ideal.sub_mem _ (Ideal.add_mem _ hσab hσb) hb

private theorem inertia_ker_uniformizer (q : Ideal S) [q.IsMaximal] (hq0 : q ≠ ⊥)
    {a : S} {i : ℕ} (ha : a ∉ q ^ (i + 1)) (x y : S) (h : a * x - a * y ∈ q ^ (i + 1)) :
    Ideal.Quotient.mk q x = Ideal.Quotient.mk q y := by
  apply Ideal.Quotient.eq.mpr
  apply Ideal.mem_prime_of_mul_mem_pow hq0 ha
  rwa [mul_sub]

/-- The scalar by which inertia acts on the first prime-power quotient. -/
theorem inertiaUnitsHom_generic (q : Ideal S) [q.IsMaximal] [Fintype (S ⧸ q)]
    {v : IsDedekindDomain.HeightOneSpectrum S} (hv : v.asIdeal = q) (π : S)
    (hπ : v.intValuation π = WithZero.exp (-1 : ℤ)) :
    ∃ f : q.inertia G →* (S ⧸ q)ˣ,
      (∀ σ, ∃ a : S, a ∉ q ∧ Ideal.Quotient.mk q a = (f σ : S ⧸ q) ∧
        (σ : G) • π - a * π ∈ q ^ 2) ∧
      f.ker = ((q ^ 2).inertia G).subgroupOf (q.inertia G) := by
  classical
  letI : Field (S ⧸ q) := Ideal.Quotient.field q
  have hq0 : q ≠ ⊥ := hv ▸ v.ne_bot
  have hp := uniformizer_pow_mem_notMem hv hπ 1
  have hp₁ : π ∈ q := by simpa using hp.1
  have hp₂ : π ∉ q ^ 2 := by simpa using hp.2
  have ha (σ : q.inertia G) : ∃ a : S, a ∉ q ∧ (σ : G) • π - a*π ∈ q^2 := by
    have h₁ : (σ : G) • π ∈ q^1 := smul_mem_ideal_pow q (σ : G) σ.2 (by simpa using hp.1)
    obtain ⟨d,e,he,hd⟩ := Ideal.exists_mul_add_mem_pow_succ hq0 π ((σ : G) • π) (by simpa) hp₂ h₁
    have hs : (σ : G) • π - d*π ∈ q^2 := by rwa [← hd,show π*d+e-d*π = e by ring]
    refine ⟨d,?_,hs⟩
    intro h
    have hmul : d*π ∈ q^2 := by rw [pow_two]; exact Ideal.mul_mem_mul h hp₁
    have hbad : (σ : G) • π ∈ q^2 := by
      convert Ideal.add_mem _ hs hmul using 1
      ring
    have hb : (σ : G)⁻¹ • ((σ : G) • π) ∈ q^2 :=
      smul_mem_ideal_pow q _ ((q.inertia G).inv_mem σ.2) hbad
    exact hp₂ (by simpa using hb)
  choose a hna has using ha
  have hna' (σ : q.inertia G) : Ideal.Quotient.mk q (a σ) ≠ 0 :=
    fun h ↦ hna σ (Ideal.Quotient.eq_zero_iff_mem.mp h)
  let f : q.inertia G →* (S ⧸ q)ˣ := {
    toFun := fun σ ↦ Units.mk0 _ (hna' σ)
    map_one' := by
      apply Units.ext
      change Ideal.Quotient.mk q (a 1) = 1
      rw [← map_one (Ideal.Quotient.mk q)]
      apply inertia_ker_uniformizer q hq0 hp₂
      have h := has (1 : q.inertia G)
      simp only [OneMemClass.coe_one, one_smul] at h
      convert (q^2).neg_mem h using 1
      ring
    map_mul' := by
      intro σ τ
      apply Units.ext
      change Ideal.Quotient.mk q (a (σ*τ)) = Ideal.Quotient.mk q (a σ) * Ideal.Quotient.mk q (a τ)
      rw [← map_mul]
      apply inertia_ker_uniformizer q hq0 hp₂
      have hs := has (σ*τ)
      rw [Subgroup.coe_mul, mul_smul] at hs
      have ht := smul_mem_ideal_pow q (σ : G) σ.2 (has τ)
      rw [smul_sub,smul_mul'] at ht
      have hl := Ideal.mul_mem_left (q^2) ((σ : G) • a τ) (has σ)
      have hd : (σ : G) • a τ - a τ ∈ q := σ.2 _
      have hδ : ((σ : G) • a τ - a τ) * π ∈ q^2 := by
        rw [pow_two]; exact Ideal.mul_mem_mul hd hp₁
      have hm := Ideal.mul_mem_left (q^2) (a σ) hδ
      convert Ideal.sub_mem _ (Ideal.add_mem _ (Ideal.add_mem _ ht hl) hm) hs using 1
      ring }
  refine ⟨f, fun σ ↦ ⟨a σ,hna σ,rfl,has σ⟩, ?_⟩
  ext σ
  change f σ = 1 ↔ (σ : G) ∈ (q^2).inertia G
  constructor
  · intro h
    have h' : Ideal.Quotient.mk q (a σ) = 1 := congrArg Units.val h
    have hc : a σ - 1 ∈ q := Ideal.Quotient.eq.mp (by simpa using h')
    have hδ : (a σ - 1)*π ∈ q^2 := by rw [pow_two]; exact Ideal.mul_mem_mul hc hp₁
    have hs : (σ : G) • π - π ∈ q^2 := by
      convert Ideal.add_mem _ (has σ) hδ using 1
      ring
    exact inertia_mem_pow_of_uniformizer_congr q v hv hπ _ σ.2 1 hs
  · intro h
    have hδ : (σ : G) • π - π ∈ _ := h π
    apply Units.ext
    change Ideal.Quotient.mk q (a σ) = 1
    rw [← map_one (Ideal.Quotient.mk q)]
    apply inertia_ker_uniformizer q hq0 hp₂
    convert Ideal.sub_mem _ hδ (has σ) using 1
    ring

private theorem smul_uniformizer_pow_sub_mem_succ (q : Ideal S) [q.IsMaximal]
    (σ : G) {i : ℕ} (hi : 2 ≤ i) (π : S) (hπ : π ∈ q) (hsπ : σ • π ∈ q)
    (hσπ : σ • π - π ∈ q ^ i) : σ • π ^ i - π ^ i ∈ q ^ (i + 1) := by
  rw [smul_pow', ← geom_sum₂_mul, pow_succ']
  apply Ideal.mul_mem_mul _ hσπ
  apply Ideal.sum_mem
  intro j hj
  have hj' := Finset.mem_range.mp hj
  by_cases hz : j = 0
  · subst j
    simp only [pow_zero,one_mul]
    obtain ⟨k,hk⟩ : ∃ k, i-1-0 = k+1 := ⟨i-2,by omega⟩
    rw [hk, pow_succ]
    exact Ideal.mul_mem_left _ _ hπ
  · obtain ⟨k,hk⟩ : ∃ k, j = k+1 := ⟨j-1,by omega⟩
    rw [hk, pow_succ]
    exact Ideal.mul_mem_right _ _ (Ideal.mul_mem_left _ _ hsπ)

/-- Higher ramification quotients embed in the additive residue field. -/
theorem exists_inertiaAddHom_generic (q : Ideal S) [q.IsMaximal] [Fintype (S ⧸ q)]
    {v : IsDedekindDomain.HeightOneSpectrum S} (hv : v.asIdeal = q) (π : S)
    (hπ : v.intValuation π = WithZero.exp (-1 : ℤ)) (i : ℕ) (hi : 2 ≤ i) :
    ∃ f : (q^i).inertia G →* Multiplicative (S ⧸ q),
      f.ker = ((q ^ (i+1)).inertia G).subgroupOf ((q^i).inertia G) := by
  classical
  have hq0 : q ≠ ⊥ := hv ▸ v.ne_bot
  have hp := uniformizer_pow_mem_notMem hv hπ i
  have hp₁ : π ∈ q := by
    simpa using (uniformizer_pow_mem_notMem hv hπ 1).1
  have hle : (q^i).inertia G ≤ q.inertia G := by
    intro σ hσ
    intro x
    exact (Ideal.pow_le_self (by omega)) (hσ x)
  have hs (σ : (q^i).inertia G) : (σ : G) • π - π ∈ q^i := σ.2 _
  have ha (σ : (q^i).inertia G) : ∃ a : S, (σ : G) • π - π - a*π^i ∈ q^(i+1) := by
    obtain ⟨d,e,he,hd⟩ := Ideal.exists_mul_add_mem_pow_succ hq0 (π^i) ((σ : G) • π-π) hp.1 hp.2 (hs σ)
    exact ⟨d,by rwa [← hd,show π^i*d+e-d*π^i = e by ring]⟩
  choose a has using ha
  let f : (q^i).inertia G →* Multiplicative (S ⧸ q) := {
    toFun := fun σ ↦ Multiplicative.ofAdd (Ideal.Quotient.mk q (a σ))
    map_one' := by
      change Ideal.Quotient.mk q (a 1) = 0
      rw [← map_zero (Ideal.Quotient.mk q)]
      apply inertia_ker_uniformizer q hq0 hp.2
      have h := has (1 : (q^i).inertia G)
      simp only [OneMemClass.coe_one, one_smul] at h
      convert (q^(i+1)).neg_mem h using 1
      ring
    map_mul' := by
      intro σ τ
      change Ideal.Quotient.mk q (a (σ*τ)) = Ideal.Quotient.mk q (a σ) + Ideal.Quotient.mk q (a τ)
      rw [← map_add]
      apply inertia_ker_uniformizer q hq0 hp.2
      have ht := smul_mem_ideal_pow q (σ : G) (hle σ.2) (has τ)
      rw [smul_sub,smul_sub,smul_mul'] at ht
      have hs' := has (σ*τ)
      rw [Subgroup.coe_mul, mul_smul] at hs'
      have hσπ : (σ : G) • π ∈ q := by
        simpa using smul_mem_ideal_pow q (σ : G) (hle σ.2) (i := 1) (by simpa using hp₁)
      have hσpow := smul_uniformizer_pow_sub_mem_succ q (σ : G) hi π hp₁ hσπ (hs σ)
      have hl := Ideal.mul_mem_left (q^(i+1)) ((σ : G) • a τ) hσpow
      have hd : (σ : G) • a τ - a τ ∈ q := (hle σ.2) _
      have hm : ((σ : G) • a τ - a τ) * π^i ∈ q^(i+1) := by
        rw [pow_succ']; exact Ideal.mul_mem_mul hd hp.1
      convert Ideal.sub_mem _ (Ideal.add_mem _ (Ideal.add_mem _ (Ideal.add_mem _ ht (has σ)) hl) hm) hs' using 1
      ring }
  refine ⟨f, ?_⟩
  ext σ
  change f σ = 1 ↔ (σ : G) ∈ (q^(i+1)).inertia G
  constructor
  · intro h
    have h' : Ideal.Quotient.mk q (a σ) = 0 := h
    have hc : a σ ∈ q := Ideal.Quotient.eq_zero_iff_mem.mp h'
    have hδ : a σ * π^i ∈ q^(i+1) := by rw [pow_succ']; exact Ideal.mul_mem_mul hc hp.1
    have hs' : (σ : G) • π - π ∈ q^(i+1) := by
      convert Ideal.add_mem _ (has σ) hδ using 1
      ring
    exact inertia_mem_pow_of_uniformizer_congr q v hv hπ _ (hle σ.2) i hs'
  · intro h
    have hδ : (σ : G) • π - π ∈ _ := h π
    change Ideal.Quotient.mk q (a σ) = 0
    rw [← map_zero (Ideal.Quotient.mk q)]
    apply inertia_ker_uniformizer q hq0 hp.2
    convert Ideal.sub_mem _ hδ (has σ) using 1
    ring

end RamificationCoordinates

variable {R K L S : Type*} [CommRing R] [instIsDedekindDomain : IsDedekindDomain R]
  [instHasFiniteQuotients : Ring.HasFiniteQuotients R]
  [Field K] [Algebra R K] [instIsFractionRing : IsFractionRing R K]
  [Field L] [Algebra K L] [Algebra R L] [IsScalarTower R K L] [FiniteDimensional K L]
  [IsGalois K L]
  [CommRing S] [instIsDedekindDomainS : IsDedekindDomain S] [Algebra R S] [Algebra S L]
  [IsScalarTower R S L]
  [instIsIntegralClosure : IsIntegralClosure S R L]
  [MulSemiringAction Gal(L/K) S]

include instIsDedekindDomain instHasFiniteQuotients instIsFractionRing instIsIntegralClosure
  instIsDedekindDomainS

/-- Existence of the homomorphism defined by the action on the first graded piece, with its
coordinate congruence and the identification of its kernel. -/
theorem exists_inertiaUnitsHom (q : Ideal S) [q.IsMaximal]
    {v : IsDedekindDomain.HeightOneSpectrum S} (hv : v.asIdeal = q) (π : S)
    (h_pi : v.intValuation π = WithZero.exp (-1 : ℤ)) :
    ∃ f : q.inertia Gal(L/K) →* (S ⧸ q)ˣ,
      (∀ σ, ∃ a : S, a ∉ q ∧ Ideal.Quotient.mk q a = (f σ : S ⧸ q) ∧
        (σ : Gal(L/K)) • π - a * π ∈ q ^ 2) ∧
      f.ker = ((q ^ 2).inertia Gal(L/K)).subgroupOf (q.inertia Gal(L/K)) := by
  classical
  haveI : Module.Finite R S := IsIntegralClosure.finite R K L S
  haveI : Ring.HasFiniteQuotients S := Ring.HasFiniteQuotients.of_module_finite R S
  have hq0 : q ≠ ⊥ := hv ▸ v.ne_bot
  letI : Finite (S ⧸ q) := Ring.HasFiniteQuotients.finiteQuotient hq0
  letI : Fintype (S ⧸ q) := Fintype.ofFinite _
  exact inertiaUnitsHom_generic q hv π h_pi

/-- The coordinate homomorphism sends inertia to residue-field units. -/
noncomputable def inertiaUnitsHom (q : Ideal S) [q.IsMaximal]
    {v : IsDedekindDomain.HeightOneSpectrum S} (hv : v.asIdeal = q) (π : S)
    (h_pi : v.intValuation π = WithZero.exp (-1 : ℤ)) :
    q.inertia Gal(L/K) →* (S ⧸ q)ˣ :=
  Classical.choose (exists_inertiaUnitsHom (R := R) (K := K) (L := L) q hv π h_pi)

/-- The defining congruence for the scalar of an inertia element. -/
theorem inertiaUnitsHom_apply_spec {q : Ideal S} [q.IsMaximal]
    {v : IsDedekindDomain.HeightOneSpectrum S} (hv : v.asIdeal = q) {π : S}
    (h_pi : v.intValuation π = WithZero.exp (-1 : ℤ)) (σ : q.inertia Gal(L/K)) :
    ∃ a : S, a ∉ q ∧
      Ideal.Quotient.mk q a = (inertiaUnitsHom (R := R) (K := K) (L := L) q hv π h_pi σ : S ⧸ q) ∧
      (σ : Gal(L/K)) • π - a * π ∈ q ^ 2 :=
  (Classical.choose_spec (exists_inertiaUnitsHom (R := R) (K := K) (L := L) q hv π h_pi)).1 σ

/-- The kernel of the coordinate homomorphism is the first ramification group. -/
theorem inertiaUnitsHom_ker {q : Ideal S} [q.IsMaximal]
    {v : IsDedekindDomain.HeightOneSpectrum S} (hv : v.asIdeal = q) {π : S}
    (h_pi : v.intValuation π = WithZero.exp (-1 : ℤ)) :
    MonoidHom.ker (inertiaUnitsHom (R := R) (K := K) (L := L) q hv π h_pi) =
      ((q ^ 2).inertia Gal(L/K)).subgroupOf (q.inertia Gal(L/K)) :=
  (Classical.choose_spec (exists_inertiaUnitsHom (R := R) (K := K) (L := L) q hv π h_pi)).2

end Ideal
