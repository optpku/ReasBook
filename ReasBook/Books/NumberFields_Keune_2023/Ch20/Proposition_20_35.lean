/-
Copyright (c) 2026 Yankun Wang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yankun Wang
-/
module

public import NumberFields_Keune_2023.Ch20.Lemma_20_34_Openness
public import NumberFields_Keune_2023.Ch20.Lemma_20_31
public import Mathlib.Topology.Algebra.Group.Units
public import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise

/-! # Proposition 20.23 · Keune, *Number Fields* -/

@[expose] public section

open scoped NumberField nonZeroDivisors WithZero
open NumberField.InfinitePlace Topology
open IsDedekindDomain

noncomputable section

universe u

namespace NumberField

variable (K : Type u) [Field K] [NumberField K]

open scoped Classical in
private theorem finiteIdeal_exponent_product (K : Type u) [Field K] [NumberField K]
    (s : Finset (HeightOneSpectrum (𝓞 K))) (n : HeightOneSpectrum (𝓞 K) → ℕ)
    (p : HeightOneSpectrum (𝓞 K)) :
    (Associates.mk p.asIdeal).count (Associates.mk (∏ q ∈ s, q.asIdeal ^ n q)).factors =
      if p ∈ s then n p else 0 := by
  classical
  have ha : Irreducible (Associates.mk p.asIdeal) := Associates.irreducible_mk.mpr p.irreducible
  induction s using Finset.induction_on with
  | empty =>
      simpa only [Finset.prod_empty, Associates.mk_one, Associates.factors_one,
        Finset.notMem_empty, if_false] using Associates.count_zero ha
  | insert q s hqs ih =>
      have hprod : (∏ r ∈ s, r.asIdeal ^ n r) ≠ 0 :=
        Finset.prod_ne_zero_iff.mpr fun r _ ↦ pow_ne_zero _ r.ne_bot
      rw [Finset.prod_insert hqs, ← Associates.mk_mul_mk,
        Associates.count_mul (Associates.mk_ne_zero.mpr (pow_ne_zero _ q.ne_bot))
          (Associates.mk_ne_zero.mpr hprod) ha,
        Associates.mk_pow, Associates.count_pow (Associates.mk_ne_zero.mpr q.ne_bot) ha, ih]
      by_cases hpq : p = q
      · subst q
        simp [Associates.count_self ha, hqs]
      · have hneq : Associates.mk p.asIdeal ≠ Associates.mk q.asIdeal := fun h ↦
          hpq (HeightOneSpectrum.ext (Associates.mk_injective h))
        simp [Associates.count_eq_zero_of_ne ha (Associates.irreducible_mk.mpr q.irreducible) hneq, hpq]

private theorem exists_congruenceBall_le_of_isOpen
    (K : Type u) [Field K] [NumberField K] (p : HeightOneSpectrum (𝓞 K))
    (U : Set (p.adicCompletionIntegers K)ˣ) (hU : IsOpen U) (h1 : 1 ∈ U) :
    ∃ n : ℕ, 0 < n ∧ ∀ z : (p.adicCompletionIntegers K)ˣ,
      Valued.v (((z : p.adicCompletionIntegers K) : p.adicCompletion K) - 1) ≤ WithZero.exp (-(n : ℤ)) →
      z ∈ U := by
  let e : (p.adicCompletionIntegers K)ˣ → p.adicCompletion K :=
    fun z ↦ ((z : p.adicCompletionIntegers K) : p.adicCompletion K)
  let f : (p.adicCompletionIntegers K) →* p.adicCompletion K := (p.adicCompletionIntegers K).subtype.toMonoidHom
  have hf : IsEmbedding f := IsEmbedding.subtypeVal
  have he : IsEmbedding e := Units.isEmbedding_val₀.comp hf.units_map
  obtain ⟨V, hV, hVU⟩ := he.isInducing.isOpen_iff.mp hU
  have hV1 : (1 : p.adicCompletion K) ∈ V := by
    have h1' : (1 : (p.adicCompletionIntegers K)ˣ) ∈ e ⁻¹' V := hVU ▸ h1
    exact h1'
  obtain ⟨γ, hγ⟩ := Valued.mem_nhds.mp (hV.mem_nhds hV1)
  let v : Valuation (p.adicCompletion K) (WithZero (Multiplicative ℤ)) := Valued.v
  let g : WithZero (Multiplicative ℤ) := MonoidWithZeroHom.ValueGroup₀.embedding γ.val
  have hg : g ≠ 0 := (map_ne_zero _).mpr γ.ne_zero
  let k := WithZero.log g
  refine ⟨k.natAbs + 1, Nat.succ_pos _, fun z hz ↦ ?_⟩
  suffices e z ∈ V by exact hVU ▸ this
  apply hγ
  rw [Set.mem_setOf_eq, v.restrict_lt_iff_lt_embedding]
  apply hz.trans_lt
  change WithZero.exp (-(↑(k.natAbs + 1) : ℤ)) < g
  rw [← WithZero.exp_log hg, WithZero.exp_lt_exp]
  change -(↑(k.natAbs + 1) : ℤ) < k
  omega

/-- A subgroup of the idèle group is open exactly when it contains the
ray idèle subgroup of some modulus. -/
theorem isOpen_ideleSubgroup_iff_exists_rayIdeleSubgroup (H : Subgroup (IdeleGroup K)) :
    IsOpen (H : Set (IdeleGroup K)) ↔ ∃ m : Modulus K, m.rayIdeleSubgroup ≤ H := by
  classical
  let Fin := FiniteAdeleRing (𝓞 K) K
  let Inf := InfiniteAdeleRing K
  let PV := HeightOneSpectrum (𝓞 K)
  let IntV (p : PV) := p.adicCompletionIntegers K
  let placeMap : (Π p, IntV p) →* Fin :=
    { toFun := RestrictedProduct.structureMap (fun p : PV ↦ p.adicCompletion K)
        (fun p : PV ↦ p.adicCompletionIntegers K) Filter.cofinite
      map_one' := rfl
      map_mul' := fun _ _ ↦ rfl }
  have hplaceMap : Continuous placeMap := RestrictedProduct.isEmbedding_structureMap.continuous
  let pair : Infˣ × Finˣ ≃* IdeleGroup K := MulEquiv.prodUnits.symm
  have hpair : Continuous pair := Homeomorph.prodUnits.symm.continuous
  let aHom : (Π v : InfinitePlace K, v.Completionˣ) →* IdeleGroup K :=
    { toFun := fun z ↦ pair (MulEquiv.piUnits.symm z, 1)
      map_one' := by apply Units.ext; rfl
      map_mul' := by intro a b; rw [← map_mul pair]; congr 1; simp [map_mul]; rfl }
  have haHom : Continuous aHom :=
    hpair.comp (ContinuousMulEquiv.piUnits.symm.continuous.prodMk continuous_const)
  let fHom : (Π p, (IntV p)ˣ) →* IdeleGroup K :=
    { toFun := fun z ↦ pair (1, Units.map placeMap (MulEquiv.piUnits.symm z))
      map_one' := by apply Units.ext; rfl
      map_mul' := by intro a b; rw [← map_mul pair]; congr 1; simp [map_mul] }
  have hfHom : Continuous fHom := hpair.comp (continuous_const.prodMk
    ((hplaceMap.units_map placeMap).comp ContinuousMulEquiv.piUnits.symm.continuous))
  constructor
  · intro hOpen
    have hadel (z : Π v : InfinitePlace K, v.Completionˣ)
        (hz : ∀ v, z v ∈ Modulus.infiniteRayUnits v) : aHom z ∈ H := by
      let singleMap (v : InfinitePlace K) : v.Completionˣ →* IdeleGroup K :=
        aHom.comp (MonoidHom.mulSingle (fun w : InfinitePlace K ↦ w.Completionˣ) v)
      have hsingle (v : InfinitePlace K) : Continuous (singleMap v) := by
        have hs : Continuous (fun a : v.Completionˣ ↦
            (Pi.mulSingle v a : (w : InfinitePlace K) → w.Completionˣ)) := continuous_mulSingle (A := fun w : InfinitePlace K ↦ w.Completionˣ) v
        exact haHom.comp hs
      have hmem (v : InfinitePlace K) : singleMap v (z v) ∈ H := by
        have hpre : IsOpen (H.comap (singleMap v) : Set v.Completionˣ) :=
          hOpen.preimage (hsingle v)
        exact (isOpen_infiniteCompletionUnitSubgroup_iff v _).mp hpre (hz v)
      have allIn : (∏ v, singleMap v (z v)) ∈ H :=
        H.prod_mem fun v _ ↦ hmem v
      have eqProd : (∏ v, singleMap v (z v)) = aHom z := by
        change (∏ v, aHom (Pi.mulSingle v (z v))) = aHom z
        rw [← map_prod]
        congr 1
        funext v
        rw [Finset.prod_apply]
        simpa only [Finset.mem_univ, if_true] using Finset.prod_pi_mulSingle v z Finset.univ
      exact eqProd ▸ allIn
    let W : Set ((p : PV) → (IntV p)ˣ) := fHom ⁻¹' (H : Set (IdeleGroup K))
    have hW : IsOpen W := hOpen.preimage hfHom
    have h1 : (1 : (p : PV) → (IntV p)ˣ) ∈ W := by
      change fHom 1 ∈ H; rw [map_one]; exact H.one_mem
    obtain ⟨s, V, hV, hVV⟩ := isOpen_pi_iff.mp hW _ h1
    have localBasis (p : PV) :
        ∃ n : ℕ, 0 < n ∧ ∀ z : (IntV p)ˣ,
          Valued.v (((z : IntV p) : p.adicCompletion K) - 1) ≤ WithZero.exp (-(n : ℤ)) →
          p ∈ s → z ∈ V p := by
      by_cases hp : p ∈ s
      · obtain ⟨n, hn, hc⟩ := exists_congruenceBall_le_of_isOpen K p (V p) (hV p hp).1 (hV p hp).2
        exact ⟨n, hn, fun z hz _ ↦ hc z hz⟩
      · exact ⟨1, by decide, fun _ _ h ↦ (hp h).elim⟩
    choose n hn hlocal using localBasis
    let I : Ideal (𝓞 K) := ∏ p ∈ s, p.asIdeal ^ n p
    have hI : I ≠ 0 := Finset.prod_ne_zero_iff.mpr fun p _ ↦ pow_ne_zero _ p.ne_bot
    let m : Modulus K := ⟨I, hI, Set.univ⟩
    have he (p : PV) : m.finiteExponent p = if p ∈ s then n p else 0 :=
      finiteIdeal_exponent_product K s n p
    refine ⟨m, fun x hx ↦ ?_⟩
    obtain ⟨hpos, hzero, hinf⟩ := m.mem_rayIdeleSubgroup_iff.mp hx
    let xf (p : PV) := (x : AdeleRing (𝓞 K) K).2 p
    let xfi (p : PV) := (↑x⁻¹ : AdeleRing (𝓞 K) K).2 p
    have hMul (p : PV) : xf p * xfi p = 1 := congrArg (fun z : AdeleRing (𝓞 K) K ↦ z.2 p) x.val_inv
    have hval (p : PV) : Valued.v (xf p) = 1 := by
      by_cases hp : p ∈ s
      · have hpn : 0 < m.finiteExponent p := by simpa [he p, hp] using hn p
        have h := hpos p hpn
        have hlt : WithZero.exp (-(m.finiteExponent p : ℤ)) < (1 : WithZero (Multiplicative ℤ)) := by
          rw [← WithZero.exp_zero, WithZero.exp_lt_exp]
          omega
        have eq := Valuation.map_eq_of_sub_lt (Valued.v :
          Valuation (p.adicCompletion K) (WithZero (Multiplicative ℤ))) (x := 1) (y := xf p)
        exact eq (by simpa only [map_one] using h.trans_lt hlt) |>.trans (map_one _)
      · exact hzero p (by simp [he p, hp])
    have hinv (p : PV) : Valued.v (xfi p) = 1 := by
      have h := congrArg (fun z : p.adicCompletion K ↦ Valued.v z) (hMul p)
      rwa [Valuation.map_mul, hval p, one_mul, map_one] at h
    let zf (p : PV) : (IntV p)ˣ :=
      { val := ⟨xf p, (HeightOneSpectrum.mem_adicCompletionIntegers _ _ _).mpr (hval p).le⟩
        inv := ⟨xfi p, (HeightOneSpectrum.mem_adicCompletionIntegers _ _ _).mpr (hinv p).le⟩
        val_inv := Subtype.ext (hMul p)
        inv_val := Subtype.ext (show xfi p * xf p = 1 by rw [mul_comm, hMul p]) }
    let za (v : InfinitePlace K) : v.Completionˣ :=
      { val := (x : AdeleRing (𝓞 K) K).1 v
        inv := (↑x⁻¹ : AdeleRing (𝓞 K) K).1 v
        val_inv := congrArg (fun z : AdeleRing (𝓞 K) K ↦ z.1 v) x.val_inv
        inv_val := congrArg (fun z : AdeleRing (𝓞 K) K ↦ z.1 v) x.inv_val }
    have hf : fHom zf ∈ H := by
      apply hVV
      intro p hp
      change p ∈ s at hp
      have hpn : 0 < m.finiteExponent p := by simpa [he p, hp] using hn p
      apply hlocal p _ _ hp
      simpa [he p, hp] using hpos p hpn
    have ha : aHom za ∈ H :=
      hadel za fun v hv ↦ hinf v (Set.mem_univ v) hv
    have hex : aHom za * fHom zf = x := by
      apply Units.ext
      change (((aHom za : IdeleGroup K) : AdeleRing (𝓞 K) K) *
        (fHom zf : AdeleRing (𝓞 K) K)) = (x : AdeleRing (𝓞 K) K)
      apply Prod.ext
      · funext v
        change (x : AdeleRing (𝓞 K) K).1 v * 1 = _
        rw [mul_one]
      · apply DFunLike.ext
        intro p
        change 1 * (x : AdeleRing (𝓞 K) K).2 p = _
        rw [one_mul]
    exact hex ▸ H.mul_mem ha hf
  · rintro ⟨m, hm⟩
    apply Subgroup.isOpen_of_mem_nhds
    exact Filter.mem_of_superset (m.rayIdeleOpenSubgroup_isOpen.mem_nhds m.rayIdeleSubgroup.one_mem) hm

end NumberField
