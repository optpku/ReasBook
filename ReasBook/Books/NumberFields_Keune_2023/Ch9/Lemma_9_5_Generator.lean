/-
Copyright (c) 2026 Yankun Wang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yankun Wang
-/
module

public import Mathlib.Tactic
public import Mathlib.NumberTheory.NumberField.ExistsRamified
public import Mathlib.NumberTheory.RamificationInertia.Unramified
public import Mathlib.NumberTheory.RamificationInertia.Galois
public import Mathlib.FieldTheory.Galois.Abelian
public import Mathlib.RingTheory.Nakayama
public import NumberFields_Keune_2023.Ch9.Lemma_9_2

@[expose] public noncomputable section
open scoped NumberField

open scoped Pointwise

namespace NFUnique

open NumberField

set_option maxHeartbeats 1500000 in
private lemma residueOfPrimeCard (R : Type*) [CommRing R] [Nontrivial R]
    (p : ℕ) (hp : p.Prime) (hcard : Nat.card R = p)
    (hpzero : (p : R) = 0) (y : R) :
    ∃ a : ℤ, y = (a : R) := by
  classical
  haveI : Finite R := Nat.finite_of_card_ne_zero (by
    rw [hcard]
    exact hp.ne_zero)
  letI : Fintype R := Fintype.ofFinite R
  have hchar : ringChar R = p := by
    have hd : ringChar R ∣ p := (ringChar.spec R p).mp hpzero
    rcases (Nat.dvd_prime hp).mp hd with h | h
    · have ho : (1 : R) = 0 := by
        have hh := (ringChar.spec R 1).mpr (by rw [h])
        simpa using hh
      exact (one_ne_zero ho).elim
    · exact h
  let f : Fin p → R := fun i => (i.val : R)
  have hsmall : ∀ i j : Fin p, f i = f j → j.val ≤ i.val → i.val = j.val := by
    intro i j hij hji
    have hz : ((i.val - j.val : ℕ) : R) = 0 := by
      rw [Nat.cast_sub hji]
      exact sub_eq_zero.mpr hij
    have hd := (ringChar.spec R (i.val - j.val)).mp hz
    rw [hchar] at hd
    by_contra hne
    have hpos : 0 < i.val - j.val := by omega
    have hle := Nat.le_of_dvd hpos hd
    have hi := i.isLt
    omega
  have hinj : Function.Injective f := by
    intro i j hij
    apply Fin.ext
    rcases le_total j.val i.val with h | h
    · exact hsmall i j hij h
    · exact (hsmall j i hij.symm h).symm
  have hc : Fintype.card (Fin p) = Fintype.card R := by
    rw [Fintype.card_fin, ← Nat.card_eq_fintype_card, hcard]
  have hs := ((Fintype.bijective_iff_injective_and_card f).mpr ⟨hinj,hc⟩).2
  obtain ⟨i, hy⟩ := hs y
  refine ⟨(i.val : ℤ), ?_⟩
  simpa [f] using hy.symm

set_option maxHeartbeats 1500000 in
private lemma primeNormSpanSupSquare (L : Type*) [Field L] [NumberField L]
    (p : ℕ) (hp : p.Prime) (Q : Ideal (𝓞 L))
    (hn : Ideal.absNorm Q = p) (x : 𝓞 L)
    (hx : x ∈ Q) (hx2 : x ∉ Q ^ 2) :
    Ideal.span ({x} : Set (𝓞 L)) ⊔ Q ^ 2 = Q := by
  let X : Ideal (𝓞 L) := Ideal.span ({x} : Set (𝓞 L))
  let J : Ideal (𝓞 L) := X ⊔ Q ^ 2
  have hX : X ≤ Q := (Ideal.span_singleton_le_iff_mem Q).mpr hx
  have hsq : Q ^ 2 ≤ Q := by
    rw [pow_two]
    exact Ideal.mul_le.mpr (fun a _ b hb => Q.mul_mem_left a hb)
  have hJ : J ≤ Q := sup_le hX hsq
  have hJ2 : Q ^ 2 ≤ J := le_sup_right
  obtain ⟨D, hD⟩ := Ideal.dvd_iff_le.mpr hJ
  obtain ⟨E, hE⟩ := Ideal.dvd_iff_le.mpr hJ2
  have hnorm : p * p = p * (Ideal.absNorm D * Ideal.absNorm E) := by
    calc
      p * p = Ideal.absNorm (Q ^ 2) := by
        rw [map_pow, hn, pow_two]
      _ = Ideal.absNorm (Q * D * E) := by rw [hE, hD]
      _ = p * (Ideal.absNorm D * Ideal.absNorm E) := by
        rw [map_mul, map_mul, hn, mul_assoc]
  have hprod : p = Ideal.absNorm D * Ideal.absNorm E :=
    Nat.eq_of_mul_eq_mul_left hp.pos hnorm
  have hd : Ideal.absNorm D ∣ p := ⟨Ideal.absNorm E, hprod⟩
  rcases (Nat.dvd_prime hp).mp hd with hd1 | hdp
  · have hDt : D = ⊤ := Ideal.absNorm_eq_one_iff.mp hd1
    change J = Q
    rw [hD, hDt, Ideal.mul_top]
  · have he1 : Ideal.absNorm E = 1 := by
      rw [hdp] at hprod
      apply Nat.eq_of_mul_eq_mul_left hp.pos
      rw [mul_one]
      exact hprod.symm
    have hEt : E = ⊤ := Ideal.absNorm_eq_one_iff.mp he1
    have heq : Q ^ 2 = J := by
      rw [hE, hEt, Ideal.mul_top]
    have hxJ : x ∈ J := by
      have hxX : x ∈ X := Ideal.subset_span (Set.mem_singleton x)
      exact (show X ≤ J from le_sup_left) hxX
    exact (hx2 (heq.symm ▸ hxJ)).elim

set_option maxHeartbeats 1500000 in
private lemma spanSupHigherPower (R : Type*) [CommRing R]
    (X Q : Ideal R) (hbase : X ⊔ Q ^ 2 = Q)
    (e : ℕ) (he : 0 < e) : Q ≤ X ⊔ Q ^ e := by
  obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero he.ne'
  induction n with
  | zero =>
      simpa using (show Q ≤ X ⊔ Q from le_sup_right)
  | succ n ih =>
      apply (ih (Nat.succ_pos n)).trans
      refine sup_le le_sup_left ?_
      calc
        Q ^ (n + 1) = Q ^ n * (X ⊔ Q ^ 2) := by
          rw [hbase, pow_succ]
        _ = Q ^ n * X ⊔ Q ^ n * Q ^ 2 := by rw [Ideal.mul_sup]
        _ ≤ X ⊔ Q ^ (n + 1 + 1) := by
          apply sup_le_sup
          · exact Ideal.mul_le.mpr (fun a _ b hb => X.mul_mem_left a hb)
          · rw [← pow_add]

set_option maxHeartbeats 1500000 in
lemma localGenerator (L : Type*) [Field L] [NumberField L]
    (p : ℕ) [Fact p.Prime] (Q : Ideal (𝓞 L)) [Q.IsMaximal]
    (hn : Ideal.absNorm Q = p) (e : ℕ) (he : 0 < e)
    (hQ : Ideal.span ({(p : 𝓞 L)} : Set (𝓞 L)) = Q ^ e)
    (x : 𝓞 L) (hx : x ∈ Q) (hx2 : x ∉ Q ^ 2) :
    ∃ r : ℤ, (r : 𝓞 L) ∉ Q ∧ ∀ y : 𝓞 L,
      (r : 𝓞 L) * y ∈ Algebra.adjoin ℤ ({x} : Set (𝓞 L)) := by
  classical
  have hp : p.Prime := Fact.out
  have hpQ : (p : 𝓞 L) ∈ Q := by
    have hm : (p : 𝓞 L) ∈ Q ^ e := by
      rw [← hQ]
      exact Ideal.subset_span (Set.mem_singleton _)
    obtain ⟨k, hk⟩ := Nat.exists_eq_succ_of_ne_zero he.ne'
    rw [hk, pow_succ] at hm
    exact (show Q ^ k * Q ≤ Q from
      Ideal.mul_le.mpr (fun a _ b hb => Q.mul_mem_left a hb)) hm
  have hcard : Nat.card (𝓞 L ⧸ Q) = p := by
    exact hn
  have hpzero : (p : 𝓞 L ⧸ Q) = 0 := by
    have h := Ideal.Quotient.eq_zero_iff_mem.mpr hpQ
    simpa using h
  have hres : ∀ y : 𝓞 L, ∃ a : ℤ, y - (a : 𝓞 L) ∈ Q := by
    intro y
    obtain ⟨a, ha⟩ := residueOfPrimeCard (𝓞 L ⧸ Q) p hp hcard hpzero
      (Ideal.Quotient.mk Q y)
    refine ⟨a, Ideal.Quotient.eq_zero_iff_mem.mp ?_⟩
    rw [map_sub, map_intCast, ha, sub_self]
  have hbase := primeNormSpanSupSquare L p hp Q hn x hx hx2
  have hspan := spanSupHigherPower (𝓞 L)
    (Ideal.span ({x} : Set (𝓞 L))) Q hbase e he
  let A : Subalgebra ℤ (𝓞 L) := Algebra.adjoin ℤ ({x} : Set (𝓞 L))
  have hxA : x ∈ A := Algebra.subset_adjoin (Set.mem_singleton x)
  have hstep : ∀ n : ℕ, ∀ y : 𝓞 L, ∃ a : 𝓞 L,
      a ∈ A ∧ y - a ∈ Q ^ n ⊔ Q ^ e := by
    intro n
    induction n with
    | zero =>
        intro y
        exact ⟨0, A.zero_mem, by simp⟩
    | succ n ih =>
        intro y
        obtain ⟨c, hc⟩ := hres y
        obtain ⟨u, hu, z, hz, huz⟩ := Submodule.mem_sup.mp (hspan hc)
        obtain ⟨b, rfl⟩ := Ideal.mem_span_singleton.mp hu
        obtain ⟨a, ha, hba⟩ := ih b
        obtain ⟨v, hv, w, hw, hvw⟩ := Submodule.mem_sup.mp hba
        have hcA : (c : 𝓞 L) ∈ A := by
          simpa using A.algebraMap_mem c
        refine ⟨(c : 𝓞 L) + x * a, A.add_mem hcA (A.mul_mem hxA ha), ?_⟩
        apply Submodule.mem_sup.mpr
        refine ⟨x * v, ?_, x * w + z, ?_, ?_⟩
        · rw [pow_succ']
          exact Ideal.mul_mem_mul hx hv
        · exact (Q ^ e).add_mem ((Q ^ e).mul_mem_left x hw) hz
        · calc
            x * v + (x * w + z) = x * (v + w) + z := by ring
            _ = x * (b - a) + z := by rw [hvw]
            _ = y - ((c : 𝓞 L) + x * a) := by
              linear_combination huz
  have happ : ∀ y : 𝓞 L, ∃ a : 𝓞 L, a ∈ A ∧ y - a ∈ Q ^ e := by
    intro y
    obtain ⟨a, ha, hya⟩ := hstep e y
    exact ⟨a, ha, by simpa using hya⟩
  let I : Ideal ℤ := Ideal.span ({(p : ℤ)} : Set ℤ)
  let P : Submodule ℤ (𝓞 L) := ⊤
  have hle : P ≤ A.toSubmodule ⊔ I • P := by
    intro y _
    obtain ⟨a, ha, hva⟩ := happ y
    rw [← hQ] at hva
    obtain ⟨b, hb⟩ := Ideal.mem_span_singleton.mp hva
    apply Submodule.mem_sup.mpr
    refine ⟨a, ha, y - a, ?_, by abel⟩
    rw [hb]
    have hpI : (p : ℤ) ∈ I := Ideal.subset_span (Set.mem_singleton _)
    have hbP : b ∈ P := Submodule.mem_top
    have hs : (p : ℤ) • b ∈ I • P := Submodule.smul_mem_smul hpI hbP
    simpa only [zsmul_eq_mul, Int.cast_natCast] using hs
  have hfg : P.FG := Module.Finite.fg_top
  obtain ⟨r, hr, hrA⟩ :=
    Submodule.exists_sub_one_mem_and_smul_le_of_fg_of_le_sup
      (I := I) (N := A.toSubmodule) (N' := P) (P := P)
      hfg le_rfl hle
  refine ⟨r, ?_, ?_⟩
  · have hrs : ((r - 1 : ℤ) : 𝓞 L) ∈ Q := by
      obtain ⟨k, hk⟩ := Ideal.mem_span_singleton.mp hr
      rw [hk, Int.cast_mul, Int.cast_natCast, mul_comm]
      exact Q.mul_mem_left _ hpQ
    rw [Int.cast_sub, Int.cast_one] at hrs
    intro hrQ
    have ho : (1 : 𝓞 L) ∈ Q := by
      simpa using Q.sub_mem hrQ hrs
    have hz : (1 : 𝓞 L ⧸ Q) = 0 := by
      simpa using (Ideal.Quotient.eq_zero_iff_mem.mpr ho)
    exact one_ne_zero hz
  · intro y
    have hy : y ∈ P := Submodule.mem_top
    have hsm : r • y ∈ r • P := by
      exact ⟨y, hy, rfl⟩
    have ha : r • y ∈ A.toSubmodule := hrA hsm
    change r • y ∈ A at ha
    simpa only [zsmul_eq_mul] using ha
end NFUnique

open scoped NumberField

namespace NFUnique

open Polynomial

set_option maxHeartbeats 1500000 in
private lemma prodLinear_dvd {K : Type*} [Field K]
    {ι : Type*} [DecidableEq ι] (s : Finset ι) (f : ι → K)
    (hf : Function.Injective f) (p : K[X])
    (hp : ∀ a ∈ s, p.eval (f a) = 0) :
    (∏ a ∈ s, (X - C (f a))) ∣ p := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
      obtain ⟨q, hq⟩ := ih (fun b hb => hp b (Finset.mem_insert_of_mem hb))
      have hn : (∏ b ∈ s, (X - C (f b))).eval (f a) ≠ 0 := by
        change evalRingHom (f a) (∏ b ∈ s, (X - C (f b))) ≠ 0
        rw [map_prod]
        apply Finset.prod_ne_zero_iff.mpr
        intro b hb
        change (X - C (f b)).eval (f a) ≠ 0
        rw [eval_sub, eval_X, eval_C]
        exact sub_ne_zero.mpr (fun hab => ha (hf hab ▸ hb))
      have hz := hp a (Finset.mem_insert_self a s)
      rw [hq, eval_mul] at hz
      have hd : (X - C (f a)) ∣ q := by
        apply dvd_iff_isRoot.mpr
        exact (mul_eq_zero.mp hz).resolve_left hn
      rw [Finset.prod_insert ha, hq, mul_comm (X - C (f a))]
      exact mul_dvd_mul_left _ hd

set_option maxHeartbeats 1500000 in
private lemma prodLinear_monic_degree {K : Type*} [Field K]
    {ι : Type*} [DecidableEq ι] (s : Finset ι) (f : ι → K) :
    (∏ a ∈ s, (X - C (f a))).Monic ∧
      (∏ a ∈ s, (X - C (f a))).natDegree = s.card := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
      rw [Finset.prod_insert ha, Finset.card_insert_of_notMem ha]
      constructor
      · exact (monic_X_sub_C (f a)).mul ih.1
      · rw [natDegree_mul (monic_X_sub_C (f a)).ne_zero ih.1.ne_zero,
          natDegree_X_sub_C, ih.2, Nat.add_comm]

set_option maxHeartbeats 1500000 in
private lemma primitive_aut_injective (K E : Type*) [Field K] [Field E]
    [Algebra K E] (y : E)
    (hy : Algebra.adjoin K ({y} : Set E) = ⊤) :
    Function.Injective (fun σ : Gal(E/K) => σ y) := by
  intro σ τ he
  apply AlgEquiv.ext
  intro z
  have hz : z ∈ Algebra.adjoin K ({y} : Set E) := by
    rw [hy]
    exact Algebra.mem_top
  induction hz using Algebra.adjoin_induction with
  | mem w hw =>
      obtain rfl := Set.mem_singleton_iff.mp hw
      exact he
  | algebraMap r =>
      rw [AlgEquiv.commutes, AlgEquiv.commutes]
  | add u v _ _ hu hv =>
      rw [map_add, map_add, hu, hv]
  | mul u v _ _ hu hv =>
      rw [map_mul, map_mul, hu, hv]

set_option maxHeartbeats 1500000 in
open scoped Classical in
private lemma primitive_minpoly_product (K E : Type*) [Field K] [Field E]
    [Algebra K E] [FiniteDimensional K E] [IsGalois K E]
    (y : E) (hy : Algebra.adjoin K ({y} : Set E) = ⊤) :
    (minpoly K y).map (algebraMap K E) =
      ∏ σ ∈ (Finset.univ : Finset Gal(E/K)), (X - C (σ y)) := by
  classical
  have hi : IsIntegral K y := Algebra.IsIntegral.isIntegral y
  have hinj : Function.Injective (fun σ : Gal(E/K) => σ y) :=
    primitive_aut_injective K E y hy
  have hdeg : (minpoly K y).natDegree = Module.finrank K E := by
    calc
      (minpoly K y).natDegree = (Algebra.adjoin.powerBasis hi).dim := rfl
      _ = Module.finrank K (Algebra.adjoin K ({y} : Set E)) :=
        (Algebra.adjoin.powerBasis hi).finrank.symm
      _ = Module.finrank K E := by
        rw [hy]
        exact (Subalgebra.topEquiv : (⊤ : Subalgebra K E) ≃ₐ[K] E).toLinearEquiv.finrank_eq
  have hd : (∏ σ ∈ (Finset.univ : Finset Gal(E/K)), (X - C (σ y))) ∣
      (minpoly K y).map (algebraMap K E) := by
    apply prodLinear_dvd Finset.univ (fun σ : Gal(E/K) => σ y) hinj
    intro σ _
    rw [eval_map_algebraMap]
    change aeval (σ.toAlgHom y) (minpoly K y) = 0
    rw [aeval_algHom_apply, minpoly.aeval, map_zero]
  have hm := prodLinear_monic_degree
    (Finset.univ : Finset Gal(E/K)) (fun σ : Gal(E/K) => σ y)
  apply eq_of_monic_of_dvd_of_natDegree_le hm.1
    ((minpoly.monic hi).map (algebraMap K E)) hd
  rw [(minpoly.monic hi).natDegree_map, hm.2, Finset.card_univ,
    hdeg, ← Nat.card_eq_fintype_card, IsGalois.card_aut_eq_finrank K E]

set_option maxHeartbeats 1500000 in
private lemma eval_derivative_prodLinear {K : Type*} [Field K]
    {ι : Type*} [Fintype ι] [DecidableEq ι] (f : ι → K) (a : ι) :
    (derivative (∏ b ∈ (Finset.univ : Finset ι), (X - C (f b)))).eval (f a) =
      ∏ b ∈ (Finset.univ : Finset ι).erase a, (f a - f b) := by
  classical
  let e : K[X] →+* K := evalRingHom (f a)
  have he (b : ι) : e (X - C (f b)) = f a - f b := by
    change (X - C (f b)).eval (f a) = f a - f b
    rw [eval_sub, eval_X, eval_C]
  change e (derivative (∏ b ∈ (Finset.univ : Finset ι), (X - C (f b)))) = _
  rw [derivative_prod_finset, map_sum]
  simp only [map_prod, he, derivative_sub, derivative_X,
    derivative_C, sub_zero, mul_one]
  rw [Finset.sum_eq_single a]
  · intro b _ hba
    apply Finset.prod_eq_zero (Finset.mem_erase.mpr
      ⟨Ne.symm hba, Finset.mem_univ a⟩)
    exact sub_self _
  · intro ha
    exact False.elim (ha (Finset.mem_univ a))

set_option maxHeartbeats 1500000 in
open scoped Classical in
lemma derivProd (L : Type*) [Field L] [NumberField L]
    (F : IntermediateField ℚ L) [IsGalois F L] (x : 𝓞 L)
    (h : Algebra.adjoin F ({(x : L)} : Set L) = ⊤) :
    Polynomial.aeval x (Polynomial.derivative (minpoly (𝓞 F) x)) =
      ∏ σ ∈ (Finset.univ : Finset Gal(L/F)).erase 1, (x - σ • x) := by
  classical
  let i : 𝓞 L →ₐ[𝓞 F] L := IsScalarTower.toAlgHom (𝓞 F) (𝓞 L) L
  have hi : Function.Injective i := by
    intro a b hab
    exact Subtype.ext hab
  have hx : IsIntegral (𝓞 F) (x : L) := x.property.tower_top
  have hfrac : (minpoly (𝓞 F) (x : L)).map (algebraMap (𝓞 F) F) =
      minpoly F (x : L) := by
    have he := minpoly.isIntegrallyClosed_eq_field_fractions' F hx
    first | exact he | exact he.symm
  have hmap : (minpoly (𝓞 F) x).map (algebraMap (𝓞 F) L) =
      ∏ σ ∈ (Finset.univ : Finset Gal(L/F)), (X - C (σ (x : L))) := by
    rw [← minpoly.algHom_eq i hi x]
    change (minpoly (𝓞 F) (x : L)).map (algebraMap (𝓞 F) L) = _
    rw [IsScalarTower.algebraMap_eq (𝓞 F) F L, ← Polynomial.map_map,
      hfrac, primitive_minpoly_product F L (x : L) h]
  apply hi
  rw [← Polynomial.aeval_algHom_apply, ← Polynomial.eval_map_algebraMap,
    ← Polynomial.derivative_map, hmap, map_prod i]
  change (Polynomial.derivative
    (∏ σ ∈ (Finset.univ : Finset Gal(L/F)),
      (X - C (σ (x : L))))).eval (x : L) = _
  calc
    _ = ∏ σ ∈ (Finset.univ : Finset Gal(L/F)).erase 1,
          ((x : L) - σ (x : L)) := by
      simpa only [AlgEquiv.one_apply] using
        (eval_derivative_prodLinear (fun σ : Gal(L/F) => σ (x : L)) 1)
    _ = ∏ σ ∈ (Finset.univ : Finset Gal(L/F)).erase 1,
          i (x - σ • x) := by
      apply Finset.prod_congr rfl
      intro σ _
      rw [map_sub]
      rfl

end NFUnique
