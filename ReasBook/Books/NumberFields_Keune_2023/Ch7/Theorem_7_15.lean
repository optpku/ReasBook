/-
Copyright (c) 2026 Yankun Wang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yankun Wang
-/
module

public import Mathlib.RingTheory.DedekindDomain.Factorization
public import Mathlib.RingTheory.DedekindDomain.IntegralClosure
public import Mathlib.RingTheory.Flat.TorsionFree
public import Mathlib.FieldTheory.Separable
public import Mathlib.NumberTheory.KummerDedekind
public import Mathlib.RingTheory.Conductor
public import Mathlib.RingTheory.DedekindDomain.Ideal.Lemmas
public import Mathlib.RingTheory.Ideal.Over
public import Mathlib.RingTheory.Localization.AtPrime.Basic
public import Mathlib.RingTheory.RamificationInertia.Inertia
public import Mathlib.RingTheory.RamificationInertia.Ramification

/-! # Theorem 7.12 · Keune, *Number Fields* -/

@[expose] public section

noncomputable section

section
open Algebra

namespace KummerDedekindLocal

universe u v w z

/-- Clear a denominator in a singly generated algebra over `Rₚ`.
The denominator is recorded as an element of `p.primeCompl`. -/
lemma clear_adjoin_denominator
    {R : Type u} {S : Type v} {L : Type w}
    [CommRing R] [CommRing S] [Field L]
    [Algebra R S] [Algebra R L] [Algebra S L]
    [IsScalarTower R S L]
    (p : Ideal R) [p.IsPrime]
    [Algebra (Localization.AtPrime p) L]
    [IsScalarTower R (Localization.AtPrime p) L]
    (θ : S) {x : L}
    (hx : x ∈ Algebra.adjoin (Localization.AtPrime p)
      ({algebraMap S L θ} : Set L)) :
    ∃ d : p.primeCompl, ∃ y : S,
      y ∈ Algebra.adjoin R ({θ} : Set S) ∧
      algebraMap S L y = algebraMap R L (d : R) * x := by
  induction hx using Algebra.adjoin_induction with
  | mem x hx =>
      rw [Set.mem_singleton_iff] at hx
      subst x
      refine ⟨1, θ, Algebra.subset_adjoin (Set.mem_singleton θ), ?_⟩
      simp
  | algebraMap r =>
      obtain ⟨⟨a, d⟩, hd⟩ := IsLocalization.surj p.primeCompl r
      refine ⟨d, algebraMap R S a,
        (Algebra.adjoin R ({θ} : Set S)).algebraMap_mem a, ?_⟩
      change r * algebraMap R (Localization.AtPrime p) (d : R) =
        algebraMap R (Localization.AtPrime p) a at hd
      rw [← IsScalarTower.algebraMap_apply R S L,
        IsScalarTower.algebraMap_apply R (Localization.AtPrime p) L a,
        ← hd, map_mul,
        ← IsScalarTower.algebraMap_apply R (Localization.AtPrime p) L,
        mul_comm]
  | add x y _ _ ihx ihy =>
      obtain ⟨a, u, hu, eu⟩ := ihx
      obtain ⟨b, v, hv, ev⟩ := ihy
      let A := Algebra.adjoin R ({θ} : Set S)
      refine ⟨a * b,
        algebraMap R S (b : R) * u + algebraMap R S (a : R) * v,
        add_mem (mul_mem (A.algebraMap_mem _) hu)
          (mul_mem (A.algebraMap_mem _) hv), ?_⟩
      simp only [Submonoid.coe_mul, map_add, map_mul,
        ← IsScalarTower.algebraMap_apply R S L, eu, ev]
      ring
  | mul x y _ _ ihx ihy =>
      obtain ⟨a, u, hu, eu⟩ := ihx
      obtain ⟨b, v, hv, ev⟩ := ihy
      refine ⟨a * b, u * v, mul_mem hu hv, ?_⟩
      simp only [Submonoid.coe_mul, map_mul, eu, ev]
      ring

open scoped Classical in
/-- A finite set admits a common denominator outside `p`. -/
lemma common_denominator
    {R : Type u} {S : Type v}
    [CommRing R] [CommRing S] [Algebra R S]
    (p : Ideal R) [p.IsPrime] (A : Subalgebra R S)
    (h : ∀ x : S, ∃ d : p.primeCompl, (d : R) • x ∈ A)
    (t : Finset S) :
    ∃ d : p.primeCompl, ∀ x ∈ t, (d : R) • x ∈ A := by
  classical
  have scale (a : R) {x : S} (hx : x ∈ A) : a • x ∈ A := by
    rw [Algebra.smul_def]
    exact mul_mem (A.algebraMap_mem a) hx
  induction t using Finset.induction_on with
  | empty =>
      exact ⟨1, by simp⟩
  | @insert x t _ ih =>
      obtain ⟨a, ha⟩ := h x
      obtain ⟨b, hb⟩ := ih
      refine ⟨a * b, ?_⟩
      intro y hy
      rw [Submonoid.coe_mul, mul_smul]
      rcases Finset.mem_insert.mp hy with rfl | hy
      · rw [smul_comm]
        exact scale _ ha
      · exact scale _ (hb y hy)

/-- Extend the common-denominator property from a finite generating
set to the entire module. -/
lemma common_denominator_of_finite
    {R : Type u} {S : Type v}
    [CommRing R] [CommRing S] [Algebra R S]
    [Module.Finite R S]
    (p : Ideal R) [p.IsPrime] (A : Subalgebra R S)
    (h : ∀ x : S, ∃ d : p.primeCompl, (d : R) • x ∈ A) :
    ∃ d : p.primeCompl, ∀ x : S, (d : R) • x ∈ A := by
  have hfg : (⊤ : Submodule R S).FG := Module.Finite.fg_top
  obtain ⟨t, ht⟩ := hfg
  obtain ⟨d, hd⟩ := common_denominator p A h t
  refine ⟨d, ?_⟩
  intro x
  have hx : x ∈ Submodule.span R (↑t : Set S) := by
    rw [ht]
    exact Submodule.mem_top
  induction hx using Submodule.span_induction with
  | mem x hx => exact hd x hx
  | zero =>
      rw [smul_zero]
      exact zero_mem _
  | add x y _ _ ihx ihy =>
      rw [smul_add]
      exact add_mem ihx ihy
  | smul a x _ ih =>
      rw [smul_comm, Algebra.smul_def]
      exact mul_mem (A.algebraMap_mem a) ih

/-- The local monogenicity criterion for the conductor, in its
module-finite form. -/
lemma conductor_sup_eq_top_of_finite
    {R : Type u} {S : Type v} {L : Type w}
    [CommRing R] [CommRing S] [Field L]
    [Algebra R S] [Algebra R L] [Algebra S L]
    [IsScalarTower R S L] [IsIntegralClosure S R L]
    [Module.Finite R S]
    (θ : S) (p : Ideal R) [hp : p.IsMaximal]
    [Algebra (Localization.AtPrime p) L]
    [IsScalarTower R (Localization.AtPrime p) L]
    (hlocal : Algebra.adjoin (Localization.AtPrime p)
        ({algebraMap S L θ} : Set L) =
      integralClosure (Localization.AtPrime p) L) :
    (conductor R θ).comap (algebraMap R S) ⊔ p = ⊤ := by
  let A := Algebra.adjoin R ({θ} : Set S)
  obtain ⟨hinj, hint⟩ := (inferInstance : IsIntegralClosure S R L)
  have hclear (x : S) : ∃ d : p.primeCompl, (d : R) • x ∈ A := by
    have hi : IsIntegral R (algebraMap S L x) :=
      (@hint (algebraMap S L x)).mpr ⟨x, rfl⟩
    have hx : algebraMap S L x ∈
        Algebra.adjoin (Localization.AtPrime p)
          ({algebraMap S L θ} : Set L) := by
      rw [hlocal]
      change IsIntegral (Localization.AtPrime p) (algebraMap S L x)
      exact hi.tower_top
    obtain ⟨d, y, hy, ey⟩ := clear_adjoin_denominator p θ hx
    refine ⟨d, ?_⟩
    have he : (d : R) • x = y := by
      apply hinj
      rw [Algebra.smul_def, map_mul,
        ← IsScalarTower.algebraMap_apply R S L, ey]
    rw [he]
    exact hy
  obtain ⟨d, hd⟩ := common_denominator_of_finite p A hclear
  have hdmem : (d : R) ∈ (conductor R θ).comap (algebraMap R S) := by
    change algebraMap R S (d : R) ∈ conductor R θ
    intro x
    simpa only [A, Algebra.smul_def, mul_comm] using hd x
  by_contra hne
  have heq : p = (conductor R θ).comap (algebraMap R S) ⊔ p :=
    hp.eq_of_le hne le_sup_right
  have hle : (conductor R θ).comap (algebraMap R S) ≤ p :=
    le_sup_left.trans heq.ge
  exact d.property (hle hdmem)

end KummerDedekindLocal
end

universe u v w x

open Ideal Polynomial UniqueFactorizationMonoid
open scoped BigOperators

namespace KummerDedekind

section

variable {R : Type u} {K : Type v} {L : Type w} {S : Type x}
  [CommRing R] [instIsDedekindDomain : IsDedekindDomain R]
  [Field K] [Algebra R K] [instIsFractionRing : IsFractionRing R K]
  [Field L] [Algebra K L] [Algebra R L] [instIsScalarTowerRK : IsScalarTower R K L]
  [instFiniteDimensional : FiniteDimensional K L] [instIsSeparable : Algebra.IsSeparable K L]
  [CommRing S] [instIsDedekindDomainS : IsDedekindDomain S]
  [Algebra R S] [instIsTorsionFree : Module.IsTorsionFree R S] [Algebra S L]
  [instIsScalarTowerRS : IsScalarTower R S L]
  [instIsIntegralClosure : IsIntegralClosure S R L]

-- The standing setup of §7.12: `R` is a Dedekind domain with `K = Frac R`, `L : K` is a finite
-- separable extension, and `S` is the integral closure of `R` in `L`. Most of these hypotheses do
-- not occur in the types of the clauses below, so `include` keeps the whole setup in the
-- statements as well, which is this chapter's convention for the standing hypotheses; without it
-- Lean would silently drop them and the statements would no longer be faithful to the source.
include instIsDedekindDomain instIsFractionRing instIsScalarTowerRK instFiniteDimensional
  instIsSeparable instIsDedekindDomainS instIsScalarTowerRS instIsIntegralClosure

theorem span_aeval_mem_primesOver_and_isMaximal (x : S) (hgen : Algebra.adjoin K ({algebraMap S L x} : Set L) = ⊤)
    (I : Ideal R) (hI : I.IsMaximal) (hI' : I ≠ ⊥)
    (hx : (conductor R x).comap (algebraMap R S) ⊔ I = ⊤) (g : R[X])
    (hg : Ideal.span (I.map (algebraMap R S) ∪ {aeval x g}) ∈ normalizedFactors (I.map (algebraMap R S))) :
    (Ideal.span (I.map (algebraMap R S) ∪ {aeval x g})).IsMaximal ∧
      (Ideal.span (I.map (algebraMap R S) ∪ {aeval x g})).LiesOver I := by
  classical
  generalize hP : Ideal.span (I.map (algebraMap R S) ∪ {aeval x g}) = P at hg ⊢
  have hp : Prime P := UniqueFactorizationMonoid.prime_of_normalized_factor _ hg
  have hne : P ≠ ⊥ := hp.ne_zero
  haveI hpr : P.IsPrime := by
    refine ⟨?_, ?_⟩
    · intro h
      apply hp.not_unit
      rw [h, ← Ideal.one_eq_top]
      exact isUnit_one
    · intro a b hab
      have hd : P ∣ Ideal.span ({a} : Set S) * Ideal.span ({b} : Set S) := by
        rw [Ideal.span_singleton_mul_span_singleton, Ideal.dvd_iff_le, Ideal.span_singleton_le_iff_mem]
        exact hab
      simpa only [Ideal.dvd_iff_le, Ideal.span_singleton_le_iff_mem] using hp.dvd_or_dvd hd
  have hle : I ≤ P.comap (algebraMap R S) := by
    apply Ideal.map_le_iff_le_comap.mp
    rw [← hP]
    intro y hy
    exact Ideal.subset_span (Or.inl hy)
  have hc : (P.comap (algebraMap R S)).IsPrime := inferInstance
  have he : I = P.under R := hI.eq_of_le hc.ne_top hle
  constructor
  · exact Ring.DimensionLEOne.maximalOfPrime hne hpr
  · exact ⟨he⟩

theorem map_ideal_eq_prod_ramificationIdx (x : S) (hgen : Algebra.adjoin K ({algebraMap S L x} : Set L) = ⊤)
    (I : Ideal R) (hI : I.IsMaximal) (hI' : I ≠ ⊥)
    (hx : (conductor R x).comap (algebraMap R S) ⊔ I = ⊤) :
    Ideal.map (algebraMap R S) I =
      ∏ Q ∈ (normalizedFactors (Ideal.map (algebraMap R S) I)).toFinset,
        Q ^ Q.ramificationIdx R := by
  classical
  letI : I.IsMaximal := hI
  letI : Algebra.IsIntegral R S := IsIntegralClosure.isIntegral_algebra R L
  have h := Ideal.map_algebraMap_eq_finsetProd_pow (R := S) hI'
  refine h.trans ?_
  apply Finset.prod_congr
  · ext Q
    simp only [Set.mem_toFinset, Multiset.mem_toFinset]
    exact Ideal.mem_primesOver_iff_mem_normalizedFactors S hI'
  · intro Q hQ; rfl

theorem inertiaDeg_eq_natDegree_map (x : S) (hgen : Algebra.adjoin K ({algebraMap S L x} : Set L) = ⊤)
    (I : Ideal R) (hI : I.IsMaximal) (hI' : I ≠ ⊥)
    (hx : (conductor R x).comap (algebraMap R S) ⊔ I = ⊤) (g : R[X]) (hmonic : g.Monic)
    (hirr : Irreducible (g.map (Ideal.Quotient.mk I)))
    (hfactor : g.map (Ideal.Quotient.mk I) ∣ (minpoly R x).map (Ideal.Quotient.mk I))
    (hg : Ideal.span (I.map (algebraMap R S) ∪ {aeval x g}) ∈ normalizedFactors (I.map (algebraMap R S))) :
    (Ideal.span (I.map (algebraMap R S) ∪ {aeval x g})).inertiaDeg R =
      (g.map (Ideal.Quotient.mk I)).natDegree := by
  have hpair := KummerDedekind.span_aeval_mem_primesOver_and_isMaximal
    (K := K) (L := L) x hgen I hI hI' hx g hg
  have hmem : aeval x g ∈ Ideal.span (I.map (algebraMap R S) ∪ {aeval x g}) :=
    Ideal.subset_span (Or.inr (Set.mem_singleton _))
  generalize Ideal.span (I.map (algebraMap R S) ∪ {aeval x g}) = P at hpair hmem ⊢
  haveI hmax : P.IsMaximal := hpair.1
  haveI hover : P.LiesOver I := hpair.2
  have hunder : I = P.under R := Ideal.over_def P I
  subst I
  letI : (P.under R).IsMaximal := hI
  letI : Field (R ⧸ P.under R) := Ideal.Quotient.field _
  letI : Field (S ⧸ P) := Ideal.Quotient.field _
  have hmk (r : R) :
      algebraMap (R ⧸ P.under R) (S ⧸ P) (Ideal.Quotient.mk (P.under R) r) =
        Ideal.Quotient.mk P (algebraMap R S r) := by
    rfl
  have heval (f : R[X]) :
      aeval (Ideal.Quotient.mk P x) (f.map (Ideal.Quotient.mk (P.under R))) =
        Ideal.Quotient.mk P (aeval x f) := by
    induction f using Polynomial.induction_on' with
    | add p q hp hq => simp [hp, hq]
    | monomial n r =>
      rw [← Polynomial.C_mul_X_pow_eq_monomial]
      simp [hmk]
  have hroot : aeval (Ideal.Quotient.mk P x)
      (g.map (Ideal.Quotient.mk (P.under R))) = 0 := by
    rw [heval]
    exact Ideal.Quotient.eq_zero_iff_mem.mpr hmem
  have hmo := hmonic.map (Ideal.Quotient.mk (P.under R))
  have hy : IsIntegral (R ⧸ P.under R) (Ideal.Quotient.mk P x) :=
    ⟨_, hmo, hroot⟩
  have htop : Algebra.adjoin (R ⧸ P.under R)
      ({Ideal.Quotient.mk P x} : Set (S ⧸ P)) = ⊤ := by
    rw [Algebra.adjoin_singleton_eq_range_aeval]
    apply top_unique
    intro z _
    obtain ⟨s, rfl⟩ := Ideal.Quotient.mk_surjective z
    have h1 : (1 : R) ∈ (conductor R x).comap (algebraMap R S) ⊔ P.under R := by
      rw [hx]
      simp
    obtain ⟨a, ha, b, hb, hab⟩ := Submodule.mem_sup.mp h1
    have hb0 : Ideal.Quotient.mk P (algebraMap R S b) = 0 :=
      Ideal.Quotient.eq_zero_iff_mem.mpr hb
    have ha1 : Ideal.Quotient.mk P (algebraMap R S a) = 1 := by
      simpa only [_root_.map_add, hb0, add_zero, _root_.map_one] using
        congrArg (fun r : R => Ideal.Quotient.mk P (algebraMap R S r)) hab
    have hac : algebraMap R S a ∈ conductor R x := ha
    have hs : algebraMap R S a * s ∈ Algebra.adjoin R ({x} : Set S) := hac s
    rw [Algebra.adjoin_singleton_eq_range_aeval] at hs
    obtain ⟨f, hf⟩ := hs
    refine ⟨f.map (Ideal.Quotient.mk (P.under R)), ?_⟩
    change aeval (Ideal.Quotient.mk P x) (f.map (Ideal.Quotient.mk (P.under R))) = _
    change aeval x f = _ at hf
    rw [heval, hf, _root_.map_mul, ha1, one_mul]
  have hmin : minpoly (R ⧸ P.under R) (Ideal.Quotient.mk P x) =
      g.map (Ideal.Quotient.mk (P.under R)) := by
    symm
    apply minpoly.eq_of_irreducible_of_monic <;> assumption
  have hdim := (Algebra.adjoin.powerBasis' hy).finrank
  rw [Algebra.adjoin.powerBasis'_dim, htop] at hdim
  let e : (⊤ : Subalgebra (R ⧸ P.under R) (S ⧸ P)) ≃ₐ[R ⧸ P.under R] (S ⧸ P) :=
    Subalgebra.topEquiv
  letI : P.LiesOver (P.under R) := Ideal.over_under P
  rw [Ideal.inertiaDeg_eq_of_isMaximal (p := P.under R)]
  rw [← e.toLinearEquiv.finrank_eq, hdim, hmin]

open scoped Classical in
theorem factorization_of_local_integralClosure_adjoin
    (θ : S) (hgen : Algebra.adjoin K ({algebraMap S L θ} : Set L) = ⊤)
    (p : Ideal R) [p.IsMaximal] (hp : p ≠ ⊥)
    [Algebra (Localization.AtPrime p) L] [IsScalarTower R (Localization.AtPrime p) L]
    (hlocal : Algebra.adjoin (Localization.AtPrime p) ({algebraMap S L θ} : Set L) =
      integralClosure (Localization.AtPrime p) L)
    {ι : Type*} [Fintype ι]
    (g : ι → R[X]) (e : ι → ℕ)
    (hmonic : ∀ i, (g i).Monic)
    (hirr : ∀ i, Irreducible ((g i).map (Ideal.Quotient.mk p)))
    (hdistinct : Function.Injective (fun i ↦ (g i).map (Ideal.Quotient.mk p)))
    (he : ∀ i, 0 < e i)
    (hfactor : (minpoly R θ).map (Ideal.Quotient.mk p) =
      ∏ i, ((g i).map (Ideal.Quotient.mk p)) ^ e i) :
    let q := fun i ↦ p.map (algebraMap R S) ⊔ Ideal.span {Polynomial.aeval θ (g i)}
    Function.Injective q ∧ p.map (algebraMap R S) = (∏ i, q i ^ e i) ∧
      ∀ i, (q i).IsMaximal ∧ (q i).LiesOver p ∧ (q i).inertiaDeg R = (g i).natDegree := by
  classical
  intro q
  letI := Ideal.Quotient.field p
  letI : Algebra.IsIntegral R S := IsIntegralClosure.isIntegral_algebra R L
  have hθ : IsIntegral R θ := Algebra.IsIntegral.isIntegral θ
  have hinj : Function.Injective (algebraMap R S) := by
    intro a b hab
    apply IsFractionRing.injective R K
    apply (algebraMap K L).injective
    calc
      algebraMap K L (algebraMap R K a) = algebraMap S L (algebraMap R S a) :=
        (IsScalarTower.algebraMap_apply R K L a).symm.trans (IsScalarTower.algebraMap_apply R S L a)
      _ = algebraMap S L (algebraMap R S b) := congrArg (algebraMap S L) hab
      _ = algebraMap K L (algebraMap R K b) :=
        (IsScalarTower.algebraMap_apply R S L b).symm.trans (IsScalarTower.algebraMap_apply R K L b)
  haveI : Module.Finite R S := IsIntegralClosure.finite R K L S
  have hc : (conductor R θ).comap (algebraMap R S) ⊔ p = ⊤ :=
    KummerDedekindLocal.conductor_sup_eq_top_of_finite θ p hlocal
  have hp' : p.map (algebraMap R S) ≠ ⊥ := by
    intro h
    apply hp
    apply bot_unique
    intro x hx
    have hx' := Ideal.mem_map_of_mem (algebraMap R S) hx
    rw [h, Ideal.mem_bot] at hx'
    exact Ideal.mem_bot.mpr (hinj (by simpa using hx'))
  have hmax : p.IsMaximal := inferInstance
  have hprime : p.IsPrime := inferInstance
  have hne : p ≠ ⊤ := hprime.ne_top
  let f := fun i => (g i).map (Ideal.Quotient.mk p)
  let P := (minpoly R θ).map (Ideal.Quotient.mk p)
  let J := p.map (algebraMap R S)
  have hf : ∀ i, (f i).Monic := fun i => (hmonic i).map _
  have hf0 : ∀ i, f i ≠ 0 := fun i => (hirr i).ne_zero
  have hP : P = ∏ i, f i ^ e i := hfactor
  exact (open UniqueFactorizationMonoid in by
    have hn : ∀ i, normalize (f i) = f i := by
      intro i
      exact (hf i).normalize_eq_self
    have hs : normalizedFactors P = ∑ i, e i • ({f i} : Multiset (Polynomial (R ⧸ p))) := by
      rw [hP]
      have haux : ∀ s : Finset ι, normalizedFactors (∏ i ∈ s, f i ^ e i) = ∑ i ∈ s, e i • ({f i} : Multiset (Polynomial (R ⧸ p))) := by
        intro s
        induction s using Finset.induction_on with
        | empty => simp
        | @insert i s hi ih =>
          rw [Finset.prod_insert hi, Finset.sum_insert hi,
            normalizedFactors_mul (pow_ne_zero _ (hf0 i)) (Finset.prod_ne_zero_iff.mpr (fun j _ => pow_ne_zero _ (hf0 j))), ih]
          have hi' : Irreducible (f i) := hirr i
          rw [normalizedFactors_pow, normalizedFactors_irreducible hi', hn i]
      exact haux Finset.univ
    have hm : ∀ i, f i ∈ normalizedFactors P := by
      intro i
      rw [hs]
      have haux : ∀ s : Finset ι, i ∈ s → f i ∈ ∑ j ∈ s, e j • ({f j} : Multiset (Polynomial (R ⧸ p))) := by
        intro s
        induction s using Finset.induction_on with
        | empty => simp
        | @insert j s hj ih =>
          intro hi
          rw [Finset.sum_insert hj, Multiset.mem_add]
          rcases Finset.mem_insert.mp hi with hij | hi
          · subst j
            left
            obtain ⟨n, hn'⟩ := Nat.exists_eq_succ_of_ne_zero (he i).ne'
            rw [hn', succ_nsmul]
            exact Multiset.mem_add.mpr (Or.inr (by simp))
          · exact Or.inr (ih hi)
      exact haux Finset.univ (Finset.mem_univ i)
    let E : {a // a ∈ normalizedFactors J} ≃ {b // b ∈ normalizedFactors P} := by
      dsimp only [J, P]
      apply KummerDedekind.normalizedFactorsMapEquivNormalizedFactorsMinPolyMk <;>
        assumption
    let F : Polynomial (R ⧸ p) → Ideal S := fun a => if ha : a ∈ normalizedFactors P then (E.symm ⟨a, ha⟩).val else ⊥
    have hE : ∀ i, (E.symm ⟨f i, hm i⟩).val = q i := by
      intro i
      have hmi : (g i).map (Ideal.Quotient.mk p) ∈ normalizedFactors ((minpoly R θ).map (Ideal.Quotient.mk p)) := hm i
      have heq : (E.symm ⟨f i, hm i⟩).val = Ideal.span ((↑(p.map (algebraMap R S)) : Set S) ∪ {Polynomial.aeval θ (g i)}) := by
        dsimp only [E, f, J, P]
        apply KummerDedekind.normalizedFactorsMapEquivNormalizedFactorsMinPolyMk_symm_apply_eq_span
      rw [heq, Ideal.span_union, Ideal.span_eq]
    have hF : ∀ i, F (f i) = q i := by
      intro i
      simp only [F, dif_pos (hm i), hE i]
    have hqinj : Function.Injective q := by
      intro i j hij
      have heq : E.symm ⟨f i, hm i⟩ = E.symm ⟨f j, hm j⟩ := by
        apply Subtype.ext
        rw [hE, hE, hij]
      exact hdistinct (congrArg Subtype.val (E.symm.injective heq))
    have hmap : normalizedFactors J = (normalizedFactors P).map F := by
      calc
        normalizedFactors J = (normalizedFactors P).attach.map (fun a => (E.symm a).val) := by
          dsimp only [E, J, P]
          apply KummerDedekind.normalizedFactors_ideal_map_eq_normalizedFactors_min_poly_mk_map
        _ = (normalizedFactors P).attach.map (fun a => F a.val) := by
          apply Multiset.map_congr rfl
          intro a _
          simp only [F, dif_pos a.property]
        _ = (normalizedFactors P).map F := by
          change (normalizedFactors P).attach.map (F ∘ Subtype.val) = _
          rw [← Multiset.map_map, Multiset.attach_map_val]
    have hprod : J = ∏ i, q i ^ e i := by
      have hnorm : (normalizedFactors J).prod = J := by
        exact associated_iff_eq.mp (prod_normalizedFactors (show J ≠ 0 from hp'))
      rw [← hnorm, hmap, hs]
      have hsingle : ∀ i n, ((n • ({f i} : Multiset (Polynomial (R ⧸ p)))).map F).prod = q i ^ n := by
        intro i n
        induction n with
        | zero => simp
        | succ n ih =>
          rw [succ_nsmul, Multiset.map_add, Multiset.prod_add, ih, pow_succ]
          simp [hF]
      have haux : ∀ s : Finset ι, ((∑ i ∈ s, e i • ({f i} : Multiset (Polynomial (R ⧸ p)))).map F).prod = ∏ i ∈ s, q i ^ e i := by
        intro s
        induction s using Finset.induction_on with
        | empty => simp
        | @insert i s hi ih =>
          rw [Finset.sum_insert hi, Finset.prod_insert hi, Multiset.map_add, Multiset.prod_add, hsingle, ih]
      exact haux Finset.univ
    refine ⟨hqinj, hprod, ?_⟩
    intro i
    have hmi : (g i).map (Ideal.Quotient.mk p) ∈ normalizedFactors ((minpoly R θ).map (Ideal.Quotient.mk p)) := hm i
    have hgi := hmonic i
    have hri := hirr i
    have hspan : Ideal.span ((↑(p.map (algebraMap R S)) : Set S) ∪ {Polynomial.aeval θ (g i)}) = q i := by
      rw [Ideal.span_union, Ideal.span_eq]
    have hqi : Ideal.span ((↑(p.map (algebraMap R S)) : Set S) ∪ {Polynomial.aeval θ (g i)}) ∈
        normalizedFactors (p.map (algebraMap R S)) := by
      rw [hspan, ← hE i]
      exact (E.symm ⟨f i, hm i⟩).property
    have hx : (conductor R θ).comap (algebraMap R S) ⊔ p = ⊤ := hc
    have hpair := KummerDedekind.span_aeval_mem_primesOver_and_isMaximal
      (K := K) (L := L) θ hgen p hmax hp hx (g i) hqi
    rw [hspan] at hpair
    refine ⟨hpair.1, hpair.2, ?_⟩
    have hdvd := dvd_of_mem_normalizedFactors hmi
    have hd := KummerDedekind.inertiaDeg_eq_natDegree_map (K := K) (L := L)
      θ hgen p hmax hp hx (g i) hgi hri hdvd hqi
    rw [hspan] at hd
    exact hd.trans ((hmonic i).natDegree_map _))

end

end KummerDedekind
