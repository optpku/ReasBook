/-
Copyright (c) 2026 Yankun Wang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yankun Wang
-/
module

public import Mathlib.RingTheory.Flat.TorsionFree
public import NumberFields_Keune_2023.Ch7.Theorem_7_15
public import Mathlib.NumberTheory.KummerDedekind
public import Mathlib.RingTheory.DiscreteValuationRing.Basic
public import Mathlib.RingTheory.RamificationInertia.Inertia
public import Mathlib.RingTheory.DedekindDomain.IntegralClosure

/-! # Proposition 7.11 · Keune, *Number Fields* -/

@[expose] public section

open scoped Pointwise

namespace NumberFieldText.Ch7
open scoped BigOperators

open scoped Classical in
theorem factorization_and_residue_degree_of_monic_lifts
    {R S K L : Type*} [CommRing R] [IsDomain R] [IsDiscreteValuationRing R]
    [Field K] [Algebra R K] [IsFractionRing R K]
    [Field L] [Algebra K L] [Algebra R L] [IsScalarTower R K L]
    [FiniteDimensional K L] [Algebra.IsSeparable K L]
    [CommRing S] [IsDedekindDomain S] [Algebra R S] [Algebra S L] [IsScalarTower R S L]
    [IsIntegralClosure S R L] (θ : S) (hgen : Algebra.adjoin R ({θ} : Set S) = ⊤)
    (p : Ideal R) [p.IsMaximal] (hp : p ≠ ⊥)
    {ι : Type*} [Fintype ι] (g : ι → Polynomial R) (e : ι → ℕ)
    (hmonic : ∀ i, (g i).Monic)
    (hirr : ∀ i, Irreducible ((g i).map (Ideal.Quotient.mk p)))
    (hdistinct : Function.Injective (fun i => (g i).map (Ideal.Quotient.mk p)))
    (he : ∀ i, 0 < e i)
    (hfactor : (minpoly R θ).map (Ideal.Quotient.mk p) =
      ∏ i, ((g i).map (Ideal.Quotient.mk p)) ^ e i) :
    let q := fun i => p.map (algebraMap R S) ⊔ Ideal.span {Polynomial.aeval θ (g i)}
    Function.Injective q ∧ p.map (algebraMap R S) = (∏ i, q i ^ e i) ∧
      (∀ i, (q i).IsMaximal ∧ (q i).LiesOver p ∧ (q i).inertiaDeg R = (g i).natDegree) := by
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
  letI : FaithfulSMul R S := by
    exact ⟨fun {a b} h => hinj (by simpa [Algebra.smul_def] using h (1 : S))⟩
  letI : Module.IsTorsionFree R S := inferInstance
  have hc : conductor R θ = ⊤ := by
    ext x
    simp [conductor, hgen]
  letI : IsDomain S := Function.Injective.isDomain (algebraMap S L)
    (IsIntegralClosure.algebraMap_injective S R L)
  letI : IsFractionRing S L := IsIntegralClosure.isFractionRing_of_finite_extension R K L S
  have hgenK : Algebra.adjoin K ({algebraMap S L θ} : Set L) = ⊤ := by
    let T := IntermediateField.adjoin K ({algebraMap S L θ} : Set L)
    have hmap (a : S) : algebraMap S L a ∈ T := by
      have h : a ∈ Algebra.adjoin R ({θ} : Set S) := by rw [hgen]; trivial
      induction h using Algebra.adjoin_induction with
      | mem x hx =>
        obtain rfl := Set.mem_singleton_iff.mp hx
        exact IntermediateField.subset_adjoin K _ (Set.mem_singleton _)
      | algebraMap r =>
        rw [← IsScalarTower.algebraMap_apply R S L, IsScalarTower.algebraMap_apply R K L]
        exact T.algebraMap_mem _
      | add x y _ _ hx hy => simpa only [map_add] using T.add_mem hx hy
      | mul x y _ _ hx hy => simpa only [map_mul] using T.mul_mem hx hy
    have htop : T = ⊤ := by
      apply top_unique
      intro z _
      obtain ⟨a, c, _, rfl⟩ := IsFractionRing.div_surjective S z
      exact T.div_mem (hmap a) (hmap c)
    rw [← IntermediateField.adjoin_toSubalgebra]
    change T.toSubalgebra = ⊤
    rw [htop]
    rfl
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
        first | assumption | infer_instance | simp [hc]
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
    have hx : (conductor R θ).comap (algebraMap R S) ⊔ p = ⊤ := by simp [hc]
    have hpair := KummerDedekind.span_aeval_mem_primesOver_and_isMaximal
      (K := K) (L := L) θ hgenK p hmax hp hx (g i) hqi
    rw [hspan] at hpair
    refine ⟨hpair.1, hpair.2, ?_⟩
    have hdvd := dvd_of_mem_normalizedFactors hmi
    have hd := KummerDedekind.inertiaDeg_eq_natDegree_map (K := K) (L := L)
      θ hgenK p hmax hp hx (g i) hgi hri hdvd hqi
    rw [hspan] at hd
    exact hd.trans ((hmonic i).natDegree_map _))

end NumberFieldText.Ch7
