/-
Copyright (c) 2026 Yankun Wang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yankun Wang
-/
module

public import Mathlib.FieldTheory.Minpoly.ConjRootClass
public import NumberFields_Keune_2023.Ch17.Proposition_17_75
public import NumberFields_Keune_2023.Ch17.Remark_17_97_Different
public import NumberFields_Keune_2023.Ch17.Lemma_17_107_Herbrand
public import Mathlib.NumberTheory.LocalField.Basic
public import Mathlib.Topology.Algebra.InfiniteSum.NatInt
public import Mathlib.Tactic.Linarith
public import Mathlib.RingTheory.Filtration

/-! # Theorem 17.34 · Keune, *Number Fields* -/

@[expose] public section

namespace NumberFieldText.Ch17
universe u

open NumberField.Ramification
open scoped BigOperators

theorem sum_weighted_ramification_drops (a : ℕ → ℕ) (ha : Antitone a)
    (hpos : ∀ i, 0 < a i) (n : ℕ) :
    (∑ i ∈ Finset.range n, (i + 1) * (a i - a (i + 1))) + n * (a n - 1) =
      ∑ i ∈ Finset.range n, (a i - 1) := by
  induction n with
  | zero => simp
  | succ n ih =>
    simp only [Finset.sum_range_succ]
    have hle : a (n + 1) ≤ a n := ha (Nat.le_succ n)
    have hd : (a n - a (n + 1)) + (a (n + 1) - 1) = a n - 1 := by
      have := hpos (n + 1)
      omega
    have hmul := congrArg (fun z : ℕ ↦ n * z) hd
    change n * ((a n - a (n + 1)) + (a (n + 1) - 1)) = n * (a n - 1) at hmul
    nlinarith only [ih, hd, hmul]

/-- Once the filtration is trivial its cardinality is one. The weighted sum
of its successive drops then equals the infinite sum of its orders minus one. -/
theorem tsum_ramification_orders_sub_one (a : ℕ → ℕ) (ha : Antitone a)
    (hpos : ∀ i, 0 < a i) (t : ℕ) (htrivial : ∀ i ≥ t, a i = 1) :
    ∑' i : ℕ, (a i - 1) = ∑ i ∈ Finset.range t, (i + 1) * (a i - a (i + 1)) := by
  rw [tsum_eq_sum (s := Finset.range t) (fun i hi ↦ by
    have hle : t ≤ i := Nat.le_of_not_gt (by simpa only [Finset.mem_range] using hi)
    simp [htrivial i hle])]
  simpa [htrivial t le_rfl] using (sum_weighted_ramification_drops a ha hpos t).symm

open scoped Classical in
/-- Factor the minimal polynomial in a finite Galois extension using its
distinct conjugates, indexed by the automorphisms of the extension. -/
theorem map_minpoly_eq_prod_automorphisms {F E : Type*} [Field F] [Field E]
    [Algebra F E] [FiniteDimensional F E] [IsGalois F E] (x : E)
    (hgen : Algebra.adjoin F {x} = ⊤) :
    (minpoly F x).map (algebraMap F E) =
      ∏ σ : Gal(E/F), (Polynomial.X - Polynomial.C (σ x)) := by
  classical
  let c := ConjRootClass.mk F x
  have hinj : Function.Injective (fun σ : Gal(E/F) ↦ σ x) := by
    intro σ τ h
    apply AlgEquiv.coe_toAlgHom_injective
    apply AlgHom.ext_of_adjoin_eq_top hgen
    rintro y (rfl : y = x)
    exact h
  have hset : c.carrier.toFinset = Finset.univ.image (fun σ : Gal(E/F) ↦ σ x) := by
    ext y
    simp [c, ConjRootClass.mk_eq_mk, isConjRoot_iff_exists_algEquiv]
  calc
    _ = ∏ y ∈ c.carrier.toFinset, (Polynomial.X - Polynomial.C y) :=
      ConjRootClass.minpoly.map_eq_prod c
    _ = _ := by rw [hset, Finset.prod_image (fun _ _ _ _ h ↦ hinj h)]

open scoped Classical in
/-- The derivative at a primitive generator is the product of its differences
from the conjugates other than the identity conjugate. -/
theorem aeval_derivative_minpoly_eq_prod_automorphisms {F E : Type*} [Field F] [Field E]
    [Algebra F E] [FiniteDimensional F E] [IsGalois F E] (x : E)
    (hgen : Algebra.adjoin F {x} = ⊤) :
    Polynomial.aeval x (Polynomial.derivative (minpoly F x)) =
      ∏ σ ∈ (Finset.univ : Finset Gal(E/F)).erase 1, (x - σ x) := by
  classical
  rw [← Polynomial.eval_map_algebraMap, ← Polynomial.derivative_map,
    map_minpoly_eq_prod_automorphisms x hgen,
    ← Finset.mul_prod_erase (Finset.univ : Finset Gal(E/F))
      (fun σ : Gal(E/F) ↦ Polynomial.X - Polynomial.C (σ x)) (Finset.mem_univ (1 : Gal(E/F))),
    Polynomial.derivative_mul]
  simp [Polynomial.eval_prod]

/-- Congruence of an automorphism on a monogenic algebra is detected on the generator. -/
theorem mem_inertia_iff_generator {A B G : Type*} [CommRing A] [CommRing B] [Algebra A B]
    [Group G] [MulSemiringAction G B] (I : Ideal B) (g : G) (x : B)
    (hgen : Algebra.adjoin A {x} = ⊤)
    (hfix : ∀ a : A, g • algebraMap A B a = algebraMap A B a) :
    g ∈ I.inertia G ↔ g • x - x ∈ I := by
  change (∀ z : B, g • z - z ∈ I) ↔ _
  refine ⟨fun h ↦ h x, fun hx z ↦ ?_⟩
  have hz : z ∈ Algebra.adjoin A {x} := by rw [hgen]; trivial
  induction hz using Algebra.adjoin_induction with
  | mem y hy => obtain rfl := Set.mem_singleton_iff.mp hy; exact hx
  | algebraMap a => rw [hfix a, sub_self]; exact I.zero_mem
  | add y z _ _ hy hz =>
    rw [smul_add, show g • y + g • z - (y + z) = (g • y - y) + (g • z - z) by ring]
    exact I.add_mem hy hz
  | mul y z _ _ hy hz => rw [smul_mul']; exact I.mul_sub_mul_mem hy hz

/-- For a generator of the integer ring, the lower ramification group tests only
its difference from the chosen conjugate. -/
theorem mem_ramificationFiltration_iff_generator {F E : Type u} [Field F] [Field E]
    [Algebra F E] [ValuativeRel F] [ValuativeRel E]
    [(ValuativeRel.valuation F).HasExtension (ValuativeRel.valuation E)]
    (g : (ValuativeRel.valuation E).valuationSubring.decompositionSubgroup F) (i : ℤ)
    (x : (ValuativeRel.valuation E).valuationSubring)
    (hgen : Algebra.adjoin (ValuativeRel.valuation F).valuationSubring {x} = ⊤) :
    g.val ∈ ramificationFiltration F E i ↔ g • x - x ∈
      IsLocalRing.maximalIdeal (ValuativeRel.valuation E).valuationSubring ^ (i + 1).toNat := by
  rw [ramificationFiltration, Subgroup.mem_map]
  constructor
  · rintro ⟨s, hs, he⟩
    have hsg : s = g := Subtype.ext he
    subst s
    exact hs x
  · intro hx
    refine ⟨g, (mem_inertia_iff_generator _ g x hgen ?_).mpr hx, rfl⟩
    intro a
    exact Subtype.ext (g.val.commutes (a : F))

/-- Only the identity belongs to every lower ramification group. Krull intersection
first gives triviality on integers and taking inverses gives triviality on the field. -/
theorem eq_one_of_mem_all_ramificationFiltration {F E : Type u} [Field F] [Field E]
    [Algebra F E] [ValuativeRel E] [IsNoetherianRing (ValuativeRel.valuation E).valuationSubring]
    (g : Gal(E/F)) (h : ∀ n : ℕ, g ∈ ramificationFiltration F E (n : ℤ)) : g = 1 := by
  let O := (ValuativeRel.valuation E).valuationSubring
  let I := IsLocalRing.maximalIdeal O
  obtain ⟨σ, _, he⟩ := h 0
  have hfix (x : O) : σ • x = x := by
    apply sub_eq_zero.mp
    apply (Submodule.mem_bot (R := O)).mp
    rw [← Ideal.iInf_pow_eq_bot_of_isLocalRing I (IsLocalRing.maximalIdeal.isMaximal O).ne_top]
    apply Ideal.mem_iInf.mpr
    intro n
    obtain ⟨s, hs, hsσ⟩ := h n
    have hsg : s = σ := Subtype.ext (hsσ.trans he.symm)
    subst s
    have hx := hs x
    exact Ideal.pow_le_pow_right (by omega : n ≤ ((n : ℤ) + 1).toNat) hx
  have hfixed (x : E) (hx : x ∈ O) : g x = x := by
    have e := congrArg (fun t : O ↦ (t : E)) (hfix ⟨x, hx⟩)
    change σ.val x = x at e
    change σ.val = g at he
    simpa only [he] using e
  ext x
  change g x = x
  rcases O.mem_or_inv_mem x with hx | hx
  · exact hfixed x hx
  · apply inv_injective
    simpa only [map_inv₀] using hfixed x⁻¹ hx

open scoped Classical in
/-- For a finite extension the lower filtration reaches the trivial group at
a finite index. -/
theorem exists_ramificationFiltration_eq_bot {F E : Type u} [Field F] [Field E]
    [Algebra F E] [FiniteDimensional F E] [ValuativeRel E]
    [IsNoetherianRing (ValuativeRel.valuation E).valuationSubring] :
    ∃ t : ℕ, ∀ n ≥ t, ramificationFiltration F E (n : ℤ) = ⊥ := by
  classical
  have excludes (g : Gal(E/F)) : ∃ k : ℕ, g ∈ ramificationFiltration F E (k : ℤ) → g = 1 := by
    by_contra! hn
    exact (hn 0).2 (eq_one_of_mem_all_ramificationFiltration g (fun n ↦ (hn n).1))
  choose k hk using excludes
  refine ⟨Finset.univ.sup k, fun n hn ↦ le_antisymm ?_ bot_le⟩
  intro g hg
  apply (Subgroup.mem_bot).mpr
  apply hk g
  apply ramificationFiltration_antitone F E (a := (k g : ℤ)) (b := (n : ℤ)) _ hg
  exact_mod_cast (Finset.le_sup (Finset.mem_univ g) : k g ≤ Finset.univ.sup k).trans hn

section LocalAlgebra

open scoped Pointwise

variable (F E : Type u) [Field F] [Field E] [Algebra F E]
  [ValuativeRel F] [ValuativeRel E] [TopologicalSpace F] [TopologicalSpace E]
  [IsNonarchimedeanLocalField F] [IsNonarchimedeanLocalField E]
  [(ValuativeRel.valuation F).HasExtension (ValuativeRel.valuation E)]

local notation "O[" T "]" => Valuation.valuationSubring (ValuativeRel.valuation T)

/-- For the canonical valuations the upper integer ring is the integral closure
of the lower integer ring in the extension. -/
theorem isIntegralClosure_local_integer : IsIntegralClosure O[E] O[F] E := by
  letI := NumberField.LocalField.moduleFinite_canonical_integer (F := F) (E := E)
  letI : IsIntegrallyClosed O[E] := inferInstanceAs (IsIntegrallyClosed (ValuativeRel.valuation E).integer)
  letI : IsFractionRing O[E] E := inferInstanceAs (IsFractionRing (ValuativeRel.valuation E).integer E)
  exact IsIntegralClosure.of_isIntegrallyClosedIn

/-- Every automorphism over the local base field preserves the extension's
valuation ring because it preserves integrality over the base integers. -/
theorem decompositionSubgroup_local_integer_eq_top : (O[E]).decompositionSubgroup F = ⊤ := by
  letI := isIntegralClosure_local_integer F E
  have hmem (x : E) : x ∈ O[E] ↔ IsIntegral O[F] x := by
    rw [IsIntegralClosure.isIntegral_iff (A := O[E])]
    exact ⟨fun hx ↦ ⟨⟨x, hx⟩, rfl⟩, fun ⟨b, hb⟩ ↦ hb ▸ b.property⟩
  have stable (g : Gal(E/F)) (x : E) (hx : x ∈ O[E]) : g • x ∈ O[E] := by
    exact (hmem _).mpr ((hmem x).mp hx |>.map (g.toAlgHom.restrictScalars O[F]))
  apply top_unique
  intro g _
  change g • O[E] = O[E]
  ext x
  rw [ValuationSubring.mem_pointwise_smul_iff_inv_smul_mem]
  constructor
  · intro hx
    simpa using stable g (g⁻¹ • x) hx
  · exact stable g⁻¹ x

variable [FiniteDimensional F E] [IsGalois F E] [IsDedekindDomain O[E]]

open scoped Classical in
/-- In the monogenic local extension, the different is generated by the
product of the nonidentity differences of conjugates, computed in the field. -/
theorem different_generator_product_local (x : O[E]) (hx : Algebra.adjoin O[F] {x} = ⊤) :
    ∃ δ : O[E], differentIdeal O[F] O[E] = Ideal.span {δ} ∧
      (δ : E) = ∏ σ ∈ (Finset.univ : Finset Gal(E/F)).erase 1, ((x : E) - σ x) := by
  letI := isIntegralClosure_local_integer F E
  letI : IsFractionRing O[F] F := inferInstanceAs (IsFractionRing (ValuativeRel.valuation F).integer F)
  letI : IsFractionRing O[E] E := inferInstanceAs (IsFractionRing (ValuativeRel.valuation E).integer E)
  letI : IsIntegrallyClosed O[F] := inferInstanceAs (IsIntegrallyClosed (ValuativeRel.valuation F).integer)
  refine ⟨Polynomial.aeval x (Polynomial.derivative (minpoly O[F] x)),
    differentIdeal_eq_span_aeval_derivative_minpoly (F := F) (E := E) x hx, ?_⟩
  rw [show (↑(Polynomial.aeval x (Polynomial.derivative (minpoly O[F] x))) : E) =
    Polynomial.aeval (x : E) (Polynomial.derivative (minpoly F (x : E))) from
      algebraMap_aeval_derivative_minpoly_eq_field (F := F) (E := E) x]
  apply aeval_derivative_minpoly_eq_prod_automorphisms
  rw [← IntermediateField.adjoin_toSubalgebra, eq_top_iff]
  intro y _
  obtain ⟨b, c, _, rfl⟩ := IsFractionRing.div_surjective O[E] y
  have mem (b : O[E]) : (b : E) ∈ IntermediateField.adjoin F {(x : E)} := by
    have hb : b ∈ Algebra.adjoin O[F] {x} := by rw [hx]; trivial
    induction hb using Algebra.adjoin_induction with
    | mem z hz => obtain rfl := Set.mem_singleton_iff.mp hz; exact IntermediateField.subset_adjoin F _ (Set.mem_singleton _)
    | algebraMap a => exact (IntermediateField.adjoin F {(x : E)}).algebraMap_mem (a : F)
    | add z t _ _ hz ht => exact add_mem hz ht
    | mul z t _ _ hz ht => exact mul_mem hz ht
  exact (IntermediateField.adjoin F {(x : E)}).div_mem (mem b) (mem c)

end LocalAlgebra

open scoped Classical in
/-- A nonidentity element of depth d occurs in exactly d layers. Counting
these pairs by layers expresses the sum of depths as a sum of group orders. -/
theorem sum_depth_eq_tsum_card_sub_one {G : Type*} [Group G] [Fintype G]
    (V : ℕ → Subgroup G) (depth : G → ℕ)
    (hmem : ∀ g ≠ 1, ∀ i : ℕ, g ∈ V i ↔ i < depth g) :
    ∑ g ∈ (Finset.univ : Finset G).erase 1, depth g =
      ∑' i : ℕ, (Nat.card (V i) - 1) := by
  classical
  let S := (Finset.univ : Finset G).erase 1
  let t := S.sup depth
  have counts (i : ℕ) : ∑ g ∈ S, (if i < depth g then 1 else 0 : ℕ) =
      Nat.card (V i) - 1 := by
    rw [Finset.sum_boole]
    let T := (V i : Set G).toFinset
    have he : S.filter (fun g ↦ i < depth g) = T.erase 1 := by
      ext g
      simp only [S, T, Finset.mem_filter, Finset.mem_erase, Finset.mem_univ, and_true,
        Set.mem_toFinset, SetLike.mem_coe]
      exact and_congr_right fun hg ↦ (hmem g hg i).symm
    rw [he, Finset.card_erase_of_mem (by simpa [T] using (V i).one_mem)]
    simp [T, Nat.card_eq_fintype_card]
  have bound (g : G) (hg : g ∈ S) : depth g ≤ t := Finset.le_sup hg
  rw [tsum_eq_sum (s := Finset.range t) (fun i hi ↦ by
    rw [← counts]
    apply Finset.sum_eq_zero
    intro g hg
    exact if_neg (by have := bound g hg; simp only [Finset.mem_range, not_lt] at hi; omega))]
  simp_rw [← counts]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro g hg
  rw [Finset.sum_boole]
  have he : (Finset.range t).filter (fun i ↦ i < depth g) = Finset.range (depth g) := by
    ext i
    simp only [Finset.mem_filter, Finset.mem_range, and_iff_right_iff_imp]
    exact fun hi ↦ hi.trans_le (bound g hg)
  rw [he, Finset.card_range, Nat.cast_id]

section Multiplicity

variable {B : Type*} [CommRing B] [IsDedekindDomain B]

private noncomputable def principalDepth (P : Ideal B) (x : B) : ℕ :=
  (Associates.mk P).count (Associates.mk (Ideal.span {x} : Ideal B)).factors

private theorem mem_pow_iff_le_principalDepth (P : Ideal B)
    (hp : Irreducible (Associates.mk P)) (x : B) (hx : x ≠ 0) (n : ℕ) :
    x ∈ P ^ n ↔ n ≤ principalDepth P x := by
  have hn : Associates.mk (Ideal.span {x} : Ideal B) ≠ 0 := by simpa using hx
  rw [principalDepth, ← Associates.prime_pow_dvd_iff_le hn hp, ← Associates.mk_pow,
    Associates.mk_le_mk_iff_dvd, Ideal.dvd_iff_le, Ideal.span_singleton_le_iff_mem]

open scoped Classical in
private theorem principalDepth_prod {ι : Type*} (P : Ideal B)
    (hp : Irreducible (Associates.mk P)) (s : Finset ι) (f : ι → B) (hf : ∀ i ∈ s, f i ≠ 0) :
    principalDepth P (∏ i ∈ s, f i) = ∑ i ∈ s, principalDepth P (f i) := by
  classical
  induction s using Finset.induction with
  | empty =>
    rw [Finset.prod_empty, Finset.sum_empty, principalDepth, Ideal.span_singleton_one,
      ← Ideal.one_eq_top, Associates.mk_one, Associates.factors_one, Associates.count_zero hp]
  | insert i s hi ih =>
    have hs : ∀ j ∈ s, f j ≠ 0 := fun j hj ↦ hf j (Finset.mem_insert_of_mem hj)
    have h1 : Associates.mk (Ideal.span {f i} : Ideal B) ≠ 0 := by
      simpa using (hf i (Finset.mem_insert_self i s))
    have h2 : Associates.mk (Ideal.span {∏ j ∈ s, f j} : Ideal B) ≠ 0 := by
      simpa using Finset.prod_ne_zero_iff.mpr hs
    rw [Finset.prod_insert hi, Finset.sum_insert hi, ← ih hs]
    simp only [principalDepth, ← Ideal.span_singleton_mul_span_singleton, ← Associates.mk_mul_mk,
      Associates.count_mul h1 h2 hp]

end Multiplicity

open scoped Classical in
theorem local_different_exponent_eq_ramification_sum
    (F E : Type u) [Field F] [Field E] [Algebra F E] [FiniteDimensional F E] [IsGalois F E]
    [ValuativeRel F] [ValuativeRel E] [TopologicalSpace F] [TopologicalSpace E]
    [IsNonarchimedeanLocalField F] [IsNonarchimedeanLocalField E]
    [(ValuativeRel.valuation F).HasExtension (ValuativeRel.valuation E)]
    [IsDedekindDomain (ValuativeRel.valuation E).valuationSubring] :
    differentExponent F E = ∑' i : ℕ, (Nat.card (ramificationFiltration F E (i : ℤ)) - 1) := by
  classical
  let A := (ValuativeRel.valuation F).valuationSubring
  let B := (ValuativeRel.valuation E).valuationSubring
  let P := IsLocalRing.maximalIdeal B
  let G := Gal(E/F)
  let D := B.decompositionSubgroup F
  obtain ⟨x, hx⟩ := NumberField.LocalField.exists_adjoin_eq_top_canonical_integer (F := F) (E := E)
  let lift (g : G) : D := ⟨g, by rw [show D = ⊤ from decompositionSubgroup_local_integer_eq_top F E]; trivial⟩
  let diff (g : G) : B := x - lift g • x
  let depth (g : G) := principalDepth P (diff g)
  have hcrit (g : G) (i : ℕ) :
      g ∈ ramificationFiltration F E (i : ℤ) ↔ diff g ∈ P ^ (i + 1) := by
    have hh := mem_ramificationFiltration_iff_generator (lift g) (i : ℤ) x hx
    have he : ((i : ℤ) + 1).toNat = i + 1 := by omega
    rw [he] at hh
    apply hh.trans
    simpa only [diff, neg_sub] using ((P ^ (i+1)).neg_mem_iff (a := x - lift g • x))
  have hn (g : G) (hg : g ≠ 1) : diff g ≠ 0 := by
    intro he
    apply hg
    apply eq_one_of_mem_all_ramificationFiltration g
    intro i
    apply (hcrit g i).mpr
    rw [he]
    exact Ideal.zero_mem _
  letI : IsDiscreteValuationRing B := inferInstanceAs (IsDiscreteValuationRing (ValuativeRel.valuation E).integer)
  have hp0 : P ≠ ⊥ := Ring.ne_bot_of_isMaximal_of_not_isField
    (IsLocalRing.maximalIdeal.isMaximal B) (IsDiscreteValuationRing.not_isField B)
  have hprim : Irreducible (Associates.mk P) :=
    Associates.irreducible_mk.mpr (Ideal.prime_of_isPrime hp0 (IsLocalRing.maximalIdeal.isMaximal B).isPrime).irreducible
  have hdepth (g : G) (hg : g ≠ 1) (i : ℕ) : g ∈ ramificationFiltration F E (i : ℤ) ↔ i < depth g :=
    (hcrit g i).trans (mem_pow_iff_le_principalDepth P hprim (diff g) (hn g hg) (i+1))
  obtain ⟨δ, hδ, hprod⟩ := different_generator_product_local F E x hx
  let S := (Finset.univ : Finset G).erase 1
  have hδB : δ = ∏ g ∈ S, diff g := by
    apply Subtype.ext
    change (δ : E) = algebraMap B E (∏ g ∈ S, diff g)
    rw [map_prod]
    exact hprod
  calc
    differentExponent F E = principalDepth P δ := by
      change (Associates.mk P).count (Associates.mk (differentIdeal A B)).factors = _
      rw [hδ]
      rfl
    _ = ∑ g ∈ S, depth g := by
      rw [hδB, principalDepth_prod P hprim S diff (fun g hg ↦ hn g (Finset.mem_erase.mp hg).1)]
    _ = _ := sum_depth_eq_tsum_card_sub_one (fun i : ℕ ↦ ramificationFiltration F E (i : ℤ)) depth hdepth

end NumberFieldText.Ch17
