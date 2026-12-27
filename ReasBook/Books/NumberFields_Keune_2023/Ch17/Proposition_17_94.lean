/-
Copyright (c) 2026 Yankun Wang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yankun Wang
-/
module

public import NumberFields_Keune_2023.Ch17.Lemma_17_95_TraceIdeal
public import NumberFields_Keune_2023.Ch17.Proposition_17_94_NormExpansion
public import Mathlib.FieldTheory.Galois.Basic
public import Mathlib.RingTheory.Norm.Basic
public import Mathlib.RingTheory.Trace.Basic
public import Mathlib.RingTheory.Valuation.Basic
public import Mathlib.RingTheory.Valuation.Integral
public import Mathlib.RingTheory.Norm.Transitivity
public import Mathlib.NumberTheory.RamificationInertia.Basic
public import Mathlib.RingTheory.AdicCompletion.Functoriality
public import Mathlib.RingTheory.DiscreteValuationRing.Basic
public import Mathlib.RingTheory.LocalRing.ResidueField.Basic
public import Mathlib.GroupTheory.Index
public import Mathlib.GroupTheory.Coset.Card
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Data.Finset.Powerset
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.RingTheory.Ideal.Operations
public import Mathlib.Data.Nat.Prime.Basic
public import Mathlib.Tactic.Ring

/-! # Lemma 17.40 · Keune, *Number Fields* -/

@[expose] public section

noncomputable section

open scoped Pointwise
open IsLocalRing Module

private theorem pi_precomplete {R ι : Type*} [CommRing R] (p : Ideal R)
    (a : R) (ha : p = Ideal.span {a}) [IsPrecomplete p R] : IsPrecomplete p (ι → R) := by
  classical
  have hcoord (n : ℕ) (x : ι → R) :
      x ∈ p^n • (⊤ : Submodule R (ι → R)) ↔ ∀ i, x i ∈ p^n := by
    rw [ha,Ideal.span_singleton_pow,Submodule.ideal_span_singleton_smul,
      Submodule.mem_smul_pointwise_iff_exists]
    simp only [Submodule.mem_top,true_and,Ideal.mem_span_singleton]
    constructor
    · rintro ⟨y,rfl⟩ i
      exact ⟨y i,rfl⟩
    · intro h
      choose y hy using h
      exact ⟨y,funext fun i => (hy i).symm⟩
  rw [isPrecomplete_iff]
  intro f hf
  have h i : ∃ L : R, ∀ n, f n i - L ∈ p^n := by
    have hp := IsPrecomplete.prec (I := p) (M := R) inferInstance (f := fun n => f n i) (by
      intro m n hmn
      simpa [SModEq.sub_mem, smul_eq_mul, Ideal.mul_top] using
        (hcoord m (f m - f n)).mp (SModEq.sub_mem.mp (hf hmn)) i)
    simpa [SModEq.sub_mem,smul_eq_mul,Ideal.mul_top] using hp
  choose L hL using h
  exact ⟨L,fun n => SModEq.sub_mem.mpr ((hcoord n _).2 (fun i => hL i n))⟩

attribute [local instance] Ideal.Quotient.field

/-- A local extension of DVRs is finite when the base is adically precomplete and the residue
field extension is finite. -/
theorem finite_of_precompleteDVR_of_finite_residueField
    (R S : Type*) [CommRing R] [IsDomain R] [IsDiscreteValuationRing R]
    [CommRing S] [IsDomain S] [IsDiscreteValuationRing S] [Algebra R S]
    [Module.IsTorsionFree R S] [IsLocalHom (algebraMap R S)]
    [IsPrecomplete (maximalIdeal R) R]
    (hf : Module.Finite (ResidueField R) (ResidueField S)) : Module.Finite R S := by
  classical
  let 𝔭 := maximalIdeal R
  let 𝔮 := maximalIdeal S
  let e := Ideal.ramificationIdx' 𝔭 𝔮
  obtain ⟨b,hb⟩ := IsDiscreteValuationRing.exists_irreducible S
  obtain ⟨n,hn⟩ := IsDiscreteValuationRing.ideal_eq_span_pow_irreducible
    (Ideal.map_ne_bot_of_ne_bot (IsDiscreteValuationRing.not_a_field R)) hb
  have hpow : Ideal.map (algebraMap R S) 𝔭 = 𝔮^n := by
    rw [hn, ← Ideal.span_singleton_pow, ← hb.maximalIdeal_eq]
  have he : e = n := by
    apply Ideal.ramificationIdx'_spec hpow.le
    rw [hpow]
    exact (Ideal.pow_succ_lt_pow (IsDiscreteValuationRing.not_a_field S) n).not_ge
  have hmap : Ideal.map (algebraMap R S) 𝔭 = 𝔮^e := by rw [he,hpow]
  have hne : e ≠ 0 := by
    intro hz
    have ht : Ideal.map (algebraMap R S) 𝔭 = ⊤ := by simpa [e,hz] using hmap
    have hle : Ideal.map (algebraMap R S) 𝔭 ≤ 𝔮 := Ideal.map_le_iff_le_comap.mpr (le_of_eq (Ideal.over_def 𝔮 𝔭))
    rw [ht] at hle
    exact Ideal.IsPrime.ne_top' (top_unique hle)
  letI : NeZero (Ideal.ramificationIdx' 𝔭 𝔮) := ⟨hne⟩
  letI : Algebra (R ⧸ 𝔭) (S ⧸ 𝔮) := Ideal.Quotient.algebraQuotientOfRamificationIdxNeZero 𝔭 𝔮
  have hr := Ideal.rank_prime_pow_ramificationIdx 𝔭 𝔮 (IsDiscreteValuationRing.not_a_field S) hne
  have hfd : Module.Finite (R ⧸ 𝔭) (S ⧸ 𝔮^e) := by
    have hfd0 : Module.Finite (R ⧸ 𝔭) (S ⧸ 𝔮) := hf
    exact (Module.finite_iff_of_rank_eq_nsmul hne hr).mpr hfd0
  letI : Module.Finite (R ⧸ 𝔭) (S ⧸ 𝔮^e) := hfd
  letI : IsScalarTower R (R ⧸ 𝔭) (S ⧸ 𝔮^e) := IsScalarTower.of_algebraMap_eq fun x => rfl
  have hfd' : Module.Finite R (S ⧸ 𝔮^e) := Module.Finite.trans (R := R) (R ⧸ 𝔭) (S ⧸ 𝔮^e)
  let Q : Submodule R S := 𝔭 • ⊤
  have hQ : Q = Submodule.restrictScalars R (𝔮^e : Ideal S) := by
    rw [show Q = 𝔭 • ⊤ from rfl, Ideal.smul_top_eq_map,hmap]
  have hfd'' : Module.Finite R (S ⧸ Q) := by
    rw [hQ]
    exact hfd'
  obtain ⟨k,b,hb⟩ := Module.Finite.exists_fin (R:=R) (M:=S ⧸ Q)
  choose a ha using fun i => (Submodule.Quotient.mk_surjective Q) (b i)
  let f : (Fin k → R) →ₗ[R] S := ∑ i : Fin k, (LinearMap.proj i).smulRight (a i)
  have hsurj : Function.Surjective (Q.mkQ ∘ₗ f) := by
    apply LinearMap.range_eq_top.mp
    apply top_unique
    rw [← hb]
    apply Submodule.span_le.mpr
    rintro _ ⟨i,rfl⟩
    refine ⟨Pi.single i 1,?_⟩
    simpa [f,LinearMap.sum_apply,Pi.single_apply] using ha i
  obtain ⟨π,hπ⟩ := IsDiscreteValuationRing.exists_irreducible R
  letI : IsPrecomplete 𝔭 (Fin k → R) := pi_precomplete 𝔭 π hπ.maximalIdeal_eq
  letI : IsHausdorff 𝔭 S := IsHausdorff.of_map (J := 𝔮)
    (Ideal.map_le_iff_le_comap.mpr (le_of_eq (Ideal.over_def 𝔮 𝔭)))
  exact Module.Finite.of_surjective f (surjective_of_mkQ_comp_surjective hsurj)

open Finset
open scoped BigOperators

namespace CyclicPrimeNorm

section Translation

variable {G : Type*} [Group G] [DecidableEq G]

def translate (g : G) (s : Finset G) : Finset G :=
  s.image (fun a => g * a)

@[simp] theorem translate_one (s : Finset G) :
    translate (1 : G) s = s := by
  simp [translate]

theorem translate_mul (g h : G) (s : Finset G) :
    translate (g * h) s = translate g (translate h s) := by
  unfold translate
  rw [Finset.image_image]
  congr 1
  funext a
  exact mul_assoc g h a

@[simp] theorem translate_empty (g : G) :
    translate g (∅ : Finset G) = ∅ := by
  simp [translate]

@[simp] theorem card_translate (g : G) (s : Finset G) :
    (translate g s).card = s.card := by
  unfold translate
  exact Finset.card_image_of_injective s (fun _ _ h => mul_left_cancel h)

theorem translate_cancel (g : G) (s : Finset G) :
    translate g⁻¹ (translate g s) = s := by
  rw [← translate_mul, inv_mul_cancel, translate_one]

variable [Fintype G]

@[simp] theorem translate_univ (g : G) :
    translate g (Finset.univ : Finset G) = Finset.univ := by
  apply Finset.eq_of_subset_of_card_le (Finset.subset_univ _)
  simp

/-- The subsets occurring in the intermediate-degree terms. -/
def Good (s : Finset G) : Prop :=
  s ≠ ∅ ∧ s ≠ Finset.univ ∧ 2 ≤ s.card

theorem good_translate (g : G) {s : Finset G} (hs : Good s) :
    Good (translate g s) := by
  refine ⟨?_, ?_, ?_⟩
  · intro h
    have e := congrArg (translate g⁻¹) h
    rw [translate_cancel, translate_empty] at e
    exact hs.1 e
  · intro h
    have e := congrArg (translate g⁻¹) h
    rw [translate_cancel, translate_univ] at e
    exact hs.2.1 e
  · rw [card_translate]
    exact hs.2.2

/-- The stabilizer, constructed directly as a subgroup. -/
def stabilizer (s : Finset G) : Subgroup G where
  carrier := {g | translate g s = s}
  one_mem' := translate_one s
  mul_mem' := by
    intro a b ha hb
    change translate a s = s at ha
    change translate b s = s at hb
    change translate (a * b) s = s
    rw [translate_mul, hb, ha]
  inv_mem' := by
    intro a ha
    change translate a s = s at ha
    change translate a⁻¹ s = s
    calc
      translate a⁻¹ s = translate a⁻¹ (translate a s) :=
        congrArg (translate a⁻¹) ha.symm
      _ = s := translate_cancel a s

/-- A nonempty subset invariant under every left translation is all of G. -/
theorem eq_univ_of_all_translate {s : Finset G} (hne : s ≠ ∅)
    (hall : ∀ g : G, translate g s = s) :
    s = Finset.univ := by
  obtain ⟨a, ha⟩ := Finset.nonempty_iff_ne_empty.mpr hne
  apply Finset.eq_univ_of_forall
  intro b
  have hb : b ∈ translate (b * a⁻¹) s := by
    unfold translate
    exact Finset.mem_image.mpr ⟨a, ha, by simp [mul_assoc]⟩
  rwa [hall] at hb

/-- Lagrange's theorem makes every nonempty proper subset stabilizer trivial. -/
theorem stabilizer_trivial
    (hp : Nat.Prime (Fintype.card G))
    {s : Finset G} (hne : s ≠ ∅) (hproper : s ≠ Finset.univ)
    {g : G} (hg : translate g s = s) : g = 1 := by
  classical
  let H : Subgroup G := stabilizer s
  have hd : Fintype.card H ∣ Fintype.card G := by
    simpa only [Nat.card_eq_fintype_card] using H.card_subgroup_dvd_card
  let U : Finset G := (Finset.univ : Finset H).image (fun a : H => (a : G))
  have hUcard : U.card = Fintype.card H := by
    unfold U
    rw [Finset.card_image_of_injective _ (fun _ _ h => Subtype.ext h)]
    exact Finset.card_univ
  have hUmem : ∀ a : G, a ∈ U ↔ a ∈ H := by
    intro a
    constructor
    · intro ha
      obtain ⟨b, _, hb⟩ := Finset.mem_image.mp ha
      rw [← hb]
      exact b.property
    · intro ha
      exact Finset.mem_image.mpr ⟨⟨a, ha⟩, Finset.mem_univ _, rfl⟩
  rcases (Nat.dvd_prime hp).mp hd with hone | hfull
  · have hc : U.card = 1 := hUcard.trans hone
    obtain ⟨a, ha⟩ := Finset.card_eq_one.mp hc
    have hgU : g ∈ U := (hUmem g).mpr (show g ∈ H from hg)
    have h1U : (1 : G) ∈ U := (hUmem 1).mpr H.one_mem
    rw [ha, Finset.mem_singleton] at hgU h1U
    exact hgU.trans h1U.symm
  · have htop : U = Finset.univ := by
      apply Finset.eq_of_subset_of_card_le (Finset.subset_univ _)
      rw [Finset.card_univ, hUcard, hfull]
    have hall : ∀ a : G, translate a s = s := by
      intro a
      have ha : a ∈ U := by rw [htop]; exact Finset.mem_univ _
      exact (show a ∈ H from (hUmem a).mp ha)
    exact (hproper (eq_univ_of_all_translate hne hall)).elim

/-- Consequently each orbit of a nonempty proper subset is a free orbit. -/
theorem translate_injective
    (hp : Nat.Prime (Fintype.card G))
    {s : Finset G} (hne : s ≠ ∅) (hproper : s ≠ Finset.univ) :
    Function.Injective (fun g : G => translate g s) := by
  intro a b hab
  change translate a s = translate b s at hab
  have hfix : translate (b⁻¹ * a) s = s := by
    rw [translate_mul, hab, translate_cancel]
  have he : b⁻¹ * a = 1 := stabilizer_trivial hp hne hproper hfix
  calc
    a = b * (b⁻¹ * a) := by simp
    _ = b := by rw [he, mul_one]

def representative (s : Finset G) : Finset G :=
  Classical.epsilon (fun t : Finset G => ∃ g : G, translate g s = t)

theorem representative_spec (s : Finset G) :
    ∃ g : G, translate g s = representative s := by
  unfold representative
  exact Classical.epsilon_spec (p := fun t : Finset G => ∃ g : G, translate g s = t)
    ⟨s, 1, translate_one s⟩

theorem representative_translate (g : G) (s : Finset G) :
    representative (translate g s) = representative s := by
  have he : (fun t : Finset G => ∃ a : G, translate a (translate g s) = t) =
      (fun t : Finset G => ∃ a : G, translate a s = t) := by
    funext t
    apply propext
    constructor
    · rintro ⟨a, ha⟩
      exact ⟨a * g, (translate_mul a g s).trans ha⟩
    · rintro ⟨a, ha⟩
      refine ⟨a * g⁻¹, ?_⟩
      rw [← translate_mul, mul_assoc, inv_mul_cancel, mul_one, ha]
  unfold representative
  rw [he]

theorem representative_idempotent (s : Finset G) :
    representative (representative s) = representative s := by
  obtain ⟨g, hg⟩ := representative_spec s
  calc
    representative (representative s) = representative (translate g s) :=
      congrArg representative hg.symm
    _ = representative s := representative_translate g s

theorem good_representative {s : Finset G} (hs : Good s) :
    Good (representative s) := by
  obtain ⟨g, hg⟩ := representative_spec s
  rw [← hg]
  exact good_translate g hs

/-- Select exactly one member of each orbit in A. -/
def representatives (A : Finset (Finset G)) : Finset (Finset G) :=
  A.filter (fun s => representative s = s)

/-- The disjoint-union orbit formula, expressed as a finite-sum bijection. -/
theorem sum_by_orbits
    {M : Type*} [AddCommMonoid M]
    (hp : Nat.Prime (Fintype.card G))
    (A : Finset (Finset G))
    (hA : ∀ s : Finset G, s ∈ A ↔ Good s)
    (w : Finset G → M) :
    (∑ s ∈ A, w s) =
      ∑ s ∈ representatives A, ∑ g : G, w (translate g s) := by
  classical
  symm
  calc
    (∑ s ∈ representatives A, ∑ g : G, w (translate g s)) =
        ∑ z ∈ (representatives A).product (Finset.univ : Finset G),
          w (translate z.2 z.1) := (Finset.sum_product (representatives A) (Finset.univ : Finset G)
            (fun z : Finset G × G => w (translate z.2 z.1))).symm
    _ = ∑ s ∈ A, w s := ?_
  refine Finset.sum_bij
    (fun p _ => translate p.2 p.1) ?_ ?_ ?_ ?_
  · intro p hp'
    obtain ⟨hs, _⟩ := Finset.mem_product.mp hp'
    obtain ⟨hsA, _⟩ := Finset.mem_filter.mp hs
    exact (hA _).mpr (good_translate p.2 ((hA _).mp hsA))
  · rintro ⟨s, g⟩ hsg ⟨t, h⟩ hth he
    obtain ⟨hs, _⟩ := Finset.mem_product.mp hsg
    obtain ⟨ht, _⟩ := Finset.mem_product.mp hth
    obtain ⟨hsA, hsrep⟩ := Finset.mem_filter.mp hs
    obtain ⟨_, htrep⟩ := Finset.mem_filter.mp ht
    change translate g s = translate h t at he
    change representative s = s at hsrep
    change representative t = t at htrep
    have hst : s = t := by
      have e := congrArg representative he
      rw [representative_translate, representative_translate,
        hsrep, htrep] at e
      exact e
    subst t
    have hsGood : Good s := (hA s).mp hsA
    have hgh : g = h :=
      translate_injective hp hsGood.1 hsGood.2.1 he
    subst h
    rfl
  · intro s hs
    have hsGood := (hA s).mp hs
    obtain ⟨g, hg⟩ := representative_spec s
    refine ⟨(representative s, g⁻¹), ?_, ?_⟩
    · apply Finset.mem_product.mpr
      refine ⟨Finset.mem_filter.mpr ⟨?_, representative_idempotent s⟩,
        Finset.mem_univ _⟩
      exact (hA _).mpr (good_representative hsGood)
    · change translate g⁻¹ (representative s) = s
      rw [← hg, translate_cancel]
  · intro p _
    rfl

end Translation

section Expansion

variable {G : Type*} [Group G] [Fintype G] [DecidableEq G]
variable {R : Type*} [CommRing R]

/-- The intermediate subsets, with the empty, full, and singleton subsets removed. -/
def middleSubsets (G : Type*) [Group G] [Fintype G] [DecidableEq G] :
    Finset (Finset G) :=
  (((Finset.univ : Finset G).powerset.erase Finset.univ).erase ∅) \
    ((Finset.univ : Finset G).image (fun g => ({g} : Finset G)))

theorem mem_middleSubsets (s : Finset G) :
    s ∈ middleSubsets G ↔ Good s := by
  classical
  have hsingle :
      s ∈ (Finset.univ : Finset G).image (fun g => ({g} : Finset G)) ↔
        s.card = 1 := by
    rw [Finset.card_eq_one]
    constructor
    · intro hs
      obtain ⟨g, _, hg⟩ := Finset.mem_image.mp hs
      exact ⟨g, hg.symm⟩
    · rintro ⟨g, hg⟩
      exact Finset.mem_image.mpr ⟨g, Finset.mem_univ _, hg.symm⟩
  unfold middleSubsets Good
  rw [Finset.mem_sdiff, hsingle, Finset.mem_erase, Finset.mem_erase,
    Finset.mem_powerset]
  constructor
  · rintro ⟨⟨hne, hproper, _⟩, hnotone⟩
    have hpos : 0 < s.card :=
      Finset.card_pos.mpr (Finset.nonempty_iff_ne_empty.mpr hne)
    exact ⟨hne, hproper, by omega⟩
  · rintro ⟨hne, hproper, hcard⟩
    exact ⟨⟨hne, hproper, Finset.subset_univ _⟩, by omega⟩

/-- Extract the intermediate-degree part of the product expansion. -/
theorem expansion_middle
    (hp : Nat.Prime (Fintype.card G)) (f : G → R) :
    (∏ g : G, (1 + f g)) -
      (1 + (∑ g : G, f g) + ∏ g : G, f g) =
      ∑ s ∈ middleSubsets G, ∏ g ∈ s, f g := by
  classical
  let U : Finset G := Finset.univ
  let P : Finset (Finset G) := U.powerset
  let D : Finset (Finset G) := (P.erase U).erase ∅
  let L : Finset (Finset G) := U.image (fun g => ({g} : Finset G))
  let w : Finset G → R := fun s => ∏ g ∈ s, f g
  have hcard : 2 ≤ U.card := by
    simpa [U] using hp.two_le
  have hU : U ∈ P := Finset.mem_powerset.mpr (Finset.Subset.refl _)
  have hne : U ≠ ∅ := by
    intro h
    rw [h, Finset.card_empty] at hcard
    omega
  have hempty : (∅ : Finset G) ∈ P.erase U := by
    exact Finset.mem_erase.mpr
      ⟨Ne.symm hne, Finset.mem_powerset.mpr (Finset.empty_subset _)⟩
  have hLD : L ⊆ D := by
    intro s hs
    obtain ⟨g, hg, rfl⟩ := Finset.mem_image.mp hs
    have hproper : ({g} : Finset G) ≠ U := by
      intro he
      have hc := congrArg Finset.card he
      rw [Finset.card_singleton] at hc
      omega
    exact Finset.mem_erase.mpr ⟨by simp,
      Finset.mem_erase.mpr ⟨hproper,
        Finset.mem_powerset.mpr (Finset.singleton_subset_iff.mpr hg)⟩⟩
  have hexpand : (∏ g : G, (1 + f g)) = ∑ s ∈ P, w s := by
    change (∏ g ∈ U, (1 + f g)) = ∑ s ∈ U.powerset, ∏ g ∈ s, f g
    simp only [add_comm (1 : R), Finset.prod_add, Finset.prod_const_one,
      mul_one]
  have hsingle : (∑ s ∈ L, w s) = ∑ g : G, f g := by
    unfold L
    rw [Finset.sum_image]
    · simp [w, U]
    · intro a _ b _ h
      simpa using h
  have hfull : (∑ s ∈ P.erase U, w s) + w U = ∑ s ∈ P, w s :=
    Finset.sum_erase_add _ _ hU
  have hzero : (∑ s ∈ D, w s) + w ∅ = ∑ s ∈ P.erase U, w s :=
    Finset.sum_erase_add _ _ hempty
  have hsplit : (∑ s ∈ D \ L, w s) + (∑ s ∈ L, w s) =
      ∑ s ∈ D, w s := Finset.sum_sdiff hLD
  have hwzero : w ∅ = 1 := by simp [w]
  have hwfull : w U = ∏ g : G, f g := rfl
  change (∏ g : G, (1 + f g)) -
    (1 + (∑ g : G, f g) + ∏ g : G, f g) = ∑ s ∈ D \ L, w s
  rw [hexpand, ← hfull, ← hzero, ← hsplit, hsingle, hwzero, hwfull]
  ring

end Expansion

section RingAction

variable {G : Type*} [Group G] [DecidableEq G]
variable {R : Type*} [CommRing R]

/-- The monomial associated with a finite subset of the group. -/
def monomial (rho : G →* (R ≃+* R)) (x : R) (s : Finset G) : R :=
  ∏ g ∈ s, rho g x

/-- Translation of a subset acts on its monomial by the given automorphism. -/
theorem map_monomial (rho : G →* (R ≃+* R)) (x : R)
    (g : G) (s : Finset G) :
    rho g (monomial rho x s) = monomial rho x (translate g s) := by
  unfold monomial translate
  rw [map_prod, Finset.prod_image]
  · apply Finset.prod_congr rfl
    intro a _
    rw [map_mul]
    rfl
  · intro a _ b _ h
    exact mul_left_cancel h

/-- A product of at least two elements of J belongs to J squared. -/
theorem prod_mem_ideal_sq
    (J : Ideal R) (f : G → R) (hf : ∀ g : G, f g ∈ J)
    (s : Finset G) (hs : 2 ≤ s.card) :
    (∏ g ∈ s, f g) ∈ J ^ 2 := by
  classical
  have hlt : 1 < s.card := hs
  obtain ⟨a, ha, b, hb, hab⟩ := Finset.one_lt_card.mp hlt
  have hb' : b ∈ s.erase a := Finset.mem_erase.mpr ⟨Ne.symm hab, hb⟩
  have hprod :
      (∏ g ∈ s, f g) =
        (f a * f b) * ∏ g ∈ (s.erase a).erase b, f g := by
    calc
      (∏ g ∈ s, f g) = f a * ∏ g ∈ s.erase a, f g :=
        (Finset.mul_prod_erase s f ha).symm
      _ = f a * (f b * ∏ g ∈ (s.erase a).erase b, f g) := by
        rw [Finset.mul_prod_erase _ _ hb']
      _ = _ := (mul_assoc _ _ _).symm
  rw [hprod, pow_two, mul_comm (f a * f b)]
  exact (J * J).mul_mem_left _ (Ideal.mul_mem_mul (hf a) (hf b))

theorem monomial_mem_ideal_sq
    (rho : G →* (R ≃+* R)) (J : Ideal R)
    (hJ : ∀ (g : G) (z : R), z ∈ J → rho g z ∈ J)
    {x : R} (hx : x ∈ J) {s : Finset G} (hs : 2 ≤ s.card) :
    monomial rho x s ∈ J ^ 2 := by
  exact prod_mem_ideal_sq J (fun g => rho g x) (fun g => hJ g x hx) s hs

end RingAction

section Main

variable {G : Type*} [Group G] [Fintype G]
variable {R : Type*} [CommRing R]

/--
For an action of a group of prime cardinality by ring automorphisms,
the intermediate terms in the norm expansion are the additive trace
of an element of the square of the stable ideal.
-/
theorem prime_norm_expansion
    (hp : Nat.Prime (Fintype.card G))
    (rho : G →* (R ≃+* R))
    (J : Ideal R)
    (hJ : ∀ (g : G) (z : R), z ∈ J → rho g z ∈ J)
    (x : R) (hx : x ∈ J) :
    ∃ y ∈ J ^ 2,
      (∏ g : G, (1 + rho g x)) -
        (1 + (∑ g : G, rho g x) + ∏ g : G, rho g x) =
          ∑ g : G, rho g y := by
  classical
  let A : Finset (Finset G) := middleSubsets G
  let B : Finset (Finset G) := representatives A
  let w : Finset G → R := monomial rho x
  have hA : ∀ s : Finset G, s ∈ A ↔ Good s :=
    fun s => mem_middleSubsets s
  refine ⟨∑ s ∈ B, w s, ?_, ?_⟩
  · apply Submodule.sum_mem
    intro s hs
    have hsA : s ∈ A := (Finset.mem_filter.mp hs).1
    have hsGood : Good s := (hA s).mp hsA
    exact monomial_mem_ideal_sq rho J hJ hx hsGood.2.2
  · calc
      (∏ g : G, (1 + rho g x)) -
          (1 + (∑ g : G, rho g x) + ∏ g : G, rho g x)
          = ∑ s ∈ A, w s :=
            expansion_middle hp (fun g => rho g x)
      _ = ∑ s ∈ B, ∑ g : G, w (translate g s) :=
            sum_by_orbits hp A hA w
      _ = ∑ s ∈ B, ∑ g : G, rho g (w s) := by
            apply Finset.sum_congr rfl
            intro s _
            apply Finset.sum_congr rfl
            intro g _
            exact (map_monomial rho x g s).symm
      _ = ∑ g : G, ∑ s ∈ B, rho g (w s) := Finset.sum_comm
      _ = ∑ g : G, rho g (∑ s ∈ B, w s) := by
            apply Finset.sum_congr rfl
            intro g _
            rw [map_sum]

end Main

end CyclicPrimeNorm

universe u

namespace NumberField

namespace Ramification

section NormCongruence

variable (F : Type u) [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F]
variable (K : Type u) [Field K] [ValuativeRel K] [TopologicalSpace K]
  [IsNonarchimedeanLocalField K]
variable [Algebra F K] [FiniteDimensional F K]
variable [IsGalois F K] [Finite Gal(K/F)] [IsCyclic Gal(K/F)] [Fact (Nat.card Gal(K/F)).Prime]
variable [(ValuativeRel.valuation F).HasExtension (ValuativeRel.valuation K)]
variable [IsDedekindDomain (ValuativeRel.valuation F).valuationSubring]
variable [IsDedekindDomain (ValuativeRel.valuation K).valuationSubring]

noncomputable def normOneAddDifference {F K : Type u} [Field F] [Field K] [Algebra F K]
    (γ : K) : F :=
  Algebra.norm F (1 + γ) - (1 + Algebra.trace F K γ + Algebra.norm F γ)

/-- Defining expression of `normOneAddDifference`: it is
`Algebra.norm F (1 + γ) - (1 + Algebra.trace F K γ + Algebra.norm F γ)`. -/
theorem normOneAddDifference_def {F K : Type u} [Field F] [Field K] [Algebra F K] (γ : K) :
    normOneAddDifference (F := F) (K := K) γ =
      Algebra.norm F (1 + γ) - (1 + Algebra.trace F K γ + Algebra.norm F γ) :=
  rfl

set_option maxRecDepth 1500 in

theorem norm_one_add_congr_traceIdeal
    {s : ℕ} (hs : 0 < s) (γ : (ValuativeRel.valuation K).valuationSubring)
    (hγ : γ ∈ IsLocalRing.maximalIdeal (ValuativeRel.valuation K).valuationSubring ^ s) :
    ∃ d ∈ traceIdeal F K (2 * s), (d : F) = normOneAddDifference (F := F) (γ : K) := by
  classical
  let R := (ValuativeRel.valuation F).valuationSubring
  let S := (ValuativeRel.valuation K).valuationSubring
  letI : UniformSpace F := IsTopologicalAddGroup.rightUniformSpace F
  letI : IsUniformAddGroup F := isUniformAddGroup_of_addCommGroup (G := F)
  haveI : IsPrecomplete (IsLocalRing.maximalIdeal R) R := by
    change IsPrecomplete (IsLocalRing.maximalIdeal ↥(ValuativeRel.valuation F).integer) ↥(ValuativeRel.valuation F).integer
    infer_instance
  haveI : IsDiscreteValuationRing R := by
    change IsDiscreteValuationRing ↥(ValuativeRel.valuation F).integer
    infer_instance
  haveI : IsDiscreteValuationRing S := by
    change IsDiscreteValuationRing ↥(ValuativeRel.valuation K).integer
    infer_instance
  haveI : Finite (IsLocalRing.ResidueField S) := by
    change Finite (IsLocalRing.ResidueField ↥(ValuativeRel.valuation K).integer)
    infer_instance
  haveI : Module.IsTorsionFree R S :=
    Module.isTorsionFree_iff_algebraMap_injective.mpr (by
      intro a b h
      apply Subtype.ext
      apply (algebraMap F K).injective
      exact congrArg (fun x : S => (x : K)) h)
  haveI : Module.Finite R S :=
    finite_of_precompleteDVR_of_finite_residueField R S Module.Finite.of_finite
  have integral (x : S) : IsIntegral R (x : K) :=
    (Algebra.IsIntegral.isIntegral x).algebraMap
  have stable (g : Gal(K/F)) (x : S) : g (x : K) ∈ S := by
    have hg : IsIntegral R (g (x : K)) := (integral x).map (g.restrictScalars R).toAlgHom
    exact (Valuation.integer.integers (ValuativeRel.valuation K)).mem_of_integral
      (hg.tower_top (A := S))
  let action : Gal(K/F) →* (S ≃+* S) :=
    { toFun := fun g =>
        { toFun := fun x => ⟨g (x : K),stable g x⟩
          invFun := fun x => ⟨g.symm (x : K),stable g.symm x⟩
          left_inv := fun x => Subtype.ext (g.symm_apply_apply (x : K))
          right_inv := fun x => Subtype.ext (g.apply_symm_apply (x : K))
          map_mul' := fun x y => Subtype.ext (g.map_mul (x : K) (y : K))
          map_add' := fun x y => Subtype.ext (g.map_add (x : K) (y : K)) }
      map_one' := by ext x; rfl
      map_mul' := by intro g h; ext x; rfl }
  let J := IsLocalRing.maximalIdeal S ^ s
  have hstable (g : Gal(K/F)) (x : S) (hx : x ∈ J) : action g x ∈ J := by
    have hmap : Ideal.map (action g : S →+* S) J = J := by
      change Ideal.map (action g).toRingHom (IsLocalRing.maximalIdeal S ^ s) = _
      rw [Ideal.map_pow]
      exact congrArg (fun I : Ideal S => I ^ s) (IsLocalRing.map_ringEquiv_maximalIdeal (action g))
    rw [← hmap]
    exact Ideal.mem_map_of_mem _ hx
  letI : Fintype Gal(K/F) := AlgEquiv.fintype F K
  have hp : Nat.Prime (Fintype.card Gal(K/F)) := by
    rw [← Nat.card_eq_fintype_card]
    exact Fact.out
  obtain ⟨z,hz,hidentity⟩ := CyclicPrimeNorm.prime_norm_expansion hp action J hstable γ hγ
  have hz' : z ∈ IsLocalRing.maximalIdeal S ^ (2*s) := by
    simpa [J, ← pow_mul, mul_comm] using hz
  have hint : IsIntegral R (Algebra.trace F K (z : K)) := Algebra.isIntegral_trace (integral z)
  let d : R := ⟨Algebra.trace F K (z : K),
    (Valuation.integer.integers (ValuativeRel.valuation F)).mem_of_integral hint⟩
  refine ⟨d, Ideal.subset_span ⟨z, hz', rfl⟩, ?_⟩
  apply (algebraMap F K).injective
  have h := congrArg S.toSubring.subtype hidentity
  simp only [map_sub, map_add, map_one, map_sum, map_prod] at h
  change (∏ g : Gal(K/F), (1 + g (γ : K))) -
    (1 + ∑ g : Gal(K/F), g (γ : K) + ∏ g : Gal(K/F), g (γ : K)) =
    ∑ g : Gal(K/F), g (z : K) at h
  simp only [d, normOneAddDifference, map_sub, map_add, map_one,
    Algebra.norm_eq_prod_automorphisms, trace_eq_sum_automorphisms, map_add, map_one]
  exact h.symm

theorem norm_one_add_congr_traceIdeal_quotient
    {s : ℕ} (hs : 0 < s) (γ : (ValuativeRel.valuation K).valuationSubring)
    (hγ : γ ∈ IsLocalRing.maximalIdeal (ValuativeRel.valuation K).valuationSubring ^ s) :
    ∃ d : (ValuativeRel.valuation F).valuationSubring,
      (d : F) = normOneAddDifference (F := F) (γ : K) ∧
        Ideal.Quotient.mk (traceIdeal F K (2 * s)) d = 0 := by
  obtain ⟨d, hd, hval⟩ := norm_one_add_congr_traceIdeal F K hs γ hγ
  exact ⟨d, hval, Ideal.Quotient.eq_zero_iff_mem.mpr hd⟩

end NormCongruence

end Ramification

end NumberField
