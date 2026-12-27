/-
Copyright (c) 2026 Yankun Wang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yankun Wang
-/
module

public import NumberFields_Keune_2023.Ch18.Corollary_18_68_Log
public import NumberFields_Keune_2023.Ch18.Notation_18_4
public import NumberFields_Keune_2023.Ch18.Corollary_18_72_NormCoefficient
public import NumberFields_Keune_2023.Ch18.Lemma_18_64_NormRelation
public import Mathlib.Algebra.MonoidAlgebra.Defs
public import Mathlib.Data.Nat.Prime.Basic
public import NumberFields_Keune_2023.Ch18.Notation_18_45
public import Mathlib.FieldTheory.Galois.Abelian
public import Mathlib.NumberTheory.NumberField.DedekindZeta
public import Mathlib.GroupTheory.Sylow

/-! # Corollary 18.41 · Keune, *Number Fields* -/

@[expose] public section

noncomputable section

universe u

namespace NumberField

variable {K L : Type u} [Field K] [Field L] [Algebra K L] [NumberField K] [NumberField L]
  [FiniteDimensional K L]

open Classical in
/-- Helper: `Ω(G)` is invariant under a group isomorphism, transported by mapping subgroups. -/
theorem cyclicSubgroups_map_mulEquiv {G H : Type u} [Group G] [Group H] [Fintype G] [Fintype H]
    (e : G ≃* H) :
    (cyclicSubgroups G).image (fun J : Subgroup G ↦ J.map e.toMonoidHom) =
      cyclicSubgroups H := by
  classical
  ext J
  simp only [Finset.mem_image, cyclicSubgroups, Finset.mem_filter, Finset.mem_univ, true_and]
  constructor
  · rintro ⟨H, hH, rfl⟩
    letI := hH
    exact isCyclic_of_surjective _ (Subgroup.equivMapOfInjective H e.toMonoidHom e.injective).surjective
  · intro hJ
    letI := hJ
    refine ⟨J.map e.symm.toMonoidHom, ?_, ?_⟩
    · exact isCyclic_of_surjective _ (Subgroup.equivMapOfInjective J e.symm.toMonoidHom e.symm.injective).surjective
    · have he' : e.toMonoidHom.comp e.symm.toMonoidHom = MonoidHom.id H := by
        ext x
        exact e.apply_symm_apply x
      rw [Subgroup.map_map, he', Subgroup.map_id]

open Classical in
/-- Companion: in a finite commutative group `G` with `Nat.card G = p ^ 2` and `∀ g, g ^ p = 1`,
`Ω₀(G)` is exactly the collection of subgroups of order `p`. -/
theorem nontrivialCyclicSubgroups_eq_filter_card_of_prime_sq {G : Type u} [Group G] [Fintype G]
    [IsMulCommutative G] {p : ℕ} (hp : p.Prime) (hcard : Nat.card G = p ^ 2)
    (hexp : ∀ g : G, g ^ p = 1) :
    (cyclicSubgroups G).filter (fun H : Subgroup G ↦ Nat.card H = p) =
      nontrivialCyclicSubgroups G := by
  classical
  letI : Fact p.Prime := ⟨hp⟩
  ext H
  simp only [nontrivialCyclicSubgroups, Finset.mem_filter]
  refine and_congr_right fun hcy => ⟨?_, ?_⟩
  · intro hc hbot
    subst H
    exact hp.ne_one (hc.symm.trans (by simp))
  · intro hbot
    have hH : IsCyclic H := by simpa [cyclicSubgroups] using hcy
    letI := hH
    obtain ⟨g,hg⟩ := IsCyclic.exists_generator (α := H)
    have hg1 : (g : G) ≠ 1 := by
      intro h
      apply hbot
      apply le_bot_iff.mp
      intro x hx
      obtain ⟨n,hn⟩ := Subgroup.mem_zpowers_iff.mp (hg ⟨x,hx⟩)
      have hx' : (g : G) ^ n = x := congrArg (fun y : H => (y : G)) hn
      simpa [h] using hx'.symm
    have horder : orderOf (g : G) = p := orderOf_eq_prime (hexp _) hg1
    rw [← horder, ← Nat.card_zpowers]
    apply congrArg (fun J : Subgroup G => Nat.card J)
    apply le_antisymm
    · intro x hx
      obtain ⟨n,hn⟩ := Subgroup.mem_zpowers_iff.mp (hg ⟨x,hx⟩)
      exact Subgroup.mem_zpowers_iff.mpr ⟨n,congrArg (fun y : H => (y : G)) hn⟩
    · exact Subgroup.zpowers_le.mpr g.property

open Classical in
/-- Companion: every `H ∈ Ω₀(G)` for a finite commutative group `G` with `Nat.card G = p ^ 2` and
`∀ g, g ^ p = 1` is cyclic and has order `p`. -/
theorem mem_cyclicSubgroups_and_card_of_mem_nontrivialCyclicSubgroups_prime_sq {G : Type u}
    [Group G] [Fintype G] [IsMulCommutative G] {p : ℕ} (hp : p.Prime)
    (hcard : Nat.card G = p ^ 2) (hexp : ∀ g : G, g ^ p = 1) {H : Subgroup G}
    (hH : H ∈ nontrivialCyclicSubgroups G) :
    H ∈ cyclicSubgroups G ∧ Nat.card H = p := by
  rw [← nontrivialCyclicSubgroups_eq_filter_card_of_prime_sq hp hcard hexp] at hH
  exact Finset.mem_filter.mp hH

open Classical in
/-- Companion: an elementary abelian `p`-group `G` with `Nat.card G = p ^ 2` has exactly `p + 1`
nontrivial cyclic subgroups, i.e. `p + 1` subgroups of order `p`. -/
theorem card_nontrivialCyclicSubgroups_prime_sq {G : Type u} [Group G] [Fintype G]
    [IsMulCommutative G] {p : ℕ} (hp : p.Prime) (hcard : Nat.card G = p ^ 2)
    (hexp : ∀ g : G, g ^ p = 1) :
    (nontrivialCyclicSubgroups G).card = p + 1 := by
  classical
  letI : Fact p.Prime := ⟨hp⟩
  let I := {H : Subgroup G // H ∈ nontrivialCyclicSubgroups G}
  let T (H : I) := {x : H.val // x ≠ 1}
  have hsize (H : I) : Nat.card H.val = p :=
    (mem_cyclicSubgroups_and_card_of_mem_nontrivialCyclicSubgroups_prime_sq hp hcard hexp H.property).2
  have hg (H : I) (x : T H) : Subgroup.zpowers ((x.val : H.val) : G) = H.val := by
    apply Subgroup.eq_of_le_of_card_ge (Subgroup.zpowers_le.mpr x.val.property)
    have hx : (x.val : G) ≠ 1 := fun h => x.property (Subtype.ext h)
    rw [hsize H, Nat.card_zpowers, orderOf_eq_prime (hexp _) hx]
  let f : (Σ H : I, T H) → {g : G // g ≠ 1} :=
    fun y => ⟨y.2.val.val, fun he => y.2.property (Subtype.ext he)⟩
  have hf : Function.Bijective f := by
    constructor
    · intro a b hab
      rcases a with ⟨⟨H,hH⟩,⟨⟨x,hx⟩,hx'⟩⟩
      rcases b with ⟨⟨J,hJ⟩,⟨⟨y,hy⟩,hy'⟩⟩
      have he : x = y := congrArg Subtype.val hab
      subst y
      have heq : H = J := (hg ⟨H,hH⟩ ⟨⟨x,hx⟩,hx'⟩).symm.trans (hg ⟨J,hJ⟩ ⟨⟨x,hy⟩,hy'⟩)
      subst J
      rfl
    · rintro ⟨x,hx⟩
      have hmem : Subgroup.zpowers x ∈ nontrivialCyclicSubgroups G := by
        simpa [nontrivialCyclicSubgroups, cyclicSubgroups, Subgroup.zpowers_eq_bot, hx] using
          (inferInstance : IsCyclic (Subgroup.zpowers x))
      exact ⟨⟨⟨_,hmem⟩,⟨⟨x,Subgroup.mem_zpowers x⟩,fun h => hx (congrArg Subtype.val h)⟩⟩,rfl⟩
  let e := Equiv.ofBijective f hf
  have hnonone (α : Type u) [Group α] [Fintype α] : Fintype.card {x : α // x ≠ 1} = Fintype.card α - 1 := by
    rw [Fintype.card_subtype_compl (fun x : α => x = 1), Fintype.card_subtype_eq]
  have hT (H : I) : Fintype.card (T H) = p - 1 := by
    rw [← Nat.card_eq_fintype_card]
    have h := hnonone H.val
    simpa only [← Nat.card_eq_fintype_card,hsize H] using h
  have he := Fintype.card_congr e
  rw [Fintype.card_sigma,hnonone,← Nat.card_eq_fintype_card,hcard] at he
  simp only [hT,Finset.sum_const,Finset.card_univ,smul_eq_mul] at he
  change Fintype.card I * (p-1) = p^2-1 at he
  have hI : Fintype.card I = (nontrivialCyclicSubgroups G).card := by
    exact Fintype.card_coe _
  rw [hI] at he
  have hp2 := hp.two_le
  have hm : (p+1)*(p-1)=p^2-1 := by
    rw [Nat.mul_sub_left_distrib, mul_one, show (p+1)*p = p^2+p by ring]
    omega
  have hpos : 0 < p-1 := by omega
  exact Nat.eq_of_mul_eq_mul_right hpos (he.trans hm.symm)

open Classical in

theorem prod_dedekindZeta_ratio_eq_of_nontrivialCyclicSubgroups [IsGalois K L] {p : ℕ}
    (hp : p.Prime) (e : Gal(L/K) ≃* Multiplicative (ZMod p × ZMod p)) {s : ℂ} (hs : 1 < s.re)
    (hζ : ∀ H ∈ nontrivialCyclicSubgroups (Gal(L/K)),
      dedekindZeta (IntermediateField.fixedField H) s ≠ 0)
    (S : Finset (Subgroup Gal(L/K))) (hS : S = nontrivialCyclicSubgroups (Gal(L/K))) :
    dedekindZeta L s / dedekindZeta K s =
      ∏ H ∈ S, dedekindZeta (IntermediateField.fixedField H) s / dedekindZeta K s := by
  classical
  letI : Fact p.Prime := ⟨hp⟩
  letI : NeZero p := ⟨hp.ne_zero⟩
  have hc : Nat.card (Gal(L/K)) = p ^ 2 := by
    rw [Nat.card_congr e.toEquiv,Nat.card_eq_fintype_card,Fintype.card_multiplicative,
      Fintype.card_prod,ZMod.card,sq]
  have he : ∀ g : Gal(L/K), g ^ p = 1 := by
    intro g
    apply e.injective
    rw [map_pow,map_one]
    apply Multiplicative.toAdd.injective
    change p • (e g).toAdd = (0 : ZMod p × ZMod p)
    ext <;> simp [nsmul_eq_mul]
  letI := IsPGroup.isMulCommutative_of_card_eq_prime_sq (p:=p) hc
  have ht : S = subgroupsOfOrder (Gal(L/K)) p := by
    rw [hS,← nontrivialCyclicSubgroups_eq_filter_card_of_prime_sq hp hc he]
    ext H
    rw [Finset.mem_filter,mem_subgroupsOfOrder]
    exact ⟨And.right,fun h => ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ H,
      isCyclic_of_prime_card h⟩,h⟩⟩
  rw [ht]
  have hh := NormZeta.elog_cover _ (fun g hg =>
    existsUnique_mem_subgroupsOfOrder_of_ne_one hp hc he hg) hs
  have hterm (H : Subgroup (Gal(L/K))) (h : H ∈ subgroupsOfOrder (Gal(L/K)) p) :
      (Nat.card H:ℂ) * NormZeta.elog (IntermediateField.fixedField H) s =
        (p:ℂ) * NormZeta.elog (IntermediateField.fixedField H) s := by
    rw [(mem_subgroupsOfOrder _ _).mp h]
  have ha := card_subgroupsOfOrder hp hc he
  rw [Finset.sum_congr rfl hterm,← Finset.mul_sum,hc,ha,Nat.cast_pow,Nat.cast_add,Nat.cast_one,
    add_sub_cancel_right] at hh
  have hl : NormZeta.elog L s - NormZeta.elog K s =
      ∑ H ∈ subgroupsOfOrder (Gal(L/K)) p,
        (NormZeta.elog (IntermediateField.fixedField H) s - NormZeta.elog K s) := by
    rw [Finset.sum_sub_distrib,Finset.sum_const,nsmul_eq_mul,ha,Nat.cast_add,Nat.cast_one]
    apply mul_left_cancel₀ (show (p:ℂ) ≠ 0 from Nat.cast_ne_zero.mpr hp.ne_zero)
    linear_combination hh
  simpa only [Complex.exp_sum,Complex.exp_sub,NormZeta.elog_exp _ hs] using congrArg Complex.exp hl

theorem dedekindZeta_ratio_eq_prod_of_elementaryAbelian [IsGalois K L] {p : ℕ} [NeZero p]
    (hp : p.Prime) (e : Gal(L/K) ≃* Multiplicative (ZMod p × ZMod p)) {s : ℂ} (hs : 1 < s.re)
    (hζ : ∀ H ∈ nontrivialCyclicSubgroups (Gal(L/K)),
      dedekindZeta (IntermediateField.fixedField H) s ≠ 0) :
    dedekindZeta L s / dedekindZeta K s =
      ∏ H ∈ nontrivialCyclicSubgroups (Gal(L/K)),
        dedekindZeta (IntermediateField.fixedField H) s / dedekindZeta K s :=
  prod_dedekindZeta_ratio_eq_of_nontrivialCyclicSubgroups hp e hs hζ _ rfl

end NumberField
