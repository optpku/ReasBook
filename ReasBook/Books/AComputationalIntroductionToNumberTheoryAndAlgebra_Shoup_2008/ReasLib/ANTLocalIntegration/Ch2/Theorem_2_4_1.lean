/-
Authors: Yankun Wang
-/

module

public import Mathlib.Data.Nat.ChineseRemainder
public import Mathlib.Data.Nat.ModEq
public import Mathlib.Data.Int.ModEq
public import Mathlib.Data.Nat.GCD.BigOperators
public import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch2.Remark_2_4_1

/-!
# Theorem 2.4.1: the Chinese remainder theorem

The source (Theorem 2.6) states: let `{nᵢ}ᵢ` for `i = 1, …, k` be a pairwise relatively prime family
of positive integers, and let `a₁, …, a_k` be arbitrary integers. Then there exists a solution `a ∈ ℤ`
to the system of congruences `a ≡ aᵢ (mod nᵢ)` for `i = 1, …, k`; moreover any `a' ∈ ℤ` is a solution
if and only if `a ≡ a' (mod n)`, where `n := ∏ᵢ nᵢ`.

The source's finite family `i = 1, …, k` is carried by a `Finset` `t` over an index type `ι`, matching
the canonical owner `Nat.chineseRemainderOfFinset`; the moduli `s i` are natural numbers and the
residues `aFam i` and candidate solutions `a` are signed integers, so the congruence carrier is the
integer congruence `Int.ModEq`, written `a ≡ aFam i [ZMOD s i]`. The setup dictionary ("relatively
prime in pairs") is reused from `Ch2.Remark_2_4_1.lean` rather than restated.

The present item is the theorem itself; the source's subsequent restatement that the reduction map
`τ` is a bijection is Remark 2.4.3 and is not repeated here.
-/

public section

universe u

namespace CRT

/-- The source's "system of congruences" `a ≡ aᵢ (mod nᵢ)` for `i = 1, …, k`: the candidate
solution `a : ℤ` is congruent to the residue `aFam i` modulo the modulus `s i` for every index
`i ∈ t`. This is the transparent hypothesis form of the system, kept as a `∀`-indexed predicate so
that later items may assume "`a` is a solution" and rewrite it congruence by congruence with
`isCRTSolution_iff`. -/
def IsCRTSolution {ι : Type u} (s : ι → ℕ) (t : Finset ι) (aFam : ι → ℤ) (a : ℤ) : Prop :=
  ∀ i ∈ t, a ≡ aFam i [ZMOD s i]

/-- Unfolding of `IsCRTSolution`: an integer `a` solves the system of congruences for the moduli `s`
and residues `aFam` exactly when `a ≡ aFam i [ZMOD s i]` for every index `i ∈ t`. -/
theorem isCRTSolution_iff {ι : Type u} {s : ι → ℕ} {t : Finset ι} {aFam : ι → ℤ} {a : ℤ} :
    IsCRTSolution s t aFam a ↔ ∀ i ∈ t, a ≡ aFam i [ZMOD s i] :=
  Iff.rfl

/-- Theorem 2.4.1 (1): let `{s i}` for `i ∈ t` be a pairwise relatively prime family of positive
integers, and let `aFam i` be arbitrary integers. Then there exists a solution `a ∈ ℤ` to the system
of congruences `a ≡ aFam i [ZMOD s i]` for all `i ∈ t`. The canonical witness is the value of
`Nat.chineseRemainderOfFinset` on the residues, bridged by
`crtSolution_modEq_chineseRemainderOfFinset`. -/
theorem exists_crtSolution {ι : Type u} {s : ι → ℕ} {t : Finset ι} {aFam : ι → ℤ}
    (hs : ∀ i ∈ t, s i ≠ 0)
    (pp : Set.Pairwise t (Function.onFun Nat.Coprime s)) :
    ∃ a : ℤ, IsCRTSolution s t aFam a :=
  by
    let f := fun i ↦ (aFam i % (s i : ℤ)).toNat
    let c := Nat.chineseRemainderOfFinset f s t hs pp
    refine ⟨(c : ℕ), fun i hi ↦ ?_⟩
    have hne : (s i : ℤ) ≠ 0 := by exact_mod_cast hs i hi
    have hc : ((c : ℕ) : ℤ) ≡ (f i : ℤ) [ZMOD s i] := Int.natCast_modEq_iff.mpr (c.prop i hi)
    dsimp [f] at hc
    rw [Int.toNat_of_nonneg (Int.emod_nonneg _ hne)] at hc
    exact hc.trans (Int.mod_modEq _ _)

/-- Theorem 2.4.1 (2): under the source's setup, if `a ∈ ℤ` is a solution to the system of
congruences `a ≡ aFam i [ZMOD s i]` for `i ∈ t`, then any integer `a'` is a solution to the system
if and only if `a ≡ a' [ZMOD ∏ i ∈ t, s i]`, where `∏ i ∈ t, s i` is the source's product modulus
`n := ∏ᵢ nᵢ`. Thus all solutions form a single congruence class modulo the product of the moduli. -/
theorem crtSolution_unique_modEq {ι : Type u} {s : ι → ℕ} {t : Finset ι} {aFam : ι → ℤ} {a : ℤ}
    (hs : ∀ i ∈ t, s i ≠ 0)
    (pp : Set.Pairwise t (Function.onFun Nat.Coprime s))
    (ha : IsCRTSolution s t aFam a) :
    ∀ a' : ℤ, IsCRTSolution s t aFam a' ↔ a ≡ a' [ZMOD ∏ i ∈ t, s i] :=
  by
    classical
    have cast_prod (u : Finset ι) : (↑(∏ j ∈ u, s j : ℕ) : ℤ) = ∏ j ∈ u, (s j : ℤ) := by
      induction u using Finset.induction_on with
      | empty => simp
      | insert i u hi ih => simp [Finset.prod_insert hi, Nat.cast_mul, ih]
    intro a'
    constructor
    · intro ha'
      have aux : ∀ u : Finset ι, u ⊆ t → a ≡ a' [ZMOD (↑(∏ i ∈ u, s i : ℕ) : ℤ)] := by
        intro u
        induction u using Finset.induction_on with
        | empty =>
          intro _
          simp [Int.modEq_iff_dvd]
        | insert i u hi ih =>
          intro hsub
          have hit : i ∈ t := hsub (Finset.mem_insert_self i u)
          have hut : u ⊆ t := fun j hj ↦ hsub (Finset.mem_insert_of_mem hj)
          have hc : Nat.Coprime (s i) (∏ j ∈ u, s j) :=
            Nat.Coprime.prod_right (fun j hj ↦ pp hit (hut hj) (fun h ↦ hi (h.symm ▸ hj)))
          rw [Finset.prod_insert hi, Nat.cast_mul]
          have hcast : (s i : ℤ).natAbs.Coprime (↑(∏ j ∈ u, s j : ℕ) : ℤ).natAbs := by
            simpa only [Int.natAbs_natCast] using hc
          exact (Int.modEq_and_modEq_iff_modEq_mul hcast).mp ⟨(ha i hit).trans (ha' i hit).symm, ih hut⟩
      simpa only [cast_prod t] using aux t (fun _ h ↦ h)
    · intro h i hi
      have hdiv : (s i : ℤ) ∣ (↑(∏ j ∈ t, s j : ℕ) : ℤ) := by
        exact_mod_cast Finset.dvd_prod_of_mem s hi
      rw [← cast_prod t] at h
      exact (h.of_dvd hdiv).symm.trans (ha i hi)

/-- Once a full-system solution a₀ is given, every other solution is
congruent to a₀ modulo the product. -/
theorem isCRTSolution_iff_pairwiseCoprime {ι : Type u} {s : ι → ℕ} {t : Finset ι}
    {aFam : ι → ℤ} (hs : ∀ i ∈ t, s i ≠ 0)
    (pp : Set.Pairwise t (Function.onFun Nat.Coprime s)) {a₀ a : ℤ}
    (ha₀ : IsCRTSolution s t aFam a₀) :
    IsCRTSolution s t aFam a ↔ a₀ ≡ a [ZMOD ∏ i ∈ t, s i] :=
  crtSolution_unique_modEq hs pp ha₀ a

/-- Theorem 2.4.1 (3): the system of congruences `a ≡ aFam i [ZMOD s i]` for `i ∈ t` has a
solution, and any two solutions are congruent modulo the product `∏ i ∈ t, s i` of the moduli. This
bundles the two clauses above into the source's single reading: "there exists a solution `a`;
moreover any `a'` is a solution if and only if `a ≡ a' (mod n)`". -/
theorem crtSolution_exists_and_unique {ι : Type u} {s : ι → ℕ} {t : Finset ι} {aFam : ι → ℤ}
    (hs : ∀ i ∈ t, s i ≠ 0)
    (pp : Set.Pairwise t (Function.onFun Nat.Coprime s)) :
    ∃ a : ℤ, IsCRTSolution s t aFam a ∧ ∀ a' : ℤ, IsCRTSolution s t aFam a' →
      a ≡ a' [ZMOD ∏ i ∈ t, s i] :=
  by
    obtain ⟨a, ha⟩ := exists_crtSolution hs pp
    exact ⟨a, ha, fun a' ha' ↦ (crtSolution_unique_modEq hs pp ha a').mp ha'⟩

/-- Bridge to the canonical owner: the computed residue `Nat.chineseRemainderOfFinset` of the
residues `aFam` (transported to `ℕ` by reduction modulo each modulus) is congruent to any solution
`a` of the system modulo the product modulus `∏ i ∈ t, s i`. This identifies the source's arbitrary
solution class with the canonical constructive solution, making the theorem usable for later
computation and transport. -/
theorem crtSolution_modEq_chineseRemainderOfFinset {ι : Type u} {s : ι → ℕ} {t : Finset ι}
    {aFam : ι → ℤ} (hs : ∀ i ∈ t, s i ≠ 0)
    (pp : Set.Pairwise t (Function.onFun Nat.Coprime s)) {a : ℤ}
    (ha : IsCRTSolution s t aFam a) :
    a ≡ (Nat.chineseRemainderOfFinset (fun i ↦ (aFam i % (s i : ℤ)).toNat) s t hs pp : ℕ)
      [ZMOD ∏ i ∈ t, s i] := by
        let f := fun i ↦ (aFam i % (s i : ℤ)).toNat
        let c := Nat.chineseRemainderOfFinset f s t hs pp
        apply (crtSolution_unique_modEq hs pp ha (c : ℕ)).mp
        intro i hi
        have hne : (s i : ℤ) ≠ 0 := by exact_mod_cast hs i hi
        have hc : ((c : ℕ) : ℤ) ≡ (f i : ℤ) [ZMOD s i] := Int.natCast_modEq_iff.mpr (c.prop i hi)
        dsimp [f] at hc
        rw [Int.toNat_of_nonneg (Int.emod_nonneg _ hne)] at hc
        exact hc.trans (Int.mod_modEq _ _)

-- Canonical mathlib owners of the Chinese remainder theorem underlying this item: the finite-family
-- producer and its range bound, the pairwise-coprimality and product-modulus API, and the integer
-- congruence dictionary used to state the source's system over `ℤ`.
#check Nat.chineseRemainderOfFinset
#check Nat.chineseRemainderOfFinset_lt_prod
#check Nat.chineseRemainderOfList_modEq_unique
#check Nat.modEq_list_map_prod_iff
#check Nat.coprime_prod_right_iff
#check Nat.modEq_and_modEq_iff_modEq_mul
#check Int.natCast_modEq_iff
#check Int.modEq_and_modEq_iff_modEq_mul
#check Int.ModEq.of_mul_left
#check Int.ModEq.of_mul_right
#check Finset.dvd_prod_of_mem
#check ZMod.chineseRemainder

end CRT

end
