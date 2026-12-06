/-
Authors: Yankun Wang
-/

module
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.ANTLocal.IntRAM
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch4.Theorem_4_3_1
public import Mathlib.Data.List.OfFn

public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch4.Theorem_4_3_2_ChineseRemainder
import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.ReasLib.ANTLocalIntegration.Ch2.Theorem_2_4_1
public import Mathlib.Data.Nat.Size
public import Mathlib.Analysis.Asymptotics.Defs
public import Mathlib.Order.Filter.AtTopBot.Basic

/-!
# Theorem 4.3.2 (source Theorem 4.6, §4.3): the effective Chinese remainder theorem

Source (Shoup, §4.3, internally numbered Theorem 4.6): suppose we are given integers
`n₁, …, n_k` and `a₁, …, a_k`, where the family `{nᵢ}ᵢ` is pairwise relatively prime, and where
`nᵢ > 1` and `0 ≤ aᵢ < nᵢ` for `i = 1, …, k`. Let `n := ∏ᵢ nᵢ`. Then in time `O(len(n)²)` we can
compute the unique integer `a` satisfying `0 ≤ a < n` and `a ≡ aᵢ (mod nᵢ)` for `i = 1, …, k`.

Formalization map. The finite family `i = 1, …, k` is carried by a `Finset` `t` over an index type
`ι`, matching the canonical owner `Nat.chineseRemainderOfFinset` and the sibling item
`Ch2.Theorem_2_4_1`. The moduli are `s i` and the residues `aFam i`; the source's `nᵢ > 1` is kept as
the explicit hypothesis `hs1`, and `0 ≤ aᵢ < nᵢ` as `ha` (the lower bound is automatic for `ℕ`). The
representative datum and its congruence/bound/uniqueness companions, together with the `len(n)²` cost
datum, live in the sibling foundation module `Ch4.Theorem_4_3_2_ChineseRemainder`; this target keeps
the labeled source-facing statement and the canonical reuse anchors.

The executable effective CRT proof is in the public chapter entry.
-/

@[expose] public section

open scoped Function

universe u

namespace CRT

/-- Theorem 4.3.2 (source Theorem 4.6, §4.3): the effective Chinese remainder theorem. For a
pairwise relatively prime family of moduli `s` over `t` with `1 < s i`, and residues `aFam` with
`aFam i < s i`, there is a unique integer `a` in the range `[0, ∏ i ∈ t, s i)` satisfying every
congruence `a ≡ aFam i (mod s i)`. Existence and uniqueness are bundled because the source asserts
them jointly; the computed witness is the explicit datum `CRT.remainder`, and the cost clause
`O(len(n)²)` is recorded separately in the foundation module as `CRT.costBound` /
`CRT.costBound_isBigO`. -/
theorem existsUnique_effective_chineseRemainder {ι : Type u} (s : ι → ℕ) (t : Finset ι)
    (aFam : ι → ℕ) (hs1 : ∀ i ∈ t, 1 < s i) (ha : ∀ i ∈ t, aFam i < s i)
    (hcop : Set.Pairwise t (Function.onFun Nat.Coprime s)) :
    ∃ a : ℕ,
      (∀ i ∈ t, a ≡ aFam i [MOD s i])
        ∧ a < ∏ i ∈ t, s i
        ∧ (∀ w : ℕ, (∀ i ∈ t, w ≡ aFam i [MOD s i]) → w < ∏ i ∈ t, s i → w = a) :=
  by
    have hs (i : ι) (hi : i ∈ t) : s i ≠ 0 := (lt_trans Nat.zero_lt_one (hs1 i hi)).ne'
    let a := Nat.chineseRemainderOfFinset aFam s t hs hcop
    refine ⟨a, a.property, Nat.chineseRemainderOfFinset_lt_prod aFam s hs hcop, ?_⟩
    intro w hw hlt
    have hm : (↑(a : ℕ) : ℤ) ≡ (w : ℤ) [ZMOD (↑(∏ i ∈ t, s i : ℕ) : ℤ)] := by
      simpa only [Nat.cast_prod] using
        (CRT.crtSolution_unique_modEq (aFam := fun i ↦ (aFam i : ℤ)) hs hcop
          (a := ((a : ℕ) : ℤ)) (CRT.isCRTSolution_iff.mpr (fun i hi ↦ Int.natCast_modEq_iff.mpr (a.property i hi))) (w : ℤ)).mp
          (CRT.isCRTSolution_iff.mpr (fun i hi ↦ Int.natCast_modEq_iff.mpr (hw i hi)))
    exact (Int.natCast_modEq_iff.mp hm).symm.eq_of_lt_of_lt hlt
      (Nat.chineseRemainderOfFinset_lt_prod aFam s hs hcop)


/-- Explicit CRT reconstruction using the cofactor inverses from the source. -/
def sourceReconstruct {k : ℕ} (moduli residues : Fin k → ℕ) : ℕ :=
  let n : ℕ := ∏ i, moduli i
  let sum : ℤ := ∑ i, (residues i : ℤ) * (n / moduli i : ℕ) *
    ANT.Ch4.inverseMod (moduli i) ((n / moduli i) % moduli i)
  (sum % (n : ℤ)).toNat

/-- The cofactor-inverse formula returns the unique canonical CRT representative. -/
theorem sourceReconstruct_spec {k : ℕ} (moduli residues : Fin k → ℕ)
    (hpos : ∀ i, 1 < moduli i ∧ residues i < moduli i)
    (hcop : Pairwise (fun i j ↦ Nat.Coprime (moduli i) (moduli j))) :
    sourceReconstruct moduli residues < ∏ i, moduli i ∧
    (∀ i, sourceReconstruct moduli residues ≡ residues i [MOD moduli i]) ∧
    (∀ w : ℕ, w < ∏ i, moduli i → (∀ i, w ≡ residues i [MOD moduli i]) →
      w = sourceReconstruct moduli residues) := by
  classical
  let n : ℕ := ∏ i, moduli i
  let c (i : Fin k) := n / moduli i
  let t (i : Fin k) : ℤ := (residues i : ℤ) * (c i : ℤ) *
    ANT.Ch4.inverseMod (moduli i) (c i % moduli i)
  let z : ℤ := (∑ i, t i) % (n : ℤ)
  have hm i : 0 < moduli i := (hpos i).1.pos
  have hn : 0 < (n : ℤ) := by exact_mod_cast Finset.prod_pos (fun i _ ↦ hm i)
  have hz : 0 ≤ z := Int.emod_nonneg _ hn.ne'
  change z.toNat < n ∧ (∀ i, z.toNat ≡ residues i [MOD moduli i]) ∧ _
  have hlt : z.toNat < n := by
    exact (Int.toNat_lt hz).2 (Int.emod_lt_of_pos (∑ i, t i) hn)
  have hcf (i : Fin k) : c i = ∏ j ∈ Finset.univ.erase i, moduli j := by
    dsimp [c, n]
    rw [← Finset.prod_erase_mul Finset.univ moduli (Finset.mem_univ i),
      Nat.mul_div_cancel _ (hm i)]
  have hd i : moduli i ∣ n := Finset.dvd_prod_of_mem moduli (Finset.mem_univ i)
  have hc (i : Fin k) : Nat.Coprime (c i) (moduli i) := by
    rw [hcf i, Nat.coprime_prod_left_iff]
    exact fun j hj ↦ hcop (Finset.ne_of_mem_erase hj)
  have hcongr (i : Fin k) : z.toNat ≡ residues i [MOD moduli i] := by
    have hcm : Nat.Coprime (c i % moduli i) (moduli i) := by
      unfold Nat.Coprime
      rw [← Nat.gcd_rec, Nat.gcd_comm]
      exact hc i
    have hinv := (ANT.Ch4.inverseMod_spec (moduli i) (c i % moduli i) (hm i)
      (Nat.mod_lt _ (hm i)) hcm).2.2
    have hmod : (c i % moduli i : ℕ) ≡ c i [MOD moduli i] := Nat.mod_modEq _ _
    have hterm : t i ≡ residues i [ZMOD (moduli i : ℤ)] := by
      have hh := ((Int.natCast_modEq_iff.mpr hmod).mul_right
        (ANT.Ch4.inverseMod (moduli i) (c i % moduli i))).symm.trans hinv
      simpa [t, mul_assoc] using hh.mul_left (residues i : ℤ)
    have hsum : (∑ j, t j) ≡ t i [ZMOD (moduli i : ℤ)] := by
      apply (ZMod.intCast_eq_intCast_iff _ _ (moduli i)).mp
      rw [Int.cast_sum]
      refine Finset.sum_eq_single i ?_ (fun h ↦ (h (Finset.mem_univ i)).elim)
      intro j hj hji
      have hij : moduli i ∣ c j := by
        rw [hcf j]
        exact Finset.dvd_prod_of_mem moduli (Finset.mem_erase.mpr ⟨Ne.symm hji, Finset.mem_univ _⟩)
      have hz' : (c j : ℤ) ≡ 0 [ZMOD (moduli i : ℤ)] :=
        Int.modEq_zero_iff_dvd.mpr (Int.natCast_dvd_natCast.mpr hij)
      rw [← Int.cast_zero]
      apply (ZMod.intCast_eq_intCast_iff _ _ (moduli i)).mpr
      simpa [t] using ((hz'.mul_left (residues j : ℤ)).mul_right
        (ANT.Ch4.inverseMod (moduli j) (c j % moduli j)))
    apply Int.natCast_modEq_iff.mp
    rw [Int.toNat_of_nonneg hz]
    exact ((Int.mod_modEq (∑ j, t j) n).of_dvd (Int.natCast_dvd_natCast.mpr (hd i))).trans
      (hsum.trans hterm)
  refine ⟨hlt, hcongr, ?_⟩
  intro w hw hcongrw
  have hp : Set.Pairwise (Finset.univ : Finset (Fin k)) (Function.onFun Nat.Coprime moduli) := by
    intro i hi j hj hij
    exact hcop hij
  exact (CRT.eq_remainder_of_modEq moduli Finset.univ residues
    (fun i _ ↦ (hm i).ne') hp (fun i _ ↦ hcongrw i) hw).trans
    (CRT.eq_remainder_of_modEq moduli Finset.univ residues
      (fun i _ ↦ (hm i).ne') hp (fun i _ ↦ hcongr i) hlt).symm

end CRT

-- Theorem 4.3.2 (canonical reuse anchors): the canonical Chinese remainder owner and its range
-- bound and uniqueness lemmas, the product-modulus transport of pairwise congruences, the two-modulus
-- specialization, the chapter's `len` owner `Nat.size`, and the `=O[Filter.atTop]` cost idiom. These record
-- the source's vocabulary without introducing redundant aliases.
#check Nat.chineseRemainderOfFinset
#check Nat.chineseRemainderOfFinset_lt_prod
#check Nat.chineseRemainderOfList_modEq_unique
#check Nat.modEq_list_map_prod_iff
#check Nat.chineseRemainder
#check Nat.size
#check Asymptotics.IsBigO
