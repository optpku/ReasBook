/-
Copyright (c) 2026 Yankun Wang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yankun Wang
-/
module

public import Mathlib.RingTheory.Filtration
public import Mathlib.Topology.Algebra.InfiniteSum.NatInt
public import Mathlib.FieldTheory.Galois.Notation
public import Mathlib.NumberTheory.NumberField.Basic
public import Mathlib.RingTheory.DedekindDomain.Different
public import Mathlib.RingTheory.Ideal.Over
public import NumberFields_Keune_2023.Ch10.Assumption_10_109
public import NumberFields_Keune_2023.Ch17.GaloisDifferentComparison
public import NumberFields_Keune_2023.Ch17.LocalRamificationGroupComparison
public import NumberFields_Keune_2023.Ch17.AdicCompletionLocalField
public import NumberFields_Keune_2023.Ch17.AdicCompletionValuationExtension
public import NumberFields_Keune_2023.Ch17.Corollary_17_78_GlobalDifferent
public import NumberFields_Keune_2023.Ch17.Corollary_17_78_RamificationGroup

/-! # Corollary 17.35 · Keune, *Number Fields* -/

@[expose] public section

noncomputable section

universe u

namespace NumberField.Ramification

variable {K L : Type u} [Field K] [NumberField K] [Field L] [NumberField L] [Algebra K L]
  [FiniteDimensional K L] [IsGalois K L]

/-- At a proper ideal, a field automorphism belonging to every lower
ramification group fixes all integers and therefore fixes their fraction field. -/
theorem eq_one_of_mem_all_ramificationGroupAt (q : Ideal (𝓞 L)) (hq : q ≠ ⊤)
    (g : Gal(L/K)) (hg : ∀ n : ℕ, g ∈ primeRamificationGroupAt q (n : ℤ)) : g = 1 := by
  have hfix (x : 𝓞 L) : g • x = x := by
    apply sub_eq_zero.mp
    apply (Submodule.mem_bot (R := 𝓞 L)).mp
    rw [← Ideal.iInf_pow_eq_bot_of_isDomain q hq]
    apply Ideal.mem_iInf.mpr
    intro n
    exact Ideal.pow_le_pow_right (by omega : n ≤ ((n : ℤ) + 1).toNat) (hg n x)
  have he : g.toRingHom = (1 : Gal(L/K)).toRingHom := by
    apply IsFractionRing.ringHom_ext (A := 𝓞 L)
    intro x
    exact congrArg (fun z : 𝓞 L ↦ (z : L)) (hfix x)
  ext x
  exact DFunLike.congr_fun he x

theorem exists_ramificationGroupAt_eq_bot (q : Ideal (𝓞 L)) (hq : q ≠ ⊤) :
    ∃ t : ℕ, ∀ n ≥ t, primeRamificationGroupAt (K := K) q (n : ℤ) = ⊥ := by
  classical
  have excludes (g : Gal(L/K)) : ∃ k : ℕ, g ∈ primeRamificationGroupAt q (k : ℤ) → g = 1 := by
    by_contra! hn
    exact (hn 0).2 (eq_one_of_mem_all_ramificationGroupAt q hq g (fun n ↦ (hn n).1))
  choose k hk using excludes
  refine ⟨Finset.univ.sup k, fun n hn ↦ le_antisymm ?_ bot_le⟩
  intro g hg
  apply (Subgroup.mem_bot).mpr
  apply hk g
  apply primeRamificationGroupAt_antitone q (a := (k g : ℤ)) (b := (n : ℤ)) _ hg
  exact_mod_cast (Finset.le_sup (Finset.mem_univ g) : k g ≤ Finset.univ.sup k).trans hn

theorem exists_tsum_ramificationGroupAt_eq_sum (q : Ideal (𝓞 L)) (hq : q ≠ ⊤) :
    ∃ t : ℕ, (∑' i : ℕ, (Nat.card (primeRamificationGroupAt (K := K) q (i : ℤ)) - 1)) =
      ∑ i ∈ Finset.range t, (Nat.card (primeRamificationGroupAt (K := K) q (i : ℤ)) - 1) := by
  obtain ⟨t, ht⟩ := exists_ramificationGroupAt_eq_bot (K := K) q hq
  refine ⟨t, tsum_eq_sum (fun i hi ↦ ?_)⟩
  rw [ht i (by simpa only [Finset.mem_range, not_lt] using hi)]
  simp

theorem globalDifferentExponent_eq_tsum_ramificationGroupAt {p : Ideal (𝓞 K)} (hp : p.IsPrime)
    (q : Ideal (𝓞 L)) (hq : q.IsMaximal) (hover : q.LiesOver p) :
    globalDifferentExponent (K := K) (L := L) q =
      ∑' i : ℕ, (Nat.card (primeRamificationGroupAt (K := K) (L := L) q (i : ℤ)) - 1) :=
  by
    letI : q.IsMaximal := hq
    letI : q.LiesOver p := hover
    have hpm : p.IsMaximal := Ideal.IsMaximal.of_isMaximal_liesOver q p
    let p' : IsDedekindDomain.HeightOneSpectrum (𝓞 K) :=
      ⟨p, hp, Ring.ne_bot_of_isMaximal_of_not_isField hpm (RingOfIntegers.not_isField K)⟩
    let q' : IsDedekindDomain.HeightOneSpectrum (𝓞 L) :=
      ⟨q, hq.isPrime, Ring.ne_bot_of_isMaximal_of_not_isField hq (RingOfIntegers.not_isField L)⟩
    letI : q'.asIdeal.LiesOver p'.asIdeal := hover
    let F := p'.adicCompletion K
    let E := q'.adicCompletion L
    obtain ⟨f, _, hc, hf⟩ := NumberField.HeightOneSpectrum.exists_injective_adicCompletionMap p' q'
    letI : Algebra F E := f.toAlgebra
    letI : ContinuousSMul F E := continuousSMul_of_algebraMap F E hc
    letI : IsScalarTower K F E := IsScalarTower.of_algebraMap_eq fun x ↦ by
      change algebraMap K E x = f (algebraMap K F x)
      rw [hf x]
      exact IsScalarTower.algebraMap_apply K L E x
    letI : ValuativeRel F := ValuativeRel.ofValuation (Valued.v : Valuation F (WithZero (Multiplicative ℤ)))
    letI : ValuativeRel E := ValuativeRel.ofValuation (Valued.v : Valuation E (WithZero (Multiplicative ℤ)))
    letI := Valuation.Compatible.ofValuation (Valued.v : Valuation F (WithZero (Multiplicative ℤ)))
    letI := Valuation.Compatible.ofValuation (Valued.v : Valuation E (WithZero (Multiplicative ℤ)))
    letI : IsNonarchimedeanLocalField F := adicCompletion_isNonarchimedeanLocalField p'
    letI : IsNonarchimedeanLocalField E := adicCompletion_isNonarchimedeanLocalField q'
    letI := adicCompletion_hasExtension_of_compatible p' q'
    letI : IsDedekindDomain (ValuativeRel.valuation E).valuationSubring :=
      inferInstanceAs (IsDedekindDomain (ValuativeRel.valuation E).integer)
    have hcomp := globalDifferentExponent_eq_localDifferentExponent_of_compatible p' q'
    letI := NumberField.HeightOneSpectrum.completionRankOne (K := K) p'
    letI := Valued.toNontriviallyNormedField F (WithZero (Multiplicative ℤ))
    letI := NumberField.HeightOneSpectrum.finiteDimensional_of_dense_global_image
      (K := K) (E := F) (q'.denseRange_algebraMap L)
    refine hcomp.trans ((NumberFieldText.Ch17.local_different_exponent_eq_ramification_sum F E).trans ?_)
    congr 1
    funext i
    rw [card_ramificationGroup_eq (LocalRamificationData.ofCompletion (p := p') (q := q')) i]

theorem tsum_ramificationGroupAt_eq_globalDifferentExponent {p : Ideal (𝓞 K)} (hp : p.IsPrime)
    (q : Ideal (𝓞 L)) (hq : q.IsMaximal) (hover : q.LiesOver p) :
    ∑' i : ℕ, (Nat.card (primeRamificationGroupAt (K := K) (L := L) q (i : ℤ)) - 1) =
      globalDifferentExponent (K := K) (L := L) q :=
  (globalDifferentExponent_eq_tsum_ramificationGroupAt hp q hq hover).symm

end NumberField.Ramification
