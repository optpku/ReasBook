/-
Authors: Yankun Wang
-/

import UnitaryCoprimePairs_LiuLu_2026.Paper.ArithmeticAsymptotics
import UnitaryCoprimePairs_LiuLu_2026.Ch2.SourceUnitaryGCDProofs
import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset

/-! The unitary Mobius identity (3.6). The coefficients here are the paper's
muStar(d)=(-1)^omega(d), not the ordinary Mobius function. Unitary divisors
are constructed from subsets of the complete prime-power factors of n. -/
namespace Paper
namespace UnitaryMobius

/-- A subset selects complete prime powers, rather than one copy of each prime. -/
noncomputable def unitaryPart (n : ℕ) (s : Finset ℕ) : ℕ :=
  ∏ p ∈ s, p ^ n.factorization p

theorem unitaryPart_pos (n : ℕ) (s : Finset ℕ) (hs : s ⊆ n.primeFactors) :
    0 < unitaryPart n s := by
  unfold unitaryPart
  apply Finset.prod_pos
  intro p hp
  exact pow_pos (Nat.prime_of_mem_primeFactors (hs hp)).pos _

/-- Selecting complete prime powers has exactly the selected prime support. -/
theorem primeFactors_unitaryPart (n : ℕ) (s : Finset ℕ) (hs : s ⊆ n.primeFactors) :
    (unitaryPart n s).primeFactors = s := by
  revert hs
  induction s using Finset.induction_on with
  | empty => intro hs; simp [unitaryPart]
  | @insert p s hnot ih =>
    intro hs
    have hp := hs (Finset.mem_insert_self p s)
    have hsub : s ⊆ n.primeFactors := fun q hq ↦ hs (Finset.mem_insert_of_mem hq)
    have hprime := Nat.prime_of_mem_primeFactors hp
    have hk : n.factorization p ≠ 0 := Finsupp.mem_support_iff.mp hp
    have hpos := unitaryPart_pos n s hsub
    have hpart : unitaryPart n (insert p s) = p ^ n.factorization p * unitaryPart n s := by
      unfold unitaryPart
      rw [Finset.prod_insert hnot]
    rw [hpart, Nat.primeFactors_mul (pow_ne_zero _ hprime.ne_zero) hpos.ne',
      Nat.primeFactors_prime_pow hk hprime, ih hsub]
    simp

theorem unitaryPart_all (n : ℕ) (hn : 0 < n) : unitaryPart n n.primeFactors = n := by
  unfold unitaryPart
  rw [← Nat.prod_factorization_eq_prod_primeFactors (fun p k ↦ p^k)]
  exact Nat.factorization_prod_pow_eq_self hn.ne'

/-- A subset and its complement reconstruct n as coprime factors. -/
theorem unitaryPart_isUnitary (n : ℕ) (hn : 0 < n) (s : Finset ℕ)
    (hs : s ⊆ n.primeFactors) : Nat.IsUnitaryDivisor n (unitaryPart n s) := by
  classical
  have hcsub : n.primeFactors \ s ⊆ n.primeFactors := Finset.sdiff_subset
  have hpos := unitaryPart_pos n s hs
  have hcpos := unitaryPart_pos n (n.primeFactors \ s) hcsub
  have hdis : Disjoint s (n.primeFactors \ s) := by
    simp only [Finset.disjoint_left, Finset.mem_sdiff]
    tauto
  have hU : s ∪ (n.primeFactors \ s) = n.primeFactors := by
    ext p
    simp only [Finset.mem_union, Finset.mem_sdiff]
    constructor
    · rintro (h | ⟨h, _⟩)
      · exact hs h
      · exact h
    · intro hp
      by_cases hps : p ∈ s
      · exact Or.inl hps
      · exact Or.inr ⟨hp, hps⟩
  have hprod : unitaryPart n s * unitaryPart n (n.primeFactors \ s) = n := by
    unfold unitaryPart
    rw [← Finset.prod_union hdis, hU]
    exact unitaryPart_all n hn
  have hcop : Nat.Coprime (unitaryPart n s) (unitaryPart n (n.primeFactors \ s)) := by
    apply (Nat.disjoint_primeFactors hpos.ne' hcpos.ne').mp
    rw [primeFactors_unitaryPart n s hs,
      primeFactors_unitaryPart n (n.primeFactors \ s) hcsub]
    exact hdis
  exact Nat.IsUnitaryDivisor.of_mem
    (Nat.UnitaryDivisor.ofCoprime n _ _ hpos hprod.symm hcop)

/-- Every unitary divisor selects a subset of n's primes. -/
theorem primeFactors_subset_of_unitary (n d : ℕ) (hn : 0 < n)
    (hd : Nat.IsUnitaryDivisor n d) : d.primeFactors ⊆ n.primeFactors := by
  intro p hp
  obtain ⟨hprime, hpd, _⟩ := Nat.mem_primeFactors.mp hp
  exact Nat.mem_primeFactors.mpr ⟨hprime, hpd.trans hd.2.1, hn.ne'⟩

/-- Unitary coprimality forces a selected prime's full n-adic exponent. -/
theorem unitaryPart_primeFactors (n d : ℕ) (hd : Nat.IsUnitaryDivisor n d) :
    unitaryPart n d.primeFactors = d := by
  unfold unitaryPart
  calc
    (∏ p ∈ d.primeFactors, p ^ n.factorization p) =
        ∏ p ∈ d.primeFactors, p ^ d.factorization p := by
      apply Finset.prod_congr rfl
      intro p hp
      have hfac : n.factorization p = d.factorization p := by
        have h := Nat.factorization_eq_of_coprime_left hd.2.2
          (Nat.mem_primeFactors_iff_mem_primeFactorsList.mp hp)
        simpa only [Nat.mul_div_cancel' hd.2.1] using h
      rw [hfac]
    _ = d := by
      rw [← Nat.prod_factorization_eq_prod_primeFactors (fun p k ↦ p^k)]
      exact Nat.factorization_prod_pow_eq_self hd.1.ne'

/-- The exact subset bijection transports the source's unitary divisor sum. -/
theorem sum_unitary_eq_powerset (n : ℕ) (hn : 0 < n) :
    (∑ d ∈ Nat.unitaryDivisors n, Paper.muStar d) =
      ∑ s ∈ n.primeFactors.powerset, (-1:ℝ) ^ s.card := by
  classical
  symm
  apply Finset.sum_bij (fun s _ ↦ unitaryPart n s)
  · intro s hs
    exact (Nat.mem_unitaryDivisors n _).mpr
      (unitaryPart_isUnitary n hn s (Finset.mem_powerset.mp hs))
  · intro s hs t ht heq
    have h := congrArg Nat.primeFactors heq
    rw [primeFactors_unitaryPart n s (Finset.mem_powerset.mp hs),
      primeFactors_unitaryPart n t (Finset.mem_powerset.mp ht)] at h
    exact h
  · intro d hd
    have hu := (Nat.mem_unitaryDivisors n d).mp hd
    exact ⟨d.primeFactors, Finset.mem_powerset.mpr (primeFactors_subset_of_unitary n d hn hu),
      unitaryPart_primeFactors n d hu⟩
  · intro s hs
    unfold Paper.muStar
    rw [primeFactors_unitaryPart n s (Finset.mem_powerset.mp hs)]

/-- This is the finite binomial cancellation, with no ordinary Mobius sum. -/
theorem sum_powerset_neg_one (s : Finset ℕ) :
    (∑ t ∈ s.powerset, (-1:ℝ) ^ t.card) = (0:ℝ)^s.card := by
  have h := Finset.prod_one_add (f := fun _ : ℕ ↦ (-1:ℝ)) s
  simpa only [add_neg_cancel, Finset.prod_const] using h.symm

/-- The paper's equation (3.6), for every positive integer n. -/
theorem sum_unitary_muStar (n : ℕ) (hn : 0 < n) :
    (∑ d ∈ Nat.unitaryDivisors n, Paper.muStar d) = if n = 1 then 1 else 0 := by
  rw [sum_unitary_eq_powerset n hn, sum_powerset_neg_one]
  by_cases hn1 : n = 1
  · subst n
    simp
  · have hp : n.primeFactors.Nonempty := Nat.nonempty_primeFactors.mpr (by omega)
    have hc : n.primeFactors.card ≠ 0 := Finset.card_ne_zero.mpr hp
    simp [hn1, hc]

/-- The common semi-unitary divisor sum used after equation (3.6).
The set equality comes from the now-proved source Remark2.1.4, not from an
assumption of the desired indicator identity. -/
theorem sum_semiUnitary_muStar (a b : ℕ) (ha : 0 < a) (hb : 0 < b) :
    (∑ d ∈ Nat.unitaryDivisors b, if d ∣ a then Paper.muStar d else 0) =
      if Nat.gcdSemi a b = 1 then 1 else 0 := by
  classical
  have hs : (Nat.unitaryDivisors b).filter (fun d ↦ d ∣ a) =
      Nat.unitaryDivisors (Nat.gcdSemi a b) := by
    ext d
    constructor
    · intro hd
      obtain ⟨hdb, hda⟩ := Finset.mem_filter.mp hd
      have hub := (Nat.mem_unitaryDivisors b d).mp hdb
      exact (Nat.mem_unitaryDivisors _ d).mpr
        ((UnitaryGCDProperties.semiUnitaryDivisorIff_proof a b d ha hb hub.1).mpr ⟨hda, hub⟩)
    · intro hd
      have huG := (Nat.mem_unitaryDivisors _ d).mp hd
      have h := (UnitaryGCDProperties.semiUnitaryDivisorIff_proof a b d ha hb huG.1).mp huG
      exact Finset.mem_filter.mpr ⟨(Nat.mem_unitaryDivisors b d).mpr h.2, h.1⟩
  rw [← Finset.sum_filter, hs]
  exact sum_unitary_muStar _ (Nat.isUnitaryDivisor_gcdSemi a b).1

end UnitaryMobius
end Paper
