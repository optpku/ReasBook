/-
Authors: Yankun Wang
-/

module
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.ANTLocal.ExponentFactoring
import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.ReasLib.ANTLocalIntegration.Ch10.Lemma_10_4_4
import Mathlib.Data.Nat.Factorization.PrimePow
import Mathlib.GroupTheory.Index
import Mathlib.Tactic.Linarith
/-! The extracted JSON is only the final sentence “splits n with
probability at least1/2”. The complete standing general-case context and
the exact finite uniform-sampling probability are restored here. -/
@[expose] public section
noncomputable section
namespace ANTLocal.Ch10.GeneralSplitProbability
open ANTLocal.Primality ANTLocal.ExponentFactoring
theorem split_probability (n f : ℕ) (hn : 1<n) (hnodd : Odd n)
    (hnpp : ¬ IsPrimePow n) (hf : 0<f) (hlambda : reducedTotient n∣f) :
    (1/2:ℝ) ≤ ((successfulBases n f).card:ℝ)/((n-1:ℕ):ℝ) := by
  classical
  letI : NeZero n := ⟨by omega⟩
  have hr : 2 ≤ n.primeFactors.card :=
    Finset.one_lt_card_iff_nontrivial.mpr
      ((Nat.not_isPrimePow_iff_nontrivial_of_two_le (by omega)).mp hnpp)
  let r := n.primeFactors.card
  let ix : Fin r ≃ ↥n.primeFactors := (Finset.equivFin _).symm
  let primes (i : Fin r) : ℕ := (ix i).val
  have prm (i : Fin r) := Nat.prime_of_mem_primeFactors (ix i).property
  have dp (i : Fin r) : primes i ∣ n := (Nat.mem_primeFactors.mp (ix i).property).2.1
  let F : OddFactorization n r := {
    p := primes
    e := fun i ↦ n.factorization (primes i)
    prime := prm
    odd := fun i ↦ hnodd.of_dvd_nat (dp i)
    exponent_pos := fun i ↦ (prm i).factorization_pos_of_dvd (NeZero.ne n) (dp i)
    distinct := fun _ _ he ↦ ix.injective (Subtype.ext he)
    product_eq := by
      have hl := Nat.prod_primeFactors_pow_factorization (NeZero.ne n)
      rw [Finset.prod_subtype n.primeFactors (fun _ ↦ Iff.rfl)] at hl
      calc
        _ = ∏ p : ↥n.primeFactors, (p : ℕ) ^ n.factorization p := hl
        _ = _ := (Fintype.prod_equiv ix _ _ (fun _ ↦ rfl)).symm }
  let H := signedPowerPreimage n (mainExponent F f)
  obtain ⟨_, _, hproper, hsuccess⟩ :=
    ANTLocal.Ch10.GeneralBadSubgroup.bad_subgroup n r f F hr hf hlambda
  let domain := Finset.Icc 1 (n-1)
  let succeeds (a : ℕ) := ∃ d, trial n f a = some d ∧ ProperFactor n d
  let bad := domain.filter (fun a ↦ ¬succeeds a)
  have hsum : (successfulBases n f).card + bad.card = n - 1 := by
    change (domain.filter succeeds).card + bad.card = n - 1
    rw [Finset.filter_card_add_filter_neg_card_eq_card succeeds]
    simp [domain, Nat.card_Icc]

  have valid (a : bad) : 0 < a.val ∧ a.val < n ∧ ¬succeeds a.val := by
    have ha := Finset.mem_filter.mp a.property
    have hz := Finset.mem_Icc.mp ha.1
    exact ⟨by omega, by omega, ha.2⟩
  have coprime (a : bad) : a.val.Coprime n := by
    have ha := valid a
    by_contra h
    change Nat.gcd a.val n ≠ 1 at h
    apply ha.2.2
    have hg := Nat.gcd_dvd_left a.val n
    have hpos := Nat.gcd_pos_of_pos_left n ha.1
    refine ⟨Nat.gcd a.val n, ?_, ?_, ?_, Nat.gcd_dvd_right _ _⟩
    · simp [trial, h]
    · omega
    · exact (Nat.le_of_dvd ha.1 hg).trans_lt ha.2.1
  let unit (a : bad) : (ZMod n)ˣ := ZMod.unitOfCoprime a.val (coprime a)
  have hval (a : bad) : (unit a).val.val = a.val := by
    rw [show ((unit a).val : ZMod n) = (a.val : ZMod n) from ZMod.coe_unitOfCoprime _ _]
    exact ZMod.val_natCast_of_lt (valid a).2.1
  let inject (a : bad) : H := ⟨unit a, by
    by_contra h
    have hs := hsuccess (unit a) h
    exact (valid a).2.2 (by simpa only [hval a] using hs)⟩
  have hinj : Function.Injective inject := by
    intro a b heq
    apply Subtype.ext
    rw [← hval a, ← hval b]
    exact congrArg (fun x : H ↦ x.val.val.val) heq
  have hbad : bad.card ≤ Nat.card H := by
    have h := Nat.card_le_card_of_injective inject hinj
    simpa only [Nat.card_eq_fintype_card, Fintype.card_coe] using h
  have htwo : 2 ≤ H.index := Subgroup.one_lt_index_of_ne_top hproper
  have hg : (Nat.card H) * 2 ≤ (n - 1) :=
    calc
      _ ≤ Nat.card H * H.index := Nat.mul_le_mul_left _ htwo
      _ = Nat.card (ZMod n)ˣ := H.card_mul_index
      _ ≤ _ := by
        rw [Nat.card_eq_fintype_card, ZMod.card_units_eq_totient]
        have ht := Nat.totient_lt n hn
        omega
  have hnat : n-1 ≤ 2 * (successfulBases n f).card := by omega
  have hreal : ((n-1 : ℕ) : ℝ) ≤ 2 * ((successfulBases n f).card : ℝ) := by exact_mod_cast hnat
  apply (le_div_iff₀ (show (0 : ℝ) < ((n-1 : ℕ) : ℝ) by exact_mod_cast (show 0<n-1 by omega))).mpr
  linarith
end ANTLocal.Ch10.GeneralSplitProbability
