/-
Authors: Yankun Wang
-/

module

public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.ANTLocal.RandomIntRAM
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.ANTLocal.IntRAM
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.ANTLocal.Euclid
public import Mathlib.Data.ZMod.Basic
public import Mathlib.GroupTheory.SpecificGroups.Cyclic
public import Mathlib.Data.List.OfFn
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch4.Algorithm_4_5_1
public import Mathlib.Topology.Algebra.InfiniteSum.Real
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Data.ZMod.Units
import Mathlib.Analysis.SpecificLimits.Basic

/-! # Example 4 5 1: faithful source §§4.3/4.5; actual encoded RAM executions for runtime claims. -/

@[expose] public section

open ANTLocal ANTLocal.IntRAM

namespace ANT.Ch4

/-- Exactly half of the units pass the square-root test for primes congruent to one modulo four. -/
theorem rootTrial_success_card {p : ℕ} [Fact p.Prime] (hp : p % 4 = 1) :
    Nat.card {g : (ZMod p)ˣ // (g ^ ((p-1)/4))^2 = -1} = (p-1)/2 := by
  classical
  have hp' : p.Prime := Fact.out
  have hp2 := hp'.two_le
  have hsize : Nat.card (ZMod p)ˣ = p-1 := by
    rw [Nat.card_eq_fintype_card, ZMod.card_units_eq_totient, Nat.totient_prime hp']
  have h4 : (p-1)/4 * 2 = (p-1)/2 := by omega
  have h2 : (p-1)/2 * 2 = p-1 := by omega
  let f := (powMonoidHom ((p-1)/2) : (ZMod p)ˣ →* (ZMod p)ˣ)
  have hk : Nat.card f.ker = (p-1)/2 := by
    change Nat.card (powMonoidHom _ : (ZMod p)ˣ →* (ZMod p)ˣ).ker = _
    rw [IsCyclic.card_powMonoidHom_ker, hsize, Nat.gcd_eq_right (dvd_of_mul_right_eq _ h2)]
  have hne : (-1 : (ZMod p)ˣ) ≠ 1 := by
    have htwo : (2 : ZMod p) ≠ 0 := by
      rw [show (2 : ZMod p) = ((2 : ℕ) : ZMod p) by norm_num, Ne, ZMod.natCast_eq_zero_iff]
      intro hd
      have : p ≤ 2 := Nat.le_of_dvd (by decide) hd
      omega
    intro h
    have hc := congrArg Units.val h
    change -(1 : ZMod p) = 1 at hc
    exact htwo (by linear_combination -hc)
  have hker (x : (ZMod p)ˣ) : (x ^ ((p-1)/4))^2 = -1 ↔ x ∉ f.ker := by
    rw [← pow_mul, h4]
    change _ ↔ ¬ (x^((p-1)/2) = 1)
    have hsq : (x^((p-1)/2))^2 = 1 := by
      rw [← pow_mul, h2, ← hsize, pow_card_eq_one']
    have hval := congrArg Units.val hsq
    change ((x^((p-1)/2) : (ZMod p)ˣ) : ZMod p)^2 = 1 at hval
    have cases' := sq_eq_one_iff.mp hval
    constructor
    · intro h hm
      exact hne (h.symm.trans hm)
    · intro hx
      rcases cases' with a | b
      · exact (hx (Units.ext a)).elim
      · exact Units.ext b
  rw [Nat.card_congr (Equiv.subtypeEquivRight hker), Nat.card_eq_fintype_card,
    Fintype.card_subtype_compl, ← Nat.card_eq_fintype_card, hsize]
  change p-1-Fintype.card f.ker = _
  rw [← Nat.card_eq_fintype_card, hk]
  omega

/-- Finite uniform independent samples: the exact failure probability is 2^-k.
No conjecture or source probability formula is assumed as a conclusion. -/
theorem random_root_trials_failure (p k : ℕ) [Fact p.Prime] (hp : p % 4 = 1) :
    (Nat.card {gamma : Fin k → (ZMod p)ˣ // ∀ i, (rootTrial p (gamma i)) ^ 2 ≠ -1} : ℝ) /
      (Nat.card (Fin k → (ZMod p)ˣ) : ℝ) = (1 / 2 : ℝ) ^ k := by
  classical
  have hp' : p.Prime := Fact.out
  have hp2 := hp'.two_le
  have hsize : Nat.card (ZMod p)ˣ = p-1 := by
    rw [Nat.card_eq_fintype_card, ZMod.card_units_eq_totient, Nat.totient_prime hp']
  let Good (g : (ZMod p)ˣ) := (rootTrial p g)^2 = -1
  have hc : Nat.card {g // Good g} = (p-1)/2 := rootTrial_success_card hp
  have hn : Nat.card {g // ¬ Good g} = (p-1)/2 := by
    rw [Nat.card_eq_fintype_card, Fintype.card_subtype_compl, ← Nat.card_eq_fintype_card,
        ← Nat.card_eq_fintype_card, hsize, hc]
    omega
  let e : {γ : Fin k → (ZMod p)ˣ // ∀ i, ¬Good (γ i)} ≃ (Fin k → {g // ¬Good g}) :=
    { toFun := fun x i => ⟨x.1 i,x.2 i⟩
      invFun := fun y => ⟨fun i => (y i).1, fun i => (y i).2⟩
      left_inv := fun x => rfl
      right_inv := fun x => rfl }
  rw [Nat.card_congr e, Nat.card_fun, Nat.card_fun, hn, hsize, Nat.card_fin,
      Nat.cast_pow, Nat.cast_pow, ← div_pow]
  congr 1
  have hhalf : (p-1)/2*2=p-1 := by omega
  have hreal : (( (p-1)/2 : ℕ) : ℝ)*2 = ((p-1 : ℕ) : ℝ) := by exact_mod_cast hhalf
  have hpos : (0 : ℝ) < ((p-1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < p-1)
  apply (div_eq_div_iff hpos.ne' (by norm_num)).mpr
  linarith

/-- The tail-sum formula gives expected trial count2 for that geometric law. -/
theorem random_root_trials_expected : ∑' k : ℕ, (1 / 2 : ℝ) ^ k = 2 := by
  rw [tsum_geometric_of_lt_one (by norm_num) (by norm_num)]
  norm_num

theorem one_root_trial_running_time :
    ∃ program : Program, ∃ K : ℝ, 0 < K ∧ ∃ C d : ℕ, 0 < C ∧
      ∀ p : ℕ, ∀ hp : Nat.Prime p, p % 4 = 1 → ∀ gamma : (ZMod p)ˣ,
        ComputesWithin program [(p : ℤ), ((gamma : ZMod p).val : ℤ)]
          [(((gamma ^ ((p - 1) / 4) : (ZMod p)ˣ) : ZMod p).val : ℤ)]
          (K * (bitLength p : ℝ) ^ 3) C d := by sorry

/-- Fair-bit Las Vegas implementation of the complete repeat-until-root
algorithm: sampling the unit is part of the actual expected instruction cost,
not an externally provided gamma or a free uniform-large-integer primitive. -/
theorem randomized_root_minus_one_expected_time :
    ∃ program : ANTLocal.RandomIntRAM.Program, ∃ K : ℝ, 0 < K ∧ ∃ C d : ℕ, 0 < C ∧
      ∀ p : ℕ, Nat.Prime p → p % 4 = 1 →
        ANTLocal.RandomIntRAM.ExpectedWithin program [(p : ℤ)]
          (fun out ↦ ∃ beta : ℤ, out = [beta] ∧ 0 ≤ beta ∧ beta < p ∧ Int.ModEq p (beta ^ 2) (-1))
          (ENNReal.ofReal (K * (bitLength p : ℝ) ^ 3)) C d := by sorry

end ANT.Ch4

end
