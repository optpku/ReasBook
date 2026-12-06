/-
Authors: Yankun Wang
-/

module

public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.ANTLocal.IntRAM
public import Mathlib.Tactic.Ring
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.ANTLocal.Euclid
public import Mathlib.Data.ZMod.Basic
public import Mathlib.Data.Int.ModEq
public import Mathlib.Data.List.OfFn
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.ANTLocal.MonoidSLP
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch4.Exercise_4_3_3

/-! # Exercise 4 10 1: source-faithful local Statement stage.
Any conjectural or cost-model premises are explicit; proofs may remain sorry. -/

@[expose] public section

open ANTLocal ANTLocal.IntRAM

namespace ANT.Ch4

/-- Positive reduced exponents handle nonunits beta too; using d mod(p-1)
unconditionally would fail at beta=0 when that residue is0. -/
def rsaReducedExponent (p d : ℕ) : ℕ := 1 + (d - 1) % (p - 1)

theorem rsa_crt_decryption (p q d b ell : ℕ) (hp : Nat.Prime p) (hq : Nat.Prime q)
    (hne : p ≠ q) (hpbits : bitLength p = ell) (hqbits : bitLength q = ell)
    (hb : b < p * q) (hd : 1 < d) (hd' : d < (p - 1) * (q - 1)) :
    Nat.ModEq p (b ^ d) (b ^ rsaReducedExponent p d) ∧
    Nat.ModEq q (b ^ d) (b ^ rsaReducedExponent q d) ∧
    ((incrementalCRT p q (b ^ rsaReducedExponent p d % p)
      (b ^ rsaReducedExponent q d % q)).1.toNat = b ^ d % (p * q)) ∧
    (∃ cp cq : MonoidSLP.Circuit, cp.WellFormed 1 ∧ cq.WellFormed 1 ∧
      cp.squarings ≤ ell ∧ cq.squarings ≤ ell ∧
      cp.multiplications ≤ ell ∧ cq.multiplications ≤ ell ∧
      (∀ x : ZMod p, cp.eval [x] = [x ^ d]) ∧
      (∀ x : ZMod q, cq.eval [x] = [x ^ d])) := by sorry

/-- The source's rough four-fold estimate under classical quadratic modular
arithmetic: (2ell) squarings at width2ell versus two ell-wide blocks. This is a
cost-model comparison, not a claim about exact observed machine times. -/
theorem rsa_classical_squaring_cost_ratio (ell : ℕ) :
    (2 * ell) * (2 * ell) ^ 2 = 4 * (2 * (ell * ell ^ 2)) := by ring

/-- Exercise3.35's optimized tables make the additional multiplications lower
order: O(ell/len ell), besides ell squarings in each prime residue ring. -/
theorem rsa_optimized_prime_branch_counts :
    ∃ T : ℕ → ℝ, Asymptotics.IsBigO Filter.atTop T
      (fun ell : ℕ ↦ (ell : ℝ) / (bitLength ell : ℝ)) ∧
    ∀ p q d ell : ℕ, Nat.Prime p → Nat.Prime q → p ≠ q →
      bitLength p = ell → bitLength q = ell → 1 < d → d < (p - 1) * (q - 1) →
      ∃ cp cq : MonoidSLP.Circuit, cp.WellFormed 1 ∧ cq.WellFormed 1 ∧
        cp.squarings ≤ ell ∧ cq.squarings ≤ ell ∧
        (cp.multiplications : ℝ) ≤ T ell ∧ (cq.multiplications : ℝ) ≤ T ell ∧
        (∀ x : ZMod p, cp.eval [x] = [x ^ d]) ∧
        (∀ x : ZMod q, cq.eval [x] = [x ^ d]) := by sorry

end ANT.Ch4

end
