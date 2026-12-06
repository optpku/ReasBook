/-
Authors: Yankun Wang
-/

module
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.ANTLocal.RootReductions
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch12.Algorithm_12_6_1_Factoring
/-! The square-root-to-factorization algorithm: choose a uniform unit β,
query a deterministic square-root oracle on β², then gcd(β−oracle(β²),n).
The success event has exactly half of the unit inputs for pq with distinct
odd primes; prime factors are not given to the reduction as input. -/
@[expose] public section
open scoped ENNReal
namespace ANTLocal.Ch12.SqrtFactoring
open ANTLocal.IntRAM ANTLocal.RandomIntRAM
noncomputable def trial {n : ℕ} (A : ZMod n → ZMod n) (β : (ZMod n)ˣ) : ℕ :=
  Int.gcd ((β.val.val:ℤ)-((A ((β:ZMod n)^2)).val:ℤ)) (n:ℤ)
theorem half_the_units (p q : ℕ) (hp : p.Prime) (hq : q.Prime)
    (hpq : p ≠ q) (hp₂ : p ≠ 2) (hq₂ : q ≠ 2)
    (A : ZMod (p*q) → ZMod (p*q))
    (hA : ∀ α : (ZMod (p*q))ˣ, A ((α:ZMod (p*q))^2)^2=(α:ZMod (p*q))^2) :
    2 * Nat.card {β : (ZMod (p*q))ˣ // 1 < trial A β ∧ trial A β < p*q} =
      Nat.card (ZMod (p*q))ˣ := by sorry

/-- The actual finite reduction program uses explicit oracle calls. The
bound counts reduction work and request/response bits, not oracle internals. -/
theorem factoring_oracle_reduction :
    ∃ code : RandomIntRAM.Program, ∃ C d storeC storeD : ℕ, 0 < C ∧
      ∀ p q : ℕ, p.Prime → q.Prime → p ≠ q → p ≠ 2 → q ≠ 2 →
        ∀ O : Oracles,
          (∀ α : (ZMod (p*q))ˣ, ∃ β : (ZMod (p*q))ˣ, β^2=α^2 ∧
            O 0 (serialize [(p*q:ℤ),(((α^2).val.val):ℤ)]) = serialize [(β.val.val:ℤ)]) →
          ExpectedOracleWithin code O [(p*q:ℤ)]
            (fun out => ∃ d : ℕ, 1<d ∧ d<p*q ∧ d∣p*q ∧ out=[(d:ℤ)])
            (C*(bitLength (p*q:ℤ):ℝ≥0∞)^d) storeC storeD := by sorry

/-- The single trial on a nonzero sample follows the source's gcd and square-root branches. -/
theorem trial_outputs_factor_or_failure (p q : ℕ) (hp : p.Prime) (hq : q.Prime) (hpq : p ≠ q)
    (hp₂ : p ≠ 2) (hq₂ : q ≠ 2)
    (A : _root_.Ch12.Algorithm.SquareRootOracle (p * q)) (hA : _root_.Ch12.Algorithm.SquareRootOracle.soundOnSquares A)
    (b : ZMod (p * q)) (hb : b ≠ 0) :
    match _root_.Ch12.Algorithm.squareRootStep (p * q) A b with
    | .failure => IsUnit b
    | .factor d => 1 < d ∧ d < p * q ∧ d ∣ p * q := by sorry

end ANTLocal.Ch12.SqrtFactoring
