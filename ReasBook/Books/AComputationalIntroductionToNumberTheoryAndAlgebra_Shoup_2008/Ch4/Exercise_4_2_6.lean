/-
Authors: Yankun Wang
-/

module

public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.ANTLocal.IntRAM
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.ANTLocal.Euclid
public import Mathlib.Data.ZMod.Basic
public import Mathlib.Data.Int.ModEq
public import Mathlib.Data.List.OfFn

/-! # Exercise 4 2 6: source-faithful local Statement stage.
Any conjectural or cost-model premises are explicit; proofs may remain sorry. -/

@[expose] public section

open ANTLocal ANTLocal.IntRAM

namespace ANT.Ch4

def balancedQuotient (a b : ℤ) : ℤ :=
  let q := (2 * a + (b.natAbs : ℤ)) / (2 * (b.natAbs : ℤ))
  if b < 0 then -q else q

def balancedRemainder (a b : ℤ) : ℤ := a - b * balancedQuotient a b

structure BalancedRow where
  r : ℤ
  s : ℤ
  t : ℤ

def balancedTrace (a b : ℤ) : List BalancedRow :=
  if hb : b = 0 then [⟨a, 1, 0⟩, ⟨0, 0, 1⟩]
  else ⟨a, 1, 0⟩ :: (balancedTrace b (balancedRemainder a b)).map
    (fun row ↦ ⟨row.r, row.t, row.s - balancedQuotient a b * row.t⟩)
termination_by b.natAbs
  decreasing_by sorry

theorem balanced_remainder_range (a b : ℤ) (hb : b ≠ 0) :
    -(b.natAbs : ℤ) ≤ 2 * balancedRemainder a b ∧
      2 * balancedRemainder a b < b.natAbs := by sorry

theorem balanced_extended_analysis :
    ∃ program : Program, ∃ K : ℝ, 0 < K ∧ ∃ L C d : ℕ, 0 < C ∧
      ∀ a b : ℕ, b ≤ a → 0 < b →
      (balancedTrace a b).length - 2 ≤ L * bitLength b ∧
      (∀ row ∈ balancedTrace a b,
        (a : ℤ) * row.s + (b : ℤ) * row.t = row.r ∧
        bitLength row.s ≤ L * max (bitLength a) (bitLength b) ∧
        bitLength row.t ≤ L * max (bitLength a) (bitLength b)) ∧
      ComputesWithin program [(a : ℤ), (b : ℤ)]
        ((balancedTrace a b).flatMap (fun row ↦ [row.r, row.s, row.t]))
        (K * (bitLength a : ℝ) * (bitLength b : ℝ)) C d := by sorry

/-- The balanced trace still reaches a signed gcd, and the penultimate row is
the one whose coefficient pair the modified EEA returns. -/
theorem balanced_trace_gcd_endpoint (a b : ℕ) (hab : b ≤ a) :
    let rows := balancedTrace a b
    ((rows.getD (rows.length - 2) ⟨0, 0, 0⟩).r).natAbs = Nat.gcd a b := by sorry


/-- Each balanced nonzero remainder loses at least one bit. -/
theorem balanced_divisions_le_bitLength (a b : ℤ) :
    (balancedTrace a b).length - 2 ≤ bitLength b := by
  sorry

end ANT.Ch4

end
