/-
Authors: Yankun Wang
-/

module
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch4.Exercise_4_1_7

public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.ANTLocal.IntRAM
public import Mathlib.Algebra.Group.Even
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.ANTLocal.Euclid
public import Mathlib.Data.ZMod.Basic
public import Mathlib.Data.Int.ModEq
public import Mathlib.Data.List.OfFn

/-! # Exercise 4 2 5: source-faithful local Statement stage.
Any conjectural or cost-model premises are explicit; proofs may remain sorry. -/

@[expose] public section

open ANTLocal ANTLocal.IntRAM

namespace ANT.Ch4

/-- Every adjusted half in the printed binary extended-gcd algorithm is
integral. At least one reduced input is odd after removing common powers of2. -/
theorem binary_bezout_adjusted_halves (a b s t : ℤ)
    (hab : ¬ Even a ∨ ¬ Even b) (hr : Even (a * s + b * t))
    (hst : ¬ (Even s ∧ Even t)) : Even (s + b) ∧ Even (t - a) := by sorry

theorem binary_bezout_half_preserves (a b s t : ℤ)
    (hs : Even (s + b)) (ht : Even (t - a)) :
    a * ((s + b) / 2) + b * ((t - a) / 2) = (a * s + b * t) / 2 := by sorry

/-- Correctness, quadratic bit time, and linear output-coefficient lengths.
The program, time, output and intermediate-word bounds are connected. -/
theorem binary_extended_gcd_algorithm :
    ∃ program : Program, ∃ K : ℝ, 0 < K ∧ ∃ L C d : ℕ, 0 < C ∧
      ∀ a b : ℕ, 0 < a → 0 < b → ∃ s t : ℤ,
        (a : ℤ) * s + (b : ℤ) * t = Nat.gcd a b ∧
        bitLength s ≤ L * max (bitLength a) (bitLength b) ∧
        bitLength t ≤ L * max (bitLength a) (bitLength b) ∧
        ComputesWithin program [(a : ℤ), (b : ℤ)] [(Nat.gcd a b : ℤ), s, t]
          (K * (max (bitLength a) (bitLength b) : ℝ) ^ 2) C d := by sorry

/-- The other coefficient branch and the initial common-power-of-two removal
also use exact integer halves, completing every division-by2 case in the code. -/
theorem binary_unadjusted_halves (a b s t : ℤ) (hs : Even s) (ht : Even t) :
    2 * (s / 2) = s ∧ 2 * (t / 2) = t ∧
      a * (s / 2) + b * (t / 2) = (a * s + b * t) / 2 := by sorry

theorem binary_common_factor_halves (a b : ℕ) (ha : Even a) (hb : Even b) :
    2 * (a / 2) = a ∧ 2 * (b / 2) = b ∧
      2 * Nat.gcd (a / 2) (b / 2) = Nat.gcd a b := by sorry


structure BinaryBezoutRow where
  r : ℕ
  s : ℤ
  t : ℤ
  deriving Repr

/-- One exact halving and the parity adjustment of the two coefficients. -/
def halveBinaryBezoutRow (a b : ℕ) (row : BinaryBezoutRow) : BinaryBezoutRow :=
  if row.s % 2 = 0 ∧ row.t % 2 = 0 then
    ⟨row.r / 2, row.s / 2, row.t / 2⟩
  else
    ⟨row.r / 2, (row.s + b) / 2, (row.t - a) / 2⟩

def stripBinaryBezoutRow (a b : ℕ) (row : BinaryBezoutRow) : ℕ → BinaryBezoutRow
  | 0 => row
  | fuel + 1 =>
    if row.r ≠ 0 ∧ row.r % 2 = 0 then
      stripBinaryBezoutRow a b (halveBinaryBezoutRow a b row) fuel
    else row

def runBinaryBezout (a b : ℕ) (x y : BinaryBezoutRow) : ℕ → BinaryBezoutRow × BinaryBezoutRow
  | 0 => (x, y)
  | fuel + 1 =>
    if y.r = 0 then (x, y)
    else
      let x := stripBinaryBezoutRow a b x x.r.size
      let y := stripBinaryBezoutRow a b y y.r.size
      let (small, large) := if y.r < x.r then (y, x) else (x, y)
      runBinaryBezout a b small ⟨large.r - small.r, large.s - small.s, large.t - small.t⟩ fuel

def binaryBezoutResult (a b : ℕ) : ℕ × BinaryBezoutRow × BinaryBezoutRow :=
  let (a', b', e) := Nat.MachineGcd.stripCommon2 a b
  let (first, second) := runBinaryBezout a' b' ⟨a', 1, 0⟩ ⟨b', 0, 1⟩
    (Nat.MachineGcd.loopCountBound a b)
  (2 ^ e * first.r, first, second)

theorem binary_extended_euclid_source_execution :
    ∃ program : Program, (∀ instruction ∈ program, Nat.MachineGcd.isShiftArithmetic instruction) ∧
      ∃ K : ℝ, 0 < K ∧ ∃ L C d : ℕ, 0 < C ∧
        ∀ a b : ℕ, 0 < a → 0 < b →
          let (g, first, second) := binaryBezoutResult a b
          let ell := max (bitLength a) (bitLength b)
          second.r = 0 ∧ g = Nat.gcd a b ∧ (a : ℤ) * first.s + (b : ℤ) * first.t = g ∧
          bitLength first.s ≤ L * ell ∧ bitLength first.t ≤ L * ell ∧
          ComputesWithin program [(a : ℤ), (b : ℤ)] [(g : ℤ), first.s, first.t]
            (K * (ell : ℝ) ^ 2) C d := by
  sorry

end ANT.Ch4

end
