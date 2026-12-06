/-
Authors: Yankun Wang
-/

module
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.ReasLib.ANTLocalIntegration.Ch3.Theorem_3_7_3_ProductHalt
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch3.Notation_3_4_2_QuoRem
import Mathlib.Tactic
@[expose] public section
namespace Ch3.SignedArithmetic
open ANTLocal.IntRAM
/-- Recover the signed floor quotient and the remainder with the divisor's sign
after one unsigned division. Opposite signs require a correction exactly when
the unsigned remainder is nonzero. -/
theorem quotient_remainder_of_words (na nb : Bool) (x d : ℕ) (hd : 0 < d) :
    let q := x / d
    let r := x % d
    let adjust := (na != nb) && decide (r ≠ 0)
    QuoRem (signed na x) (signed nb d) =
      (signed (na != nb) (q + if adjust then 1 else 0),
       signed nb (if adjust then d-r else r)) := by
  dsimp only
  have pos : 0 < (d:ℤ) := by exact_mod_cast hd
  have posq : (x:ℤ).fdiv (d:ℤ) = ((x/d:ℕ):ℤ) := by
    rw [Int.fdiv_eq_ediv_of_nonneg _ pos.le,Int.natCast_ediv]
  have prod : (d:ℤ)*((x/d:ℕ):ℤ)+((x%d:ℕ):ℤ)=(x:ℤ) := by
    exact_mod_cast Nat.div_add_mod x d
  have small : x%d<d := Nat.mod_lt _ hd
  have sub : ((d-(x%d):ℕ):ℤ)=(d:ℤ)-((x%d:ℕ):ℤ) := Int.ofNat_sub small.le
  have divides : ((d:ℤ)∣(x:ℤ)) ↔ x%d=0 := by
    rw [Int.natCast_dvd_natCast, Nat.dvd_iff_mod_eq_zero]
  cases na <;> cases nb <;> by_cases h : x%d=0 <;> apply Prod.ext <;>
    simp [QuoRem, signed, Int.fmod_def, Int.neg_fdiv_neg, Int.neg_fdiv, Int.fdiv_neg,
      pos.ne', hd.ne', divides, posq, sub, h, -Int.natCast_ediv, -Int.natCast_emod] <;>
    (try rw [← Int.natCast_emod]) <;>
    (try simp only [h, Nat.cast_zero, Int.add_zero] at prod) <;> nlinarith only [prod]

end Ch3.SignedArithmetic
end
