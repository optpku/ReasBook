/-
Authors: Yankun Wang
-/

module

public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.ANTLocal.IntRAM
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Data.Nat.Sqrt

/-! # Exercise 3 7 13: source-faithful executable data and precise contracts. -/

@[expose] public section

open ANTLocal.IntRAM

namespace ANT.Ch3

def signedWord32 (value : ℤ) : ℤ := (value + 2 ^ 31) % 2 ^ 32 - 2 ^ 31

noncomputable def approximateQuotient (a b n : ℤ) (mulError divError : ℝ) : ℤ :=
  Int.floor ((((a : ℝ) * (b : ℝ)) * (1 + mulError) / (n : ℝ)) * (1 + divError))

noncomputable def correctedProduct32 (a b n : ℤ) (mulError divError : ℝ) : ℤ :=
  let q := approximateQuotient a b n mulError divError
  let r := signedWord32 (a * b - q * n)
  if n ≤ r then signedWord32 (r - n)
  else if r < 0 then signedWord32 (r + n) else r

/-- q fits a signed32-bit integer, so the stated float-to-int cast does not
overflow. The real multiplications/division have exactly the two relative errors
allowed by the source; positive truncation is floor. -/
theorem approximateQuotient_cast_range (a b n : ℤ) (hn : 1 < n) (hn' : n < 2 ^ 30)
    (ha : 0 ≤ a) (ha' : a < n) (hb : 0 ≤ b) (hb' : b < n)
    (mulError divError : ℝ) (hm : |mulError| ≤ (2 : ℝ) ^ (-53 : ℤ))
    (hd : |divError| ≤ (2 : ℝ) ^ (-53 : ℤ)) :
    0 ≤ approximateQuotient a b n mulError divError ∧
      approximateQuotient a b n mulError divError < 2 ^ 31 := by sorry

/-- Includes the actual two's-complement wrap of both integer products and
subtraction, with the exact source if/else correction, for every allowed error. -/
theorem floating_modular_product_correct (a b n : ℤ) (hn : 1 < n) (hn' : n < 2 ^ 30)
    (ha : 0 ≤ a) (ha' : a < n) (hb : 0 ≤ b) (hb' : b < n)
    (mulError divError : ℝ) (hm : |mulError| ≤ (2 : ℝ) ^ (-53 : ℤ))
    (hd : |divError| ≤ (2 : ℝ) ^ (-53 : ℤ)) :
    correctedProduct32 a b n mulError divError = (a * b) % n := by sorry

end ANT.Ch3

end
