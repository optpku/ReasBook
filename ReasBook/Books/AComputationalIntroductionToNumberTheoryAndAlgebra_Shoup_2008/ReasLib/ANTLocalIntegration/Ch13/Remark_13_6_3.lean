/-
Authors: Yankun Wang
-/

module

public import Mathlib.Data.Rat.Lemmas
public import Mathlib.Data.Nat.Size
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.ANTLocal.MatrixEncoding
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch14.Remark_14_6_4_Elimination

/-!
# Remark 13.6.3: bit-size analysis and polynomial time over `ℚ`

See Shoup, *A Computational Introduction to Number Theory and Algebra* (2008), PDF p. 395.





The remark is cost-accounting orientation: with `R` an abstract data type (Remark 13.6.2) the
arithmetic-operation count ignores the bit size of the operands; for `R = ℚ` a genuine RAM
running time must also charge for the growth of numerators and denominators, and the remark
asserts (without proof or analysis) that the chapter's algorithms are still polynomial-time under
the lowest-terms representation. The algorithms of the chapter are not bundled anywhere, so the
author's claim about "all algorithms discussed in this chapter" is not stated as a theorem, since no
chapter-wide algorithm owner exists. Instead, this file records the canonical lowest-terms
representation supplied by `Rat` itself, together with the bit-size function `Nat.size` that a
complete running-time analysis over `ℚ` must charge for.

Lean's `ℚ` (i.e. `Rat`) is normalized by construction: every `q : ℚ` is stored as
`q.num / q.den` with `q.den` positive and coprime to `q.num`, so `q.num` and `q.den` are the
lowest-terms numerator and denominator, and the bit size of `q` is the bit size of these two
integers.
-/

public section

-- Remark 13.6.3: if `R = ℚ`, a complete running-time analysis must additionally charge for the
-- sizes of the numbers appearing in the execution of the algorithm; the chapter's algorithms run
-- in polynomial time when rational numbers are represented as fractions in lowest terms.
-- In Lean, `Rat` stores every `q : ℚ` in lowest terms, as `q = q.num / q.den` with `0 < q.den` and
-- `q.num.natAbs.Coprime q.den`; the bit size of an integer is `Nat.size`.
#check @Rat.num
#check @Rat.den
#check @Rat.num_div_den
#check @Rat.pos
#check @Rat.reduced
#check @Nat.size

end

/-! The basic rational matrix algorithms use normalized numerator/denominator pairs. -/
@[expose] public section
namespace ANTLocal.Ch13

open ANTLocal.IntRAM ANTLocal.MatrixEncoding

def encodeRationalMatrix {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℚ) : List ℤ :=
  (entries A).flatMap (fun x => [x.num, (x.den : ℤ)])

theorem rational_matrix_multiplication_polytime :
    ∃ program : Program, ∃ C d Cmem dmem : ℕ, 0 < C ∧
      ∀ (m n p : ℕ) (A : Matrix (Fin m) (Fin n) ℚ) (B : Matrix (Fin n) (Fin p) ℚ),
        0 < m → 0 < n → 0 < p →
        let input := [(m : ℤ), (n : ℤ), (p : ℤ)] ++ encodeRationalMatrix A ++ encodeRationalMatrix B
        ComputesWithin program input (encodeRationalMatrix (A * B))
          ((C : ℝ) * (inputSize input : ℝ) ^ d) Cmem dmem := by sorry

theorem rational_elimination_polytime :
    ∃ program : Program, ∃ C d Cmem dmem : ℕ, 0 < C ∧
      ∀ (m n : ℕ) (A : Matrix (Fin m) (Fin n) ℚ),
        0 < m → 0 < n →
        let input := [(m : ℤ), (n : ℤ)] ++ encodeRationalMatrix A
        let B := Matrix.GaussianElimination.rrefB A
        let X := (Matrix.GaussianElimination.rrefOps A).foldl
          (fun X op => op.act X) (1 : Matrix (Fin m) (Fin m) ℚ)
        ComputesWithin program input (encodeRationalMatrix B ++ encodeRationalMatrix X)
          ((C : ℝ) * (inputSize input : ℝ) ^ d) Cmem dmem := by sorry

end ANTLocal.Ch13
