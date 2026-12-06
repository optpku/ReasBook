/-
Authors: Yankun Wang
-/

module

public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch13.Remark_13_6_2_Count
public import Mathlib.Data.ZMod.Defs
public import Mathlib.Algebra.Field.ZMod
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.ANTLocal.MatrixEncoding

/-!
# Finite rings translate operation counts into RAM running times (Remark 13.6.2)

Shoup, Remark 13.6.2 continues: "If `R` is a finite ring, such as `Z_m`, we can immediately
translate this into a running time on a RAM." The reusable core `Ch13.Remark_13_6_2_Count` owns the
abstract operation count `MatrixAlgorithm`; this module records the finite-ring instances that make
the translation concrete. The ring `ZMod m` is finite with exactly `m` elements, so an "operation in
`R`" becomes an operation on words of size `≈ log m`, and an abstract count over `ZMod m` is an
ordinary natural-number running time (exhibited here through the concrete scalar-multiplication cost
over `ZMod m`). For a prime `p` the ring `Z_p` is in fact a field (`ZMod.instField`), one of the
"other finite rings with efficient arithmetic" the source forward-references.

Later matrix-complexity items should import this module when they instantiate the abstract count at a
finite ring.
-/

public section

universe w

/-- Source, Remark 13.6.2: the ring `Z_m = ZMod m` is a finite ring with exactly `m` elements. This
is the finite-ring instance that lets an operation count in `R` be read as a concrete count of
machine operations. -/
theorem finiteRingCard (m : ℕ) [NeZero m] :
    Fintype.card (ZMod m) = m :=
  ZMod.card m

/-- Translation bridge of the source: over the finite ring `Z_m`, the abstract scalar-multiplication
operation count of Shoup, §13.6 is the concrete number `m * n` of operations in `ZMod m`, so the
running time of that algorithm on a RAM is `m * n` ring operations on words of size `≈ log m`. This
instantiates `MatrixAlgorithm.scalarMult_numOps` at the source's finite ring `Z_m`. -/
theorem finiteRingScalarMultNumOps (m n modulus : ℕ) (c : ZMod modulus) :
    (MatrixAlgorithm.scalarMult m n (ZMod modulus) c).numOps = m * n :=
  MatrixAlgorithm.scalarMult_numOps m n (ZMod modulus) c

open ANTLocal.IntRAM ANTLocal.MatrixEncoding

/-- Multiplication and reduction of canonical representatives give a binary RAM implementation. -/
theorem residueMatrixScalarMult_time :
    ∃ code : Program, ∃ C Cmem dmem : ℕ, 0 < C ∧
      ∀ m n modulus : ℕ, 0 < modulus → ∀ (c : ZMod modulus)
        (A : Matrix (Fin m) (Fin n) (ZMod modulus)),
        let input := [(m : ℤ), (n : ℤ), (modulus : ℤ), (c.val : ℤ)] ++ residueEntries A
        ComputesWithin code input (residueEntries (c • A))
          ((C * (m * n + 1) * (bitLength (modulus : ℤ) + bitLength (m : ℤ) +
            bitLength (n : ℤ)) ^ 2 : ℕ) : ℝ) Cmem dmem := by sorry

end
