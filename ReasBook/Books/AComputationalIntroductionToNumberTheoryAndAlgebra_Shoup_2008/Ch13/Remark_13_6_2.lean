/-
Authors: Yankun Wang
-/

module

public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch13.Remark_13_6_2_Count
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch13.Remark_13_6_2_Bridge

/-!
# Remark 13.6.2

In discussing the complexity of algorithms for matrices over a ring `R`, we treat a ring `R` as an
"abstract data type", so that the running times of algorithms are stated in terms of the number of
arithmetic operations in `R`. If `R` is a finite ring, such as `Z_m`, this can immediately be
translated into a running time on a RAM (in later chapters, other finite rings and efficient
algorithms for doing arithmetic in them are discussed).

This is expository cost-accounting orientation rather than a mathematical assertion. The abstract
operation count is owned by `MatrixAlgorithm` (a total count `numOps` of operations in the bare type
`R`, with the finer classes `arithOnly` and `fullRingArith`), whose constructor is
`MatrixAlgorithm.of`; the finite-ring translation is recorded by `finiteRingCard` (`ZMod m` has
exactly `m` elements) and `finiteRingScalarMultNumOps`. No cost bound or RAM model is claimed here.
-/

-- Remark 13.6.2
#check MatrixAlgorithm
#check @MatrixAlgorithm.numOps
#check @MatrixAlgorithm.of
#check @finiteRingCard
#check @finiteRingScalarMultNumOps

#check @MatrixAlgorithm.scalarMult
#check @MatrixAlgorithm.add
#check @MatrixAlgorithm.mul
#check @residueMatrixScalarMult_time
