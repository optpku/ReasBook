/-
Authors: Yankun Wang
-/

module

public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch4.Theorem_4_1_1

/-!
# Remark 4.1.1: the basic Euclidean algorithm as a gcd procedure

The division-with-remainder scheme of Theorem 4.1.1 is easily turned into a simple algorithm:
run the remainder construction until the terminal remainder vanishes and output the last
positive remainder `r λ`. Below, `euclidAlgorithm` packages the concrete Theorem 4.1.1 sequence
`seqOfPos` with the concrete output of that procedure, and the labeled theorem records that
this output is `Nat.gcd a b`. Only statement skeletons are given here.
-/

@[expose] public section

namespace EuclidSequence

/-- The simple algorithm of Remark 4.1.1 on `0 < b ≤ a`: it runs the sequence `seqOfPos` and
outputs its last positive remainder `r stepCount`. -/
noncomputable def euclidAlgorithm {a b : ℕ} (hb : 0 < b) (h : b ≤ a) : EuclidSequenceData a b h :=
  seqOfPos hb h

/-- The output of the Remark 4.1.1 procedure on `0 < b ≤ a`: the last positive remainder
`r stepCount` of `euclidAlgorithm hb h`, i.e. of the sequence `seqOfPos hb h`. -/
noncomputable def euclidAlgorithmOutput {a b : ℕ} (hb : 0 < b) (h : b ≤ a) : ℕ :=
  (euclidAlgorithm hb h).r (euclidAlgorithm hb h).stepCount

/-- The algorithm `euclidAlgorithm` runs the Theorem 4.1.1 sequence `seqOfPos`. -/
theorem euclidAlgorithm_eq_seqOfPos {a b : ℕ} (hb : 0 < b) (h : b ≤ a) :
    euclidAlgorithm hb h = seqOfPos hb h :=
  sorry

/-- The output of the Remark 4.1.1 procedure is the last positive remainder of its sequence:
`euclidAlgorithmOutput hb h = (euclidAlgorithm hb h).r (euclidAlgorithm hb h).stepCount`. -/
theorem euclidAlgorithm_gcd_eq_last {a b : ℕ} (hb : 0 < b) (h : b ≤ a) :
    euclidAlgorithmOutput hb h =
      (euclidAlgorithm hb h).r (euclidAlgorithm hb h).stepCount :=
  sorry

/-- Remark 4.1.1: the simple algorithm obtained from the scheme of Theorem 4.1.1 outputs
`gcd(a, b)`, i.e. `euclidAlgorithmOutput hb h = Nat.gcd a b` for `0 < b ≤ a`. -/
theorem euclidAlgorithm_gcd {a b : ℕ} (hb : 0 < b) (h : b ≤ a) :
    euclidAlgorithmOutput hb h = Nat.gcd a b :=
  sorry

end EuclidSequence
