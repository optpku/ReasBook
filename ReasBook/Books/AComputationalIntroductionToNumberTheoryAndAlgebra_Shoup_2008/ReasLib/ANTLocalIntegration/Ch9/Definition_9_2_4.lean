/-
Authors: Yankun Wang
-/

module
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch9.Definition_9_2_7

public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch9.Definition_9_2_5

/-!
# The path distribution of a probabilistic algorithm (Definition 9.2.4)

For a probabilistic algorithm `A` on input `x`, the sample space `Ω` of §9.1.2 is the set of all
exact execution paths, and the intended path distribution is
`P ω = 2 ^ (-|ω|)` for each `ω`.

The weighted sum is only known to be at most one (source Theorem 9.1, item Theorem 9.2.1), so this
module defines the *unconditional* point masses and proves their `[0,1]` range; it deliberately
does not assert normalization.
-/

@[expose] public section

namespace ProbabilisticAlgorithm

/-- Definition 9.2.4: the intended probability distribution of a probabilistic algorithm on a fixed
input, evaluated on an exact execution path `ω` of the sample space `Ω` of all exact execution
paths: `P ω = 2 ^ (-|ω|)`, where `|ω|` is the length of the path. The values are point masses
unconditionally; the source only guarantees `∑_{ω ∈ Ω} P ω ≤ 1` (source Theorem 9.1) under
prefix-freeness-based hypotheses, so no normalization is claimed here. -/
noncomputable def pathDistribution (ω : ExactPath) : ℝ :=
  (2 : ℝ) ^ (-((ω.length : ℤ)))

/-- The normal form of the path distribution: `pathDistribution ω = 2 ^ (-|ω|)`. -/
theorem pathDistribution_apply (ω : ExactPath) :
    pathDistribution ω = (2 : ℝ) ^ (-((ω.length : ℤ))) :=
  sorry

/-- The path distribution is nonnegative. -/
theorem pathDistribution_zero_le (ω : ExactPath) : 0 ≤ pathDistribution ω :=
  sorry

/-- The path distribution is at most one, since `|ω| ≥ 0`. -/
theorem pathDistribution_le_one (ω : ExactPath) : pathDistribution ω ≤ 1 :=
  sorry

/-- The source's codomain claim `P : Ω → [0,1]`: each path probability lies in `[0,1]`. -/
theorem pathDistribution_mem_Icc (ω : ExactPath) :
    pathDistribution ω ∈ Set.Icc (0 : ℝ) 1 :=
  sorry

/-- The path distribution agrees with the canonical real weight `exactPathWeight` of §9.1.2. -/
theorem pathDistribution_eq_exactPathWeight (ω : ExactPath) :
    pathDistribution ω = exactPathWeight ω :=
  sorry

/-- The path distribution transports along the inclusion of exact paths into the `AllExactPaths`
carrier of Theorem 9.2.1: `pathDistribution (ofPath w) = pathWeight ⟨n, w⟩`. -/
theorem pathDistribution_embed {n : ℕ} (w : ExecutionPath n) :
    pathDistribution (ExactPath.ofPath w) = pathWeight ⟨n, w⟩ :=
  sorry

/-- The path distribution depends only on the length `|ω|` of the path. -/
theorem pathDistribution_eq_of_length_eq {ω ω' : ExactPath} (h : ω.length = ω'.length) :
    pathDistribution ω = pathDistribution ω' :=
  sorry

end ProbabilisticAlgorithm

end

@[expose] public section
namespace AntStatements.Ch9

/-- Among all possible driving words, the exact words for this program and
start state are prefix-free. Their weight is 2^(-length). -/
theorem sourceExactDrivenWords_prefix_free {S : Type*} (kind : S → SourceDriverKind)
    (next : Bool → S → S) (start : S) {u v : List Bool}
    (hu : u ∈ sourceExactDrivenWords kind next start)
    (hv : v ∈ sourceExactDrivenWords kind next start) (hprefix : u <+: v) :
    u = v := (sourceDrivenWordProgram kind next (fun _ => ())).prefix_free
      start u hu v hv hprefix

end AntStatements.Ch9
