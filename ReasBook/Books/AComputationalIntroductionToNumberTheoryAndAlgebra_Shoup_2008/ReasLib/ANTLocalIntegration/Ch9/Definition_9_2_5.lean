/-
Authors: Yankun Wang
-/

module

public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch9.Theorem_9_2_1
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch9.Definition_9_2_6_ExactPathSpan
public import Mathlib.Data.List.Basic

/-!
# Prefix-free sets of exact execution paths (Definition 9.2.5)

Definition 9.2.5 introduces *prefix-freeness* of a set `Ω` of exact execution paths: no exact
execution path of `Ω` is a proper prefix of another. It is the only property of `Ω` used in the
source proof of the Kraft bound (source Theorem 9.1, item Theorem 9.2.1):
`∑_{ω ∈ Ω} 2 ^ (-|ω|) ≤ 1`.

The chapter already owns the prefix-free predicate and the Kraft bound on the carrier
`AllExactPaths` (`ProbabilisticAlgorithm.IsPrefixFree`, `totalWeight`, `tsum_weight_le_one`) in
`Ch9.Theorem_9_2_1`. This module states the same property on the source's sample-space carrier
`ExactPath` of §9.1.2 (paths of arbitrary finite length), together with the transport of the
weight sum and of the bound.
-/

@[expose] public section

namespace ProbabilisticAlgorithm

namespace ExactPath

/-- The inclusion of exact execution paths into the `AllExactPaths` carrier of Theorem 9.2.1: each
exact path is sent to its path length `|ω|` together with its bit string. -/
def embed (ω : ExactPath) : AllExactPaths :=
  ⟨ω.path.toList.length, fun i ↦ ω.path (Fin.cast (ExecutionPath.toList_length ω.path) i)⟩

/-- The path length `|ω|` of an exact path, read off its bit string. -/
abbrev pathLength (ω : ExactPath) : ℕ := ω.path.toList.length

/-- `embed` is injective: distinct exact paths have distinct length-and-bit-string pairs. -/
theorem embed_injective : Function.Injective embed :=
  sorry

/-- The inclusion of exact paths into `AllExactPaths` sends `ofPath w` to the pair `⟨n, w⟩`. -/
theorem embed_ofPath {n : ℕ} (w : ExecutionPath n) : embed (ofPath w) = ⟨n, w⟩ :=
  sorry

/-- The named conversion from a path length `n` and a bit string of that length to the
`AllExactPaths` carrier of the prefix-free API of Theorem 9.2.1. -/
def toAll (n : ℕ) (path : ExecutionPath n) : AllExactPaths := ⟨n, path⟩

/-- The `AllExactPaths` length coordinate of `toAll ω` is the source's path length `|ω|`, which
indexes the weight `2 ^ (-|ω|)`. -/
theorem embed_fst (ω : ExactPath) : (embed ω).1 = ω.length :=
  sorry

/-- The named conversion of a dependent pair of length and path back to an exact path. -/
def ofAll (ω : AllExactPaths) : ExactPath := ⟨ω.1, ω.2⟩

/-- `ofAll` is a left inverse of `embed` on exact paths. -/
theorem ofAll_embed (ω : ExactPath) : ofAll (embed ω) = ω :=
  sorry

/-- `ofAll` followed by `toAll` is the identity on `AllExactPaths`. -/
theorem toAll_ofAll (ω : AllExactPaths) : toAll ω.1 ω.2 = ω :=
  sorry

/-- Definition 9.2.5: a set `Ω` of exact execution paths is *prefix free* when no exact execution
path of `Ω` is a proper prefix of another, i.e. whenever `ω` is a prefix of `ω'` as bit strings
and both lie in `Ω`, the two have the same length. Stated through the canonical prefix-free
predicate of Theorem 9.2.1 on the `AllExactPaths` carrier. -/
def IsPrefixFree (Ω : Set ExactPath) : Prop :=
  ProbabilisticAlgorithm.IsPrefixFree (embed '' Ω)

/-- Specification of `ExactPath.IsPrefixFree` in the source wording: no exact execution path of
`Ω` is a proper prefix of any other. -/
theorem IsPrefixFree.iff (Ω : Set ExactPath) :
    IsPrefixFree Ω ↔ ∀ ⦃ω ω' : ExactPath⦄, ω ∈ Ω → ω' ∈ Ω →
      ω.path.toList <+: ω'.path.toList → ω.length = ω'.length :=
  sorry

/-- Bridge to the canonical prefix-free owner on `AllExactPaths`. -/
theorem IsPrefixFree.toAllExact {Ω : Set ExactPath} (h : IsPrefixFree Ω) :
    ProbabilisticAlgorithm.IsPrefixFree (embed '' Ω) :=
  sorry

/-- Reverse bridge: prefix-freeness of the image of `Ω` under `embed` gives the source-facing
predicate on `Ω`. -/
theorem IsPrefixFree.ofAllExact {Ω : Set ExactPath}
    (h : ProbabilisticAlgorithm.IsPrefixFree (embed '' Ω)) : IsPrefixFree Ω :=
  sorry

/-- Elimination form of Definition 9.2.5 used in the source's counting argument: in a
prefix-free set, a prefix of a path with a different length cannot also be a member. -/
theorem IsPrefixFree.not_properPrefix {Ω : Set ExactPath} (hΩ : IsPrefixFree Ω)
    {ω ω' : ExactPath} (hω : ω ∈ Ω) (hω' : ω' ∈ Ω)
    (hpre : ω.path.toList <+: ω'.path.toList) (hlen : ω.length ≠ ω'.length) : False :=
  sorry

end ExactPath

/-- The source's weight `2 ^ (-|ω|)` of an exact execution path `ω` of §9.1.2, as a real number. -/
noncomputable abbrev exactPathWeight (ω : ExactPath) : ℝ :=
  (2 : ℝ) ^ (-(ω.length : ℤ))

/-- The weight of an exact path agrees with the weight of its image under `toAll`. -/
theorem exactPathWeight_eq_pathWeight (ω : ExactPath) :
    exactPathWeight ω = pathWeight (ExactPath.embed ω) :=
  sorry

namespace ExactPath

/-- The source's sum `∑_{ω ∈ Ω} 2 ^ (-|ω|)` over a set `Ω` of exact execution paths. -/
noncomputable def totalWeight (Ω : Set ExactPath) : ℝ :=
  ∑' ω : ExactPath, Ω.indicator ProbabilisticAlgorithm.exactPathWeight ω

/-- The `ExactPath`-side weight sum is the weight sum of the image of `Ω` under `embed`, so it is
the `totalWeight` of Theorem 9.2.1. -/
theorem totalWeight_eq (Ω : Set ExactPath) :
    totalWeight Ω = ProbabilisticAlgorithm.totalWeight (ExactPath.embed '' Ω) :=
  sorry

/-- Definition 9.2.5, with the Kraft bound of the source's Theorem 9.1: for a prefix-free set `Ω`
of exact execution paths, `∑_{ω ∈ Ω} 2 ^ (-(|ω| : ℤ)) ≤ 1`, where `|ω| = ω.pathLength` is the
length of the bit string. The source's printed label of the bound is Theorem 9.1 (item
Theorem 9.2.1). -/
theorem tsum_weight_le_one (Ω : Set ExactPath) (hΩ : IsPrefixFree Ω)
    (hLen : ∀ ω ∈ Ω, pathLength ω = ω.length) : totalWeight Ω ≤ 1 :=
  sorry

end ExactPath

end ProbabilisticAlgorithm

end
