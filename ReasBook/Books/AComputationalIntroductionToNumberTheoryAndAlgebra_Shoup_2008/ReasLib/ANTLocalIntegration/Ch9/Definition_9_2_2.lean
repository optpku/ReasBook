/-
Authors: Yankun Wang
-/

module
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch9.Definition_9_2_7

public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch9.Definition_9_2_2_ExecutionPath

/-!
# Definition 9.2.2 (execution paths)

The source fixes an algorithm `A` and an input `x` and lets `λ` be a finite bit string of length
`ℓ`. Such a `λ` is called an *execution path*: it is read as a finite path in the infinite binary
tree, starting at the root, branching left on a `0` bit and right on a `1` bit.

The reusable object is owned by `ProbabilisticAlgorithm.ExecutionPath` in
`Ch9/Definition_9_2_2_ExecutionPath.lean`: a length-indexed bit string `Fin ℓ → Bool`, with
`ExecutionPath.bit` for "the `i`-th bit of `λ`", the list/tree-node view `toList` / `ofList`, the
branching move `extend` (append `false` to branch left, `true` to branch right) and the
prefix/round-trip/branching companions. The operational clause that drives the execution of `A`
("if the `i`-th instruction is `γ ← RAND` then the `i`-th bit is assigned to `γ`") presupposes a
machine/instruction model and is owned by Definition 9.2.3 through
`ProbabilisticAlgorithm.ValidStep` and `ProbabilisticAlgorithm.DrivenExecution`; it is not
formalized here. The labeled `#check` block below is the source-facing entry of this item; the
`Fin.snoc` / `List.ofFn` / `Descriptive.tree` anchors are canonical references only.
-/

@[expose] public section

namespace ProbabilisticAlgorithm

/- Definition 9.2.2 (canonical-reuse `#check` block): the execution path of the source is the
length-indexed bit string owned by `ProbabilisticAlgorithm.ExecutionPath` in
`Ch9/Definition_9_2_2_ExecutionPath.lean`. The anchors below pin the canonical mathlib notions
behind it — `Fin.snoc` is the branching construction, `List.ofFn` / `List.length_ofFn` /
`List.get_ofFn` / `List.ofFn_get` realize the fixed-length tuple ↔ list correspondence, and
`Descriptive.tree Bool` is the ambient infinite binary tree with `Descriptive.Tree.subAt` naming
its residual subtrees (anchored for reference only, with no declarative claim) — followed by this
item's own owner, its bit accessor, and its branching map. -/
#check Fin.snoc
#check List.ofFn
#check List.length_ofFn
#check List.get_ofFn
#check List.ofFn_get
#check Descriptive.tree
#check Descriptive.Tree.subAt
#check ProbabilisticAlgorithm.ExecutionPath
#check ProbabilisticAlgorithm.ExecutionPath.bit
#check ProbabilisticAlgorithm.ExecutionPath.toList
#check ProbabilisticAlgorithm.ExecutionPath.ofList
#check ProbabilisticAlgorithm.ExecutionPath.extend
#check ProbabilisticAlgorithm.ExecutionPath.toList_length
#check ProbabilisticAlgorithm.ExecutionPath.toList_ofList
#check ProbabilisticAlgorithm.ExecutionPath.ofList_toList
#check ProbabilisticAlgorithm.ExecutionPath.take_toList
#check ProbabilisticAlgorithm.ExecutionPath.toList_extend
#check ProbabilisticAlgorithm.ExecutionPath.extend_injective

end ProbabilisticAlgorithm

end

@[expose] public section
namespace AntStatements.Ch9

/-- Appending a path bit drives the next instruction. It is ignored at
an ordinary instruction, used at RAND, and advances nothing after halt. -/
theorem sourceDriveWord_append_bit {S : Type*} (kind : S → SourceDriverKind)
    (next : Bool → S → S) (start : S) (w : List Bool) (b : Bool) :
    sourceDriveWord kind next start (w ++ [b]) =
      match kind (sourceDriveWord kind next start w) with
      | .ordinary => next false (sourceDriveWord kind next start w)
      | .random => next b (sourceDriveWord kind next start w)
      | .halt => sourceDriveWord kind next start w := by sorry

end AntStatements.Ch9
