/-
Authors: Yankun Wang
-/

module

public import Mathlib.Data.List.OfFn
public import Mathlib.SetTheory.Descriptive.Tree

/-!
# Execution paths of a probabilistic algorithm (§9.2)

Definition 9.2.2 of the source introduces the notion of an *execution path*: for a fixed
algorithm `A` and input `x`, a finite bit string `λ` of length `ℓ` can be used to "drive" the
execution of `A` on `x` for up to `ℓ` steps, the `i`-th bit of `λ` being the value assigned to
the random variable when the `i`-th executed instruction is `γ ← RAND`. The reader is invited to
visualize `λ` as a finite path in the infinite binary tree, branching left on a `0` bit and
right on a `1` bit.

This module owns that reusable object. The carrier is the transparent type synonym
`ExecutionPath ℓ := Fin ℓ → Bool`: the length is carried in the type, and "the `i`-th bit of
`λ`" is literally the application `λ i`. The bit string is bridged to the list carrier
`List Bool` (the depth-`ℓ` node of the infinite binary tree) through `toList` / `ofList`, and
the branching move is `extend`, appending a single `0`/`1` bit. The tree picture is anchored on
mathlib's `Descriptive.tree` (with `Descriptive.Tree.subAt` referenced as the residual-subtree
notion), while `List.IsPrefix` names the finite path sitting above an initial segment.

The operational clause of the definition ("if the `i`-th instruction is `γ ← RAND` then the
`i`-th bit is assigned to `γ`") presupposes a machine/instruction model for `A` that is not
available here; this module deliberately formalizes the path as data together with its bit
accessor `bit`, and does not invent an algorithm model.
-/

@[expose] public section

namespace ProbabilisticAlgorithm

/-- The source's *execution path* of length `ℓ`: a finite bit string with a bit assigned to each
of the first `ℓ` execution steps. The length is carried in the type, and `w i` is the `i`-th bit
of `w`. -/
abbrev ExecutionPath (ℓ : ℕ) : Type := Fin ℓ → Bool

namespace ExecutionPath

variable {ℓ : ℕ}

/-- The source's "the `i`-th bit of `λ`": the bit of the execution path `w` read at step `i`.
This is the data-level reading of "the `i`-th bit of `λ` is assigned to `γ`" once the `i`-th
executed instruction is `γ ← RAND`. -/
def bit (w : ExecutionPath ℓ) (i : Fin ℓ) : Bool := w i

/-- The execution path `w` viewed as the bit string (depth-`ℓ` node of the infinite binary tree)
attained by reading its bits in order. -/
def toList (w : ExecutionPath ℓ) : List Bool := List.ofFn w

/-- The bit string `l` viewed as an execution path of length `l.length`, the converse of
`toList`. -/
def ofList (l : List Bool) : ExecutionPath l.length := l.get

/-- The source's branching move on the binary tree: `extend w b` is the execution path obtained
from `w` by appending the bit `b` (`false`, a `0` bit, branches left; `true`, a `1` bit, branches
right). -/
def extend (w : ExecutionPath ℓ) (b : Bool) : ExecutionPath (ℓ + 1) := Fin.snoc w b

/-- The list view of an execution path has exactly its prescribed length `ℓ`. -/
theorem toList_length (w : ExecutionPath ℓ) : w.toList.length = ℓ :=
  sorry

/-- The `i`-th entry of the list view of `w` is the `i`-th bit of `w`. -/
theorem get_toList (w : ExecutionPath ℓ) (i : Fin w.toList.length) :
    w.toList.get i = w (Fin.cast (toList_length w) i) :=
  sorry

/-- The list view is a left inverse of `ofList`: reading `l` as a path and back returns the bit
string `l`. -/
theorem toList_ofList (l : List Bool) : (ofList l).toList = l :=
  sorry

/-- The list view is a right inverse of `ofList`, up to the (definitional-length) cast
`Fin.cast (toList_length w)`: reading `w` as a bit string and back returns `w`. -/
theorem ofList_toList (w : ExecutionPath ℓ) :
    ofList w.toList = fun i => w (Fin.cast (toList_length w) i) :=
  sorry

/-- The depth-`k` initial segment of the bit string of `w` is a prefix of `w.toList`, i.e. the
depth-`k` node of the infinite binary tree lies above the depth-`ℓ` node of `w`; the reverse
depth-increasing move is `extend`. -/
theorem take_toList (w : ExecutionPath ℓ) (k : ℕ) : w.toList.take k <+: w.toList :=
  sorry

/-- Branching appends the chosen `0`/`1` bit to the bit string of the path. -/
theorem toList_extend (w : ExecutionPath ℓ) (b : Bool) :
    (extend w b).toList = w.toList ++ [b] :=
  sorry

/-- Two paths extended by different bits (or from different paths) are distinct: the two branches
out of a node of the binary tree are disjoint. -/
theorem extend_injective (ℓ : ℕ) :
    Function.Injective (fun p : ExecutionPath ℓ × Bool => extend p.1 p.2) :=
  sorry

end ExecutionPath

end ProbabilisticAlgorithm

end
