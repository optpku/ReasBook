/-
Authors: Yankun Wang
-/

module

public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch5.Exercise_5_4_1
public import Mathlib.Data.Nat.Prime.Basic

/-! Shoup, Exercise 5.18. The emitter is an external output stream. The work
counter counts initializations, inspected flags, marking writes and emitted values. -/

@[expose] public section

namespace Nat

/-- Result of an enumerator with an external fold accumulating the output.
The auxiliary count includes the maximum simultaneously live flag-array slots. -/
structure SieveRun (α : Type) where
  output : α
  auxSlots : ℕ
  work : ℕ

/-- Output all flagged integers of the ordinary sieve in order. -/
def plainSieveFold {α : Type} (n : ℕ) (emit : α → ℕ → α) (init : α) : SieveRun α := Id.run do
  let (flags, steps) := sieveArrayRun n
  let mut output := init
  let mut work := steps
  for i in [2:n + 1] do
    work := work + 1
    if flags[i]! = 1 then
      output := emit output i
      work := work + 1
  return ⟨output, flags.size, work⟩

/-- Sieve the primes through √n once and then mark successive disjoint blocks.
Only the small sieve and the current block are kept. Each prime p starts marking
at the first multiple in the block that is at least 2p. -/
def segmentedSieveFold {α : Type} (n : ℕ) (emit : α → ℕ → α) (init : α) : SieveRun α := Id.run do
  let b := n.sqrt
  let width := max 1 b
  let (small, steps) := sieveArrayRun b
  let mut output := init
  let mut auxSlots := small.size
  let mut work := steps
  for blockIndex in [0:(n + width - 2) / width] do
    let lo := 2 + blockIndex * width
    let hi := min (lo + width) (n + 1)
    let mut block := _root_.Array.replicate (hi - lo) (1 : ℕ)
    auxSlots := max auxSlots (small.size + block.size)
    work := work + block.size
    for p in [2:b + 1] do
      work := work + 1
      if small[p]! = 1 then
        let first := max 2 ((lo + p - 1) / p)
        for j in [first:(hi - 1) / p + 1] do
          block := block.set! (j * p - lo) 0
          work := work + 1
    for i in [lo:hi] do
      work := work + 1
      if block[i - lo]! = 1 then
        output := emit output i
        work := work + 1
  return ⟨output, auxSlots, work⟩

/-- An enumerator sends its output to an arbitrary external consumer. -/
structure SieveAlgorithm where
  run : {α : Type} → ℕ → (α → ℕ → α) → α → SieveRun α

def SieveAlgorithm.naive : SieveAlgorithm := ⟨plainSieveFold⟩
def SieveAlgorithm.segmented : SieveAlgorithm := ⟨segmentedSieveFold⟩

/-- Collect the emitted stream only when an output list is desired. -/
def SieveAlgorithm.primes (A : SieveAlgorithm) (n : ℕ) : List ℕ :=
  (A.run n (fun (xs : List ℕ) x ↦ x :: xs) []).output.reverse

def SieveAlgorithm.auxSlots (A : SieveAlgorithm) (n : ℕ) : ℕ :=
  (A.run n (fun (_ : Unit) _ ↦ ()) ()).auxSlots

def SieveAlgorithm.work (A : SieveAlgorithm) (n : ℕ) : ℕ :=
  (A.run n (fun (_ : Unit) _ ↦ ()) ()).work

def SieveAlgorithm.ComputesFirstPrimes (A : SieveAlgorithm) (n : ℕ) : Prop :=
  (∀ m : ℕ, m ∈ A.primes n ↔ m ≤ n ∧ m.Prime) ∧
    (A.primes n).Pairwise (· < ·)

end Nat
