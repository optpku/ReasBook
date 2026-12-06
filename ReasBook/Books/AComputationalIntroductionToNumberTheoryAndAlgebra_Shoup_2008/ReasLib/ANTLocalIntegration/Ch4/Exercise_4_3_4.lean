/-
Authors: Yankun Wang
-/

module

public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.ANTLocal.IntRAM
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.ANTLocal.Euclid
public import Mathlib.Data.ZMod.Basic
public import Mathlib.GroupTheory.SpecificGroups.Cyclic
public import Mathlib.Data.List.OfFn
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch4.Exercise_4_3_3

/-! # Exercise 4 3 4: faithful source §§4.3/4.5; actual encoded RAM executions for runtime claims. -/

@[expose] public section

open ANTLocal ANTLocal.IntRAM

namespace ANT.Ch4

def incrementalCRTList : List (ℕ × ℕ) → ℤ × ℕ
  | [] => (0, 1)
  | head :: tail =>
      let previous := incrementalCRTList tail
      incrementalCRT previous.2 head.2 previous.1.toNat head.1

/-- The source asks to process pairs one at a time; a left fold preserves that
order. The native data above is used on the reversed list below. -/
def incrementalCRTStep (current : ℤ × ℕ) (pair : ℕ × ℕ) : ℤ × ℕ :=
  incrementalCRT current.2 pair.2 current.1.toNat pair.1

def incrementalCRTMany (pairs : List (ℕ × ℕ)) : ℤ × ℕ :=
  pairs.foldl incrementalCRTStep (0, 1)

theorem incrementalCRT_many_correct {k : ℕ} (n a : Fin k → ℕ)
    (hn : ∀ i, 1 < n i) (ha : ∀ i, a i < n i)
    (hcop : Pairwise (fun i j ↦ Nat.Coprime (n i) (n j))) :
    let out := incrementalCRTMany (List.ofFn (fun i ↦ (a i, n i)))
    out.2 = ∏ i, n i ∧ 0 ≤ out.1 ∧ out.1 < out.2 ∧ ∀ i, Int.ModEq (n i) out.1 (a i) := by sorry

theorem incrementalCRT_many_time :
    ∃ program : Program, ∃ K : ℝ, 0 < K ∧ ∃ C d : ℕ, 0 < C ∧
    ∀ k : ℕ, ∀ n a : Fin k → ℕ, (∀ i, 1 < n i) → (∀ i, a i < n i) →
    Pairwise (fun i j ↦ Nat.Coprime (n i) (n j)) →
      let out := incrementalCRTMany (List.ofFn (fun i ↦ (a i, n i)))
      ComputesWithin program ((List.ofFn (fun i ↦ [(a i : ℤ), (n i : ℤ)])).flatten)
        [out.1, (out.2 : ℤ)] (K * (bitLength (∏ i, n i) : ℝ) ^ 2) C d := by sorry


/-- The incoming pair extends exactly the already processed prefix. -/
theorem incrementalCRT_per_pair_time :
    ∃ program : Program, ∃ K : ℝ, 0 < K ∧ ∃ C d : ℕ, 0 < C ∧
      ∀ k : ℕ, ∀ n a : Fin k → ℕ,
        (∀ i, 1 < n i ∧ a i < n i) → Pairwise (fun i j ↦ Nat.Coprime (n i) (n j)) →
        ∀ i : Fin k,
          let processed := (List.ofFn fun j ↦ (a j, n j)).take i.val
          let current := incrementalCRTMany processed
          let next := incrementalCRTStep current (a i, n i)
          ComputesWithin program [(current.2 : ℤ), (n i : ℤ), current.1, (a i : ℤ)]
            [next.1, (next.2 : ℤ)]
            (K * (bitLength (∏ j, n j) : ℝ) * (bitLength (n i) : ℝ)) C d := by
  sorry

end ANT.Ch4

end
