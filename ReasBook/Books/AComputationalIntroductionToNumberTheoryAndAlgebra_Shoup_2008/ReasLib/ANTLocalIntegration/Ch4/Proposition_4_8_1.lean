/-
Authors: Yankun Wang
-/

module

public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.ANTLocal.IntRAM
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.ANTLocal.Euclid
public import Mathlib.Data.ZMod.Basic
public import Mathlib.Data.Int.ModEq
public import Mathlib.Data.List.OfFn

/-! # Proposition 4 8 1: source-faithful local Statement stage.
Any conjectural or cost-model premises are explicit; proofs may remain sorry. -/

@[expose] public section

open ANTLocal ANTLocal.IntRAM

namespace ANT.Ch4

theorem bad_moduli_product_congruence {k : ℕ} (n : Fin k → ℕ) (bad : Finset (Fin k))
    (hn : ∀ i, 0 < n i) (hcop : Pairwise (fun i j ↦ Nat.Coprime (n i) (n j)))
    (M P ell : ℕ) (a b : ℤ) (ha : 0 ≤ a ∧ a ≤ M) (hbad : bad.card ≤ ell)
    (hP : ∀ S : Finset (Fin k), S.card ≤ ell → (∏ i ∈ S, n i) ≤ P)
    (hgood : ∀ i, i ∉ bad → Int.ModEq (n i) a b) :
    let t := ∏ i ∈ bad, n i
    1 ≤ t ∧ t ≤ P ∧ 0 ≤ a * t ∧ a * t ≤ M * P ∧
      (0 : ℤ) < t ∧ Int.ModEq (∏ i, n i) (a * t) (b * t) := by sorry

end ANT.Ch4

end
