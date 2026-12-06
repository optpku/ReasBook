/-
Authors: Yankun Wang
-/

module

public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.ANTLocal.IntRAM
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.ANTLocal.Euclid
public import Mathlib.Data.ZMod.Basic
public import Mathlib.GroupTheory.SpecificGroups.Cyclic
public import Mathlib.Data.List.OfFn

/-! # Definition 4 5 1: faithful source §§4.3/4.5; actual encoded RAM executions for runtime claims. -/

@[expose] public section

open ANTLocal ANTLocal.IntRAM

namespace ANT.Ch4

def effectiveThueIndex (n b rstar : ℕ) : ℕ :=
  (Euclid.trace n b).findIdx (fun row ↦ decide (row.r < rstar))

/-- The JSON includes the complete Effective Thue lemma after the introductory
EEA notation. The first below-threshold row is computed, not supplied as a
certificate of its desired bound. -/
theorem effective_thue (n b rstar tstar : ℕ) (hb : b < n)
    (hr : 0 < rstar) (hrn : rstar ≤ n) (hprod : n < rstar * tstar) :
    let j := effectiveThueIndex n b rstar
    j ≤ Euclid.divisions n b + 1 ∧
      Int.ModEq n (Euclid.r n b j) ((b : ℤ) * Euclid.t n b j) ∧
      Euclid.r n b j < rstar ∧ 0 < |Euclid.t n b j| ∧ |Euclid.t n b j| < tstar := by sorry


/-- The selected index is the first one strictly below the prescribed bound. -/
theorem effectiveThueIndex_minimal (n b rstar : ℕ) (hb : b < n)
    (hr : 0 < rstar) (hrn : rstar ≤ n) :
    let j := effectiveThueIndex n b rstar
    1 ≤ j ∧ j ≤ Euclid.divisions n b + 1 ∧ Euclid.r n b j < rstar ∧
      ∀ i < j, rstar ≤ Euclid.r n b i := by
  sorry

end ANT.Ch4

end
