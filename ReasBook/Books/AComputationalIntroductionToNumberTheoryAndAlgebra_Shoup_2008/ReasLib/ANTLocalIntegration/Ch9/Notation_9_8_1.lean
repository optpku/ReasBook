/-
Authors: Yankun Wang
-/

module
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch9.SourceRandomFactored

@[expose] public section
namespace AntStatements.Ch9

/-- N₀=m. Nᵢ is the ith executed draw and defaults to 1 after stopping. -/
def sourceRSChoice {m : ℕ} (ns : SourceRSPath m) : ℕ → ℕ
  | 0 => m
  | i+1 => sourceRSValue i ns

theorem sourceRSChoice_unentered {m : ℕ} (ns : SourceRSPath m) (i : ℕ)
    (h : ns.val.length < i) : sourceRSChoice ns i = 1 := by
  cases i with
  | zero => omega
  | succ i =>
    change ((ns.val[i]?).getD 1) = 1
    rw [List.getElem?_eq_none (by omega)]
    rfl

end AntStatements.Ch9
