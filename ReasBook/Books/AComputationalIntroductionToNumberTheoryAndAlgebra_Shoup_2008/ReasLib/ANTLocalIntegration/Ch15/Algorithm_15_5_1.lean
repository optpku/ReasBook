/-
Authors: Yankun Wang
-/

module
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.ANTLocal.QuadraticSieve
public import Mathlib.Algebra.Field.ZMod
/-! The sieve actually visits r,r+p,... for each root residue r, and strips
all powers of p there. It does not test every integer separately for every
prime. Values at s≥1 are positive, so division loops cannot stick at zero. -/
@[expose] public section
noncomputable section
namespace ANTLocal.Ch15.SieveAlgorithm
open ANTLocal.QuadraticSieve ANTLocal.SmoothRelations
theorem value_positive (n s : ℕ) (hn : 1<n) (hs : 1≤s) : 0<value n s := by sorry
theorem sieve_correct (n y z : ℕ) (hn : 1<n) :
    (sieve n y z).length=z ∧ ∀ i : Fin z,
      (sieve n y z).getD i.val 0=1 ↔ Smooth y (value n (i.val+1)) := by sorry
theorem two_roots (n p : ℕ) [Fact p.Prime] (hp : p≠2) (hpn : ¬ p∣n) :
    (IsSquare (n:ZMod p) → (roots n p).length=2) ∧
      (¬ IsSquare (n:ZMod p) → (roots n p).length=0) := by sorry
theorem unique_binary_root (n : ℕ) : (roots n 2).length=1 := by sorry

theorem root_progressions (n p s : ℕ) (hp : p.Prime) (hs : 1 ≤ s) :
    p ∣ value n s ↔ ∃ r ∈ roots n p, s % p = r % p := by sorry

theorem root_via_shifted_square (n p r : ℕ) [Fact p.Prime] (hr : 1 ≤ r) :
    p ∣ value n r ↔ (((r+Nat.sqrt n : ℕ):ZMod p)^2 = (n:ZMod p)) := by sorry

theorem binary_root_parity (n r : ℕ) (hn : Odd n) (hr : 1 ≤ r) (hr₂ : r ≤ 2) :
    r ∈ roots n 2 ↔ Odd (r + Nat.sqrt n) := by sorry

end ANTLocal.Ch15.SieveAlgorithm
