/-
Authors: Yankun Wang
-/

module

public import Mathlib.GroupTheory.SpecificGroups.Cyclic
public import Mathlib.Data.ZMod.QuotientGroup
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch6.Definition_6_5_1

/-! # Theorem 6 5 10: source-faithful local Statement stage.
Proof obligations may remain `sorry`; no proof completion is asserted. -/

@[expose] public section

namespace ANT.Ch6

theorem order_of_integer_multiple {G : Type*} [AddCommGroup G] (a : G)
    (n : ℕ) (hn : 0 < n) (ha : addOrderOf a = n) (m : ℤ) :
    addOrderOf (m • a) = n / Nat.gcd m.natAbs n := by
      subst n
      cases m with
      | ofNat k =>
        cases k with
        | zero => simp [Nat.div_self hn]
        | succ k =>
          simpa only [Int.ofNat_eq_natCast, Int.natAbs_natCast, natCast_zsmul, Nat.gcd_comm] using
            (addOrderOf_nsmul' (n := k + 1) a (Nat.succ_ne_zero k))
      | negSucc k =>
        rw [Int.negSucc_eq, neg_smul, addOrderOf_neg, Int.natAbs_neg]
        have hk : (↑k + 1 : ℤ) = ((k + 1 : ℕ) : ℤ) := by norm_num
        rw [hk, Int.natAbs_natCast, natCast_zsmul, Nat.gcd_comm]
        exact addOrderOf_nsmul' a (Nat.succ_ne_zero k)

end ANT.Ch6

end
