/-
Authors: Yankun Wang
-/

module

public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.ANTLocal.IntRAM
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.ANTLocal.Euclid

/-! # Exercise 4 2 3: faithful source Euclid trace and bit-RAM contract. -/

@[expose] public section

open Asymptotics ANTLocal.IntRAM ANTLocal

namespace ANT.Ch4

/-- The source assumes d=gcd(a,b)>0, allowing b=0; no unnecessary b>0
restriction is imposed on the identical coefficient sequences. -/
theorem scaled_inputs_same_coefficients (a b : ℕ) (hab : b ≤ a) (hd : 0 < Nat.gcd a b) :
    Euclid.divisions (a / Nat.gcd a b) (b / Nat.gcd a b) = Euclid.divisions a b ∧
      ∀ i : ℕ, i ≤ Euclid.divisions a b + 1 →
        Euclid.s (a / Nat.gcd a b) (b / Nat.gcd a b) i = Euclid.s a b i ∧
        Euclid.t (a / Nat.gcd a b) (b / Nat.gcd a b) i = Euclid.t a b i := by sorry

end ANT.Ch4

end
