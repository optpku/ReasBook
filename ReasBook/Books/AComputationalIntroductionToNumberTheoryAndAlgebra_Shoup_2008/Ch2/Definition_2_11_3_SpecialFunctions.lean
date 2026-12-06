/-
Authors: Yankun Wang
-/

module

public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch2.Definition_2_11_1_Arithmetic
public import Mathlib.NumberTheory.ArithmeticFunction.Defs

/-!
# The identity function `I` and the constant function `1` (Shoup, Definition 2.11.3)

Reusable foundation for Definition 2.11.3: the arithmetic function `I`, which takes the value `1` at
`n = 1` and `0` otherwise, and the constant arithmetic function `1`, which takes the value `1`
everywhere. Both are concrete data on the source carrier `Shoup.ArithmeticFunction R`, and
`toZeroHom_identity` identifies `I` with mathlib's canonical `1 : ArithmeticFunction R`.

The Möbius function `μ`, also introduced in Definition 2.11.3, is owned by the separate `μ` item.

The constant-function bridge is proved here for use in Möbius inversion.
-/

public section

namespace Shoup

namespace ArithmeticFunction

/-- Definition 2.11.3 (1): the arithmetic function `I`, sending `n` to `1` when `n = 1` and to `0`
otherwise. -/
def identity {R : Type u} [One R] [Zero R] : Shoup.ArithmeticFunction R :=
  ofNatFun (fun n ↦ if n = 1 then 1 else 0)

/-- Definition 2.11.3 (2): the constant arithmetic function `1`, sending every `n` to `1`. -/
def constOne {R : Type u} [One R] : Shoup.ArithmeticFunction R :=
  ofNatFun (fun _ ↦ 1)

/-- Value formula for `I`: at a positive index `n`, `I n` is `1` if `n = 1` and `0` otherwise. -/
theorem identity_apply {R : Type u} [One R] [Zero R] (n : ℕ) (hn : 0 < n) :
    identity (R := R) ⟨n, hn⟩ = if n = 1 then 1 else 0 :=
  sorry

/-- `I` takes the value `1` at `n = 1`. -/
theorem identity_apply_one {R : Type u} [One R] [Zero R] :
    identity (R := R) ⟨1, Nat.one_pos⟩ = (1 : R) :=
  sorry

/-- `I` takes the value `0` at every positive index `n ≠ 1`. -/
theorem identity_apply_ne {R : Type u} [One R] [Zero R] {n : ℕ} (hn : 0 < n) (h : n ≠ 1) :
    identity (R := R) ⟨n, hn⟩ = (0 : R) :=
  sorry

/-- Value formula for `1`: the constant function `1` takes the value `1` at every positive
index. -/
theorem constOne_apply {R : Type u} [One R] (n : ℕ) (hn : 0 < n) :
    constOne (R := R) ⟨n, hn⟩ = (1 : R) := by
  exact ofNatFun_apply (fun _ ↦ (1 : R)) n hn

/-- Bridge: under `toZeroHom`, the source identity function `I` is mathlib's canonical
`1 : ArithmeticFunction R`. -/
theorem toZeroHom_identity {R : Type u} [One R] [Zero R] :
    toZeroHom (identity (R := R)) =
      ((1 : _root_.ArithmeticFunction R) : _root_.ArithmeticFunction R) :=
  sorry

/-- Bridge, applied form: the zero extension of `I` agrees with mathlib's canonical `1`. -/
theorem toZeroHom_identity_apply {R : Type u} [One R] [Zero R] (n : ℕ) :
    (toZeroHom (identity (R := R)) : _root_.ArithmeticFunction R) n =
      ((1 : _root_.ArithmeticFunction R) : _root_.ArithmeticFunction R) n :=
  sorry

/-- Bridge, applied form: the zero extension of the constant function `1` sends `0` to `0` and
every positive integer to `1`. -/
theorem toZeroHom_constOne_apply {R : Type u} [One R] [Zero R] (n : ℕ) :
    (toZeroHom (constOne (R := R)) : _root_.ArithmeticFunction R) n = if n = 0 then 0 else 1 := by
  by_cases hn : 0 < n
  · simp only [toZeroHom_apply, dif_pos hn, constOne_apply, if_neg (Nat.ne_of_gt hn)]
  · simp [Nat.eq_zero_of_not_pos hn]

end ArithmeticFunction

end Shoup

end
