/-
Authors: Yankun Wang
-/

module

public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch2.Definition_2_11_3_SpecialFunctions
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch2.Definition_2_11_4
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch2.Definition_2_11_5
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.NumberTheory.ArithmeticFunction.Moebius
public import Mathlib.Data.Nat.Totient

/-!
# Multiplicativity of `I`, `1`, `μ`, and `φ` (Shoup, Remark 2.11.2)

After Definition 2.11.5, the source records that the arithmetic functions `I`, the constant
function `1`, and the Möbius function `μ` are multiplicative, and that Euler's function `φ` is
multiplicative by Theorem 2.9 (pipeline label `Theorem 2.6.1`).

The source carrier `Shoup.ArithmeticFunction R = {n : ℕ // 0 < n} → R` is kept for the
source-facing statements, and the zero-extension bridge `toZeroHom` transports each function to
mathlib's canonical owner `ArithmeticFunction R`, where the predicate
`ArithmeticFunction.IsMultiplicative` lives. All four functions are real-valued as in the source.
The finished remark then announces the following theorem, whose statement is not part of this
item.
-/

public section

namespace Shoup.ArithmeticFunction

/-- `μ` as a real-valued arithmetic function: at each positive index `n` it is the integer Möbius
value `ArithmeticFunction.moebius n`, coerced to `ℝ`. -/
noncomputable def moebiusReal : Shoup.ArithmeticFunction ℝ :=
  ofNatFun (fun n ↦ ((_root_.ArithmeticFunction.moebius n : ℤ) : ℝ))

/-- Value companion for `moebiusReal`: at a positive index `n`, the real Möbius function takes the
integer Möbius value `ArithmeticFunction.moebius n`, coerced to `ℝ`. -/
theorem moebiusReal_apply (n : ℕ) (hn : 0 < n) :
    moebiusReal ⟨n, hn⟩ = ((_root_.ArithmeticFunction.moebius n : ℤ) : ℝ) :=
  sorry

/-- Euler's function `φ` as an arithmetic function on the positive integers, given by
`Nat.totient`. -/
def totientNat : Shoup.ArithmeticFunction ℕ :=
  ofNatFun Nat.totient

/-- Value companion for `totientNat`: at a positive index `n`, Euler's function takes the value
`Nat.totient n`. -/
theorem totientNat_apply (n : ℕ) (hn : 0 < n) :
    totientNat ⟨n, hn⟩ = Nat.totient n :=
  sorry

/-- Euler's function `φ` as a real-valued arithmetic function, the value type used by the source's
multiplicativity remark. -/
noncomputable def totientReal : Shoup.ArithmeticFunction ℝ :=
  ofNatFun (fun n ↦ ((Nat.totient n : ℕ) : ℝ))

/-- Value companion for `totientReal`: at a positive index `n`, the real Euler function takes the
value `Nat.totient n`, coerced to `ℝ`. -/
theorem totientReal_apply (n : ℕ) (hn : 0 < n) :
    totientReal ⟨n, hn⟩ = ((Nat.totient n : ℕ) : ℝ) :=
  sorry

/-- Remark 2.11.2 (1): the arithmetic function `I`, the source identity function (value `1` at
`n = 1` and `0` elsewhere), is multiplicative. -/
theorem isMultiplicative_identity :
    (_root_.ArithmeticFunction.IsMultiplicative (toZeroHom (identity : Shoup.ArithmeticFunction ℝ))) :=
  sorry

/-- Remark 2.11.2 (2): the arithmetic function `1`, the constant function with value `1` at every
positive index, is multiplicative. -/
theorem isMultiplicative_constOne :
    (_root_.ArithmeticFunction.IsMultiplicative (toZeroHom (constOne : Shoup.ArithmeticFunction ℝ))) :=
  sorry

/-- Remark 2.11.2 (3): the Möbius function `μ`, read through `moebiusReal` as a real-valued
arithmetic function, is multiplicative. -/
theorem isMultiplicative_moebius :
    (_root_.ArithmeticFunction.IsMultiplicative (toZeroHom moebiusReal)) :=
  sorry

/-- Remark 2.11.2 (4): Euler's function `φ`, read through `totientReal` as a real-valued
arithmetic function, is multiplicative. -/
theorem isMultiplicative_totient :
    (_root_.ArithmeticFunction.IsMultiplicative (toZeroHom totientReal)) :=
  sorry

end Shoup.ArithmeticFunction

/-
Remark 2.11.2: canonical owners of the same multiplicative functions. `I` is mathlib's
`1 : ArithmeticFunction R` (see `Shoup.ArithmeticFunction.toZeroHom_identity`), while
`ArithmeticFunction.id` is the function `n ↦ n` and is not the source `I`; the constant
function `1` is mathlib's `1`, and `μ` is `ArithmeticFunction.moebius`. `Nat.totient_mul` is
the two-factor multiplicativity of `φ`.
-/
#check @ArithmeticFunction.isMultiplicative_one ℝ
#check @Shoup.ArithmeticFunction.toZeroHom_identity ℝ
#check @ArithmeticFunction.isMultiplicative_moebius
#check @ArithmeticFunction.IsMultiplicative.intCast
#check @Nat.totient_mul

end
