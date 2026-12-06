/-
Authors: Yankun Wang
-/

module

public import Mathlib.NumberTheory.ArithmeticFunction.Defs
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch2.Definition_2_11_1_Arithmetic
public import Mathlib.Data.Real.Basic

/-!
# Multiplicativity after dropping the condition `f (1) = 1`

Shoup, Exercise 2.46 (pipeline label `Exercise 2.11.1`). The source definition of a multiplicative
arithmetic function requires `f 1 = 1` together with the coproduct law on positive coprime inputs.
`IsCoprimeMultiplicative` keeps only the coproduct law, and the companion lemmas relate it to
mathlib's canonical predicate `ArithmeticFunction.IsMultiplicative`.

The source quantifies over the positive integers, which is exactly the carrier
`Shoup.ArithmeticFunction R = {n : ℕ // 0 < n} → R`; coprimality is read on the underlying
natural numbers. The pair `m = n = 1` is an instance of the law and forces `f 1 * f 1 = f 1`.

Statements only; every proof body is `:= sorry`.
-/

public section

namespace Shoup.ArithmeticFunction

/-- An arithmetic function satisfies the coproduct law (dropping the requirement `f 1 = 1`) when
`f m * f n = f (m * n)` for all coprime positive integers `m` and `n`. -/
@[expose] def IsCoprimeMultiplicative {R : Type u} [Mul R]
    (f : Shoup.ArithmeticFunction R) : Prop :=
  ∀ m n : {k : ℕ // 0 < k}, m.1.Coprime n.1 → f m * f n = f (m * n)

/-- Specification of `IsCoprimeMultiplicative` as the pointwise coproduct law on positive
coprime inputs. -/
theorem isCoprimeMultiplicative_iff {R : Type u} [Mul R] (f : Shoup.ArithmeticFunction R) :
    IsCoprimeMultiplicative f ↔
      ∀ m n : {k : ℕ // 0 < k}, m.1.Coprime n.1 → f m * f n = f (m * n) :=
  sorry

/-- Apply companion for `IsCoprimeMultiplicative`: the value-level coproduct law. -/
theorem IsCoprimeMultiplicative.map_coprime {R : Type u} [Mul R]
    {f : Shoup.ArithmeticFunction R} (hf : IsCoprimeMultiplicative f)
    {m n : {k : ℕ // 0 < k}} (hmn : m.1.Coprime n.1) :
    f m * f n = f (m * n) :=
  sorry

/-- The identically zero arithmetic function satisfies the coproduct law without `f 1 = 1`. -/
theorem zero_isCoprimeMultiplicative {R : Type u} [MulZeroClass R] :
    IsCoprimeMultiplicative (fun _ ↦ (0 : R)) :=
  sorry

/-- Restoring `f 1 = 1` upgrades the dropped-clause predicate for `ℝ`-valued functions to
mathlib's canonical `ArithmeticFunction.IsMultiplicative` on the extension by `0`. -/
theorem toZeroHom_isMultiplicative_of_map_one {f : Shoup.ArithmeticFunction ℝ}
    (hf : IsCoprimeMultiplicative f) (h1 : f 1 = 1) :
    (_root_.ArithmeticFunction.IsMultiplicative (toZeroHom f)) :=
  sorry

/-- Source-to-canonical bridge: mathlib-multiplicativity of the extension by `0` of an
`ℝ`-valued function `f : Shoup.ArithmeticFunction ℝ` is exactly `f 1 = 1` together with the
coproduct law, so the canonical predicate is the source definition once the dropped clause
is restored. -/
theorem isCoprimeMultiplicative_iff_map_one_and_toZeroHom_isMultiplicative
    (f : Shoup.ArithmeticFunction ℝ) :
    IsCoprimeMultiplicative f ↔
      f 1 = 1 ∧ _root_.ArithmeticFunction.IsMultiplicative (toZeroHom f) :=
  sorry

end Shoup.ArithmeticFunction

end
