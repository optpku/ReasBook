/-
Authors: Yankun Wang
-/

module

public import Mathlib.Data.ZMod.Basic
public import Mathlib.Algebra.Polynomial.Eval.Defs
public import Mathlib.Algebra.Polynomial.Eval.Degree
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch2.Definition_2_11_1_Arithmetic
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch2.Definition_2_11_5

/-!
# The root-count function `ω_f` of an integer polynomial

Reusable foundation for Shoup Exercise 2.47 (item "Exercise 2.11.2"): for a polynomial
`f : Polynomial ℤ` and a positive integer `n`, `ω_f(n)` counts the residue classes
`x : ZMod n` with `(f.map (Int.castRingHom (ZMod n))).eval x = 0`, equivalently the integers
`x ∈ {0,…,n−1}` with `f(x) ≡ 0 [ZMOD n]`.

The concrete data owners are the finite root sets `rootSet f n` and the cardinality-valued
arithmetic function `rootCount f`; multiplicativity itself is stated in the source-facing file.

Statements only; every proof body is `:= sorry`.
-/

public section

open Polynomial

namespace Shoup

namespace ArithmeticFunction

/-- The set of residue classes `x : ZMod n` at which the reduction of `f` modulo `n` vanishes. -/
noncomputable def rootSet (f : Polynomial ℤ) (n : ℕ) [NeZero n] : Finset (ZMod n) :=
  Finset.univ.filter fun x ↦ (f.map (Int.castRingHom (ZMod n))).eval x = 0

/-- Companion: membership in `rootSet f n` is vanishing of the reduction of `f` at `x`. -/
theorem rootSet_apply (f : Polynomial ℤ) (n : ℕ) [NeZero n] (x : ZMod n) :
    x ∈ rootSet f n ↔ (f.map (Int.castRingHom (ZMod n))).eval x = 0 :=
  sorry

/-- The root-count function `ω_f` on the positive integers, valued in `ℕ`: at a positive
integer `n` it is the cardinality of the root set in `ZMod n`. -/
noncomputable def rootCount (f : Polynomial ℤ) : Shoup.ArithmeticFunction ℕ :=
  fun n ↦
    -- Local instance justification (proof-local temporary data): `NeZero n.1` is derived from the
    -- positivity witness `n.2` for this one modulus; a global `NeZero` instance would be wrong.
    haveI : NeZero n.1 := ⟨n.2.ne'⟩
    (rootSet f n.1).card

/-- Companion: the defining equation of `rootCount` as the filtered cardinality in `ZMod n`. -/
theorem rootCount_spec (f : Polynomial ℤ) {n : ℕ} (hn : 0 < n) :
    (rootCount f) ⟨n, hn⟩ =
      -- Local instance justification (proof-local temporary data): `NeZero n` is derived from
      -- `hn : 0 < n` for this per-modulus statement; a global instance would be wrong.
      haveI : NeZero n := ⟨hn.ne'⟩
      (Finset.univ.filter fun x : ZMod n ↦
        (f.map (Int.castRingHom (ZMod n))).eval x = 0).card :=
  sorry

/-- Bridge: at a positive `n`, the canonical arithmetic function `toZeroHom (rootCount f)`
agrees with `rootCount f`. -/
theorem toZeroHom_rootCount (f : Polynomial ℤ) {n : ℕ} (hn : 0 < n) :
    ((toZeroHom (rootCount f) : _root_.ArithmeticFunction ℕ) : ℕ → ℕ) n =
      (rootCount f) ⟨n, hn⟩ :=
  sorry

/-- Companion: the source's count over the representatives `x ∈ {0,…,n−1}` is the count of
residue classes in `ZMod n`, namely the number of `x : Fin n` at which the reduction of `f`
vanishes. -/
theorem rootCount_eq_card_representatives (f : Polynomial ℤ) {n : ℕ} (hn : 0 < n) :
    (rootCount f) ⟨n, hn⟩ =
      -- Local instance justification (proof-local temporary data): `NeZero n` is derived from
      -- `hn : 0 < n` for this per-modulus statement; a global instance would be wrong.
      haveI : NeZero n := ⟨hn.ne'⟩
      (Finset.univ.filter fun x : Fin n ↦
        (f.map (Int.castRingHom (ZMod n))).eval ((x : ℤ) : ZMod n) = 0).card :=
  sorry

/-- Companion: congruence form of the root condition. For a modulus `n` with `NeZero n` and an
integer `x`, the reduction of `f` vanishes at the class of `x` if and only if
`f(x) ≡ 0 [ZMOD n]`. -/
theorem rootCount_eval_eq_zero_iff {f : Polynomial ℤ} {n : ℕ} [NeZero n] (x : ℤ) :
    (f.map (Int.castRingHom (ZMod n))).eval ((x : ℤ) : ZMod n) = 0 ↔ f.eval x ≡ 0 [ZMOD n] :=
  sorry

/-- Product kernel: for coprime positive `m` and `n`, a class `x : ZMod (m * n)` is a root of the
reduction of `f` if and only if its Chinese-remainder image lies in the product of the root sets
modulo `m` and modulo `n`. -/
theorem rootCondition_prod (f : Polynomial ℤ) {m n : ℕ} [NeZero m] [NeZero n] (hmn : m.Coprime n)
    (x : ZMod (m * n)) :
    (f.map (Int.castRingHom (ZMod (m * n)))).eval x = 0 ↔
      (ZMod.chineseRemainder hmn).toEquiv x ∈ rootSet f m ×ˢ rootSet f n :=
  sorry

/-- Cardinality transport: for coprime positive `m` and `n`, the number of roots modulo `m * n`
is the product of the numbers of roots modulo `m` and modulo `n`. -/
theorem card_rootSet_prod (f : Polynomial ℤ) {m n : ℕ} [NeZero m] [NeZero n] (hmn : m.Coprime n) :
    (rootSet f (m * n)).card = (rootSet f m).card * (rootSet f n).card :=
  sorry

end ArithmeticFunction

end Shoup

end
