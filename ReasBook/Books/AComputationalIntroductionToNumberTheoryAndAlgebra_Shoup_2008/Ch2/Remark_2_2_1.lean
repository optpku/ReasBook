/-
Authors: Yankun Wang
-/

module

public import Mathlib.Data.Int.ModEq
public import Mathlib.Order.Defs.Unbundled
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch2.Theorem_2_2_1

public section

/-!
# Remark 2.2.1: congruence modulo a fixed modulus is an equivalence relation

Remark 2.2.1: if the modulus `n` is viewed as fixed, then Theorem 2.2 says that the binary
relation `a ≡ b (mod n)` is an equivalence relation on `ℤ`.

The canonical owner is the unbundled relation `Int.ModEq n` on `ℤ`, equipped below with the
Prop-valued class `IsEquiv ℤ (Int.ModEq n)`. Since mathlib's congruence laws require no positivity
hypothesis, the class instance is available for every integer modulus. The labeled source-facing
statement retains the textbook's positive modulus `0 < n` and all three clauses of Theorem 2.2;
its proofs go through the existing bridges `Int.ModEq.refl_of_pos`,
`Int.ModEq.symm_of_pos`, and `Int.ModEq.trans_of_pos`.
-/

namespace Int.ModEq

/-- Every fixed integer modulus `n` makes congruence an equivalence relation on `ℤ`, in the
canonical Prop-valued class form `IsEquiv ℤ (Int.ModEq n)`. -/
instance instIsEquiv (n : ℤ) : IsEquiv ℤ (ModEq n) where
  refl := ModEq.refl
  symm := fun _ _ ↦ ModEq.symm
  trans := fun _ _ _ ↦ ModEq.trans

/-- Remark 2.2.1: for a fixed positive modulus `n`, congruence modulo `n` is an equivalence
relation on `ℤ`; in canonical unbundled form, `IsEquiv ℤ (ModEq n)`. -/
theorem isEquiv_of_pos {n : ℤ} (hn : 0 < n) : IsEquiv ℤ (ModEq n) :=
  sorry

/-- The `Setoid` associated to congruence modulo `n`: its underlying relation is congruence
itself, so its equivalence classes are congruence classes. -/
def congruenceSetoid (n : ℤ) : Setoid ℤ :=
  ⟨ModEq n, Equivalence.of_isEquiv (ModEq n)⟩

/-- The relation of `Int.ModEq.congruenceSetoid n` is `Int.ModEq n`. -/
theorem congruenceSetoid_rel (n : ℤ) : (congruenceSetoid n).r = ModEq n :=
  sorry

/-- Remark 2.2.1 (1): for a fixed positive modulus `n`, congruence on `ℤ` is reflexive:
`a ≡ a [ZMOD n]` for every `a : ℤ`. -/
theorem isEquiv_of_pos_refl {n : ℤ} (hn : 0 < n) (a : ℤ) : a ≡ a [ZMOD n] :=
  sorry

/-- Remark 2.2.1 (2): for a fixed positive modulus `n`, congruence on `ℤ` is symmetric:
`a ≡ b [ZMOD n]` implies `b ≡ a [ZMOD n]`. -/
theorem isEquiv_of_pos_symm {n : ℤ} (hn : 0 < n) (a b : ℤ) :
    a ≡ b [ZMOD n] → b ≡ a [ZMOD n] :=
  sorry

/-- Remark 2.2.1 (3): for a fixed positive modulus `n`, congruence on `ℤ` is transitive:
`a ≡ b [ZMOD n]` and `b ≡ c [ZMOD n]` imply `a ≡ c [ZMOD n]`. -/
theorem isEquiv_of_pos_trans {n : ℤ} (hn : 0 < n) (a b c : ℤ) :
    a ≡ b [ZMOD n] → b ≡ c [ZMOD n] → a ≡ c [ZMOD n] :=
  sorry

end Int.ModEq
