/-
Authors: Yankun Wang
-/

module

public import Mathlib.Data.Set.Countable
public import Mathlib.Data.PNat.Equiv

/-!
# Remark 21.4.4 (book: Appendix A3): characterizations of countable sets

Source (Shoup, Appendix A3, keyed as Remark 21.4.4): for a set `S`, the following are equivalent:
`S` is countable; there is a surjective function `ℤ⁺ → S`; and there is an injective function
`S → ℤ⁺`.

Here `ℤ⁺` is the positive integers, represented by `ℕ+`, and `Set.Countable` is the owner of
"countable" from Definition 21.4.3. The empty set is the reason the surjection clause carries the
side condition `S = ∅`: no map from the nonempty `ℕ+` is onto the empty set, while `∅` is
countable and admits an injection into `ℕ+`. Mathlib's canonical owners
`Set.countable_iff_exists_surjective` and `Set.countable_iff_exists_injective` provide the
nonempty surjection and the injection characterizations respectively (over `ℕ`, transferred to
`ℕ+` by `Equiv.pnatEquivNat`).
-/

@[expose] public section

open Set

/-- Remark 21.4.4 (1): a set `S` is countable if and only if either some function `ℕ+ → α` is
surjective onto `S`, or `S` is empty. -/
theorem countable_iff_exists_surjOn_or_empty {α : Type u} [Nonempty α] (S : Set α) :
    S.Countable ↔ (∃ g : ℕ+ → α, SurjOn g Set.univ S) ∨ S = ∅ :=
  sorry

/-- Remark 21.4.4 (2): a set `S` is countable if and only if there is an injective function
`S → ℕ+`. -/
theorem countable_iff_exists_injective_pnat {α : Type u} (S : Set α) :
    S.Countable ↔ ∃ h : S → ℕ+, Function.Injective h :=
  sorry

end
