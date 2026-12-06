/-
Authors: Yankun Wang
-/

module

public import Mathlib.Data.ZMod.Basic
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.ReasLib.NumberTheory.ZMod.CanonicalRep

/-!
# Definition 10.4.2 (source §10.4): the canonical representative `rep(α)`

Source (Shoup, §10.4): for `α ∈ ZMod n`, `rep(α)` denotes the canonical representative of `α`,
that is, the unique integer `a` such that `(a : ZMod n) = α` and `0 ≤ a < n`.

The canonical owner is mathlib's `ZMod.val : ZMod n → ℕ`, the least nonnegative
representative. Since `ZMod.val` is valued in `ℕ`, the source's nonnegativity condition `0 ≤ a`
is automatic, and the integer `a` is read through the natural number `a` itself. The
characteristic property — a natural number is the representative exactly when it lies in the
range `[0, n)` and maps back to `α` — is recorded in `ReasLib.NumberTheory.ZMod.CanonicalRep`
as `ZMod.val_eq_iff` and checked below.
-/

public section

-- Canonical API underlying the representative `rep(α)`.
#check @ZMod.val

/-
Definition 10.4.2: for `α : ZMod n` with `n ≠ 0`, a natural number `a` is the canonical
representative `rep(α)` — that is, `ZMod.val α` — if and only if `a < n` and `(a : ZMod n) = α`.
This simultaneously expresses existence (`ZMod.natCast_zmod_val`, `ZMod.val_lt`) and uniqueness
(`ZMod.val_injective`) of the representative.
-/
#check (ZMod.val_eq_iff : ∀ {n : ℕ} [NeZero n] (α : ZMod n) (a : ℕ),
  a = α.val ↔ a < n ∧ (a : ZMod n) = α)

end
