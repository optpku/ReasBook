/-
Authors: Yankun Wang
-/

module

public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.ReasLib.NumberTheory.ZMod.Additive

/-!
# Example 6.1.8: the residue classes `Z_n` under addition form an abelian group

Shoup, Example 6.8 (§6.1): for every nonnegative modulus `n`, the set `Z_n` of residue classes
modulo `n` under addition forms an abelian group, where `[0]_n` is the identity and `[-a]_n` is the
inverse of `[a]_n`.

Translation dictionary used below:
* the source's `Z_n` is mathlib's `ZMod n`, and the residue class `[a]_n` is the integer cast
  `(a : ZMod n)`;
* the operation `+`, the identity `0`, and the inverse `-[a]_n` are the additive structure of
  mathlib's canonical instance `ZMod.commRing n` (whose additive part is an `AddCommGroup`);
* equality of residue classes is captured by `ZMod.intCast_eq_intCast_iff`, i.e.
  `(a : ZMod c) = (b : ZMod c) ↔ a ≡ b [ZMOD c]`.

The abelian-group clause is recorded as an instance check against the canonical mathlib owner; the
identity and inverse clauses are recorded as checks of the shared statements in
`ReasLib.NumberTheory.ZMod.Additive`. No new carrier, structure, or instance is introduced.
-/

public section

/-- Example 6.1.8: for every modulus `n`, the residue classes `Z_n = ZMod n` under addition form an
abelian group, via mathlib's canonical instance `ZMod.commRing n`. -/
example (n : ℕ) : AddCommGroup (ZMod n) := inferInstance

/-
Example 6.1.8: the residue class `[0]_n` is the additive identity on the left, i.e.
`0 + [a]_n = [a]_n` for every `a : ℤ`.
-/
#check (ZMod.intCast_zero_add :
  ∀ (n : ℕ) (a : ℤ), (0 : ZMod n) + (a : ZMod n) = (a : ZMod n))

/-
Example 6.1.8: the residue class `[0]_n` is the additive identity on the right, i.e.
`[a]_n + 0 = [a]_n` for every `a : ℤ`.
-/
#check (ZMod.intCast_add_zero :
  ∀ (n : ℕ) (a : ℤ), (a : ZMod n) + (0 : ZMod n) = (a : ZMod n))

/-
Example 6.1.8: the residue class `[-a]_n` is the additive inverse of `[a]_n`, i.e.
`-[a]_n + [a]_n = [0]_n` for every `a : ℤ`.
-/
#check (ZMod.intCast_neg_add :
  ∀ (n : ℕ) (a : ℤ), -((a : ZMod n)) + (a : ZMod n) = (0 : ZMod n))

end
