/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yankun Wang
-/

module

public import Mathlib.Data.ZMod.Units
public import Mathlib.RingTheory.ZMod.UnitsCyclic

/-!
# The unit group `Z_n^*` and multiplicative inverses modulo `n`

The residue class `[a]_n` is a unit of `ZMod n` exactly when `gcd(a, n) = 1`, and each such
class `[a]_n` is realized as the unit `ZMod.unitOfCoprime a _` of `(ZMod n)ˣ`. The unit group
`(ZMod n)ˣ` is an abelian group, its identity is the class `[1]_n`, and if `[b]_n` is a
multiplicative inverse of `[a]_n` modulo `n`, then `[b]_n` is the inverse of `[a]_n` inside
`(ZMod n)ˣ`, realized as `ZMod.unitOfCoprime b _`.

The classification of cyclicity of `(ZMod n)ˣ` for positive `n` is recorded as
`ZMod.isCyclic_units_iff_of_pos`.
-/

@[expose] public section

namespace ZMod

/-- If `[b]_n` is a multiplicative inverse of `[a]_n` modulo `n`, then `b` is coprime to `n`. -/
theorem coprime_of_mul_eq_one {a b n : ℕ} (h : (a : ZMod n) * (b : ZMod n) = 1) :
    Nat.Coprime b n := by
  have hc : Nat.Coprime (a * b) n := by
    refine (isUnit_iff_coprime (a * b) n).mp ?_
    push_cast
    exact h ▸ isUnit_one
  exact hc.coprime_dvd_left (dvd_mul_left b a)

/-- For a positive integer `n`, the unit group `(ZMod n)ˣ` is cyclic if and only if
`n = 1`, `n = 2`, `n = 4`, `n = p ^ e`, or `n = 2 * p ^ e`, where `p` is an odd prime and `e`
is a positive integer. -/
theorem isCyclic_units_iff_of_pos (n : ℕ) (hn : 0 < n) :
    IsCyclic (ZMod n)ˣ ↔
      n = 1 ∨ n = 2 ∨ n = 4 ∨
        ∃ (p e : ℕ), p.Prime ∧ Odd p ∧ 0 < e ∧ (n = p ^ e ∨ n = 2 * p ^ e) :=
  sorry

end ZMod
