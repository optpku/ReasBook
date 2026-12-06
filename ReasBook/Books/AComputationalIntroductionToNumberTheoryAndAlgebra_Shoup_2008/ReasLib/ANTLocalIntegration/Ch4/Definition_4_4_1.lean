/-
Authors: Yankun Wang
-/

module

public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch4.Exercise_4_4_1
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch4.Exercise_4_4_3
public import Mathlib.Data.Matrix.Mul
public import Mathlib.Data.ZMod.Basic
public import Mathlib.Data.Int.ModEq

/-!
# Definition 4.4.1 (§4.4, source equation (4.3)): modular reduction commutes with matrix product

The source (Shoup §4.4) opens by announcing the *modular-computation* technique, a practical
application of the effective Chinese remainder theorem (source Theorem 4.6, formalized as
`Ch4.Theorem_4_3_2`), and illustrates it "by means of a specific example: integer matrix
multiplication". Two `m × m` matrices `A` and `B` with large integer entries `a_{rs}` and `b_{st}`
(`r, s, t = 1, …, m`) produce the product matrix `C := AB` with entries `c_{rt}` given by the
entry rule (4.1), `c_{rt} = ∑_{s = 1}^{m} a_{rs} b_{st}` (`Ch4.Exercise_4_4_1`).

The one mathematical step of the illustration that is not already owned elsewhere is (4.3): *for
every integer `n > 1`, and for all `r, t = 1, …, m`, the entry `c_{rt}` of the integer product is
congruent modulo `n` to the sum of the modular products*,

`c_{rt} ≡ ∑_{s = 1}^{m} a_{rs} b_{st} (mod n)`.

This is a thin bridge from the entry rule (4.1) to a congruence modulo `n`: it says that reducing
`C := AB` modulo `n` agrees with the entrywise entry rule, i.e. `c_{rt} ≡ (Ā · B̄)_{rt} (mod n)`.
It is the observation that lets the source compute `C` from its reductions `Ā`, `B̄` modulo `n`.

## Relation to the other owners of §4.4

This file records only the congruence (4.3); the surrounding mathematics of §4.4 lives elsewhere
and is deliberately not duplicated here:

* the entry rule (4.1) is owned by `Ch4.Exercise_4_4_1`;
* the balanced-representative uniqueness chain (4.4)–(4.6) is owned by `Ch4.Exercise_4_4_3`;
* the modulus design `n` a bit larger than `2 * M'` is owned by `Ch4.Example_4_4_1`;
* the small-prime family and modulus `n := ∏ᵢ nᵢ` (`Ch4.Assumption_4_4_2`) are reused when the
  congruence is instantiated at the technique's concrete modulus.

The passage itself introduces no new object to define (the matrices, their product `C := AB`, the
bound `M'` and the modulus `n` all already exist), so no new owner, package, or structure is
introduced; faithful to that, this file carries only the atomic congruence (4.3) plus the `ZMod`
bridge exposing the reduced-computation reading.

Statements only: every proof body is `:= sorry`.
-/

public section

namespace Matrix

/-- Definition 4.4.1 [(4.3)]: *reduction modulo `n` commutes with the integer matrix product.* For
every integer `n` and every `m × m` integer matrix `A` with entries `a_{rs}` and `B` with entries
`b_{st}`, the entry `c_{rt}` of `C := AB` is congruent modulo `n` to the sum of the modular
products, `c_{rt} ≡ ∑_{s = 1}^{m} a_{rs} b_{st} (mod n)`.

This is the source's equation (4.3), stated with the source's own objects and index ranges
(`r, t : Fin m` and the summation over the intermediate index `s : Fin m`). The modulus `n` is an
arbitrary explicit integer parameter; the source's concrete choice `n := ∏ᵢ nᵢ` is supplied later
by `Ch4.Assumption_4_4_2`. It is the direct modular companion of the entry rule (4.1) of
`Ch4.Exercise_4_4_1`. -/
theorem modEq_mul_apply {m : ℕ} {n : ℤ} (A B : Matrix (Fin m) (Fin m) ℤ) (r t : Fin m) :
    (A * B) r t ≡ ∑ s, A r s * B s t [ZMOD n] :=
  sorry

/-- Reduced-computation bridge: *the reduced product computes the reduced entry.*
Reducing the integer matrices `A` and `B` entrywise to `ZMod n` via the canonical reduction
`Int.castRingHom (ZMod n)` and multiplying there, the `(r, t)` entry of the reduced product equals
the reduction of the source's modular sum `∑_{s = 1}^{m} a_{rs} b_{st}`, matching the `(r, t)` entry
of the reduction of the integer product `C := AB`. This is the usable downstream surface for the
source's reduced computation: `Ā · B̄` reproduces `c̄_{rt}`, the reduction of `c_{rt}`.

The reduction map is the named canonical ring hom `Int.castRingHom (ZMod n)` applied through
`Matrix.map`, so no local instances or notation are required. -/
theorem cast_mul_apply {m : ℕ} (n : ℕ) (A B : Matrix (Fin m) (Fin m) ℤ) (r t : Fin m) :
    ((A * B).map (Int.castRingHom (ZMod n))) r t
      = ∑ s, (A.map (Int.castRingHom (ZMod n))) r s
              * (B.map (Int.castRingHom (ZMod n))) s t :=
  sorry

/-- Rewrite form of (4.3): the congruence (4.3) lets a later item replace the
product entry `(A * B) r t` by the modular sum `∑ s, A r s * B s t` inside any congruence modulo
`n`. This `_iff` companion is the directed rewrite surface over `Matrix.modEq_mul_apply`. -/
theorem modEq_mul_apply_iff {m : ℕ} {n z : ℤ} (A B : Matrix (Fin m) (Fin m) ℤ) (r t : Fin m) :
    (A * B) r t ≡ z [ZMOD n] ↔ (∑ s, A r s * B s t) ≡ z [ZMOD n] :=
  sorry

end Matrix

-- Canonical anchors for this item: the entry rule (4.1), the congruence (4.3) and its reduced
-- `ZMod` reading, the modular-arithmetic primitives, and the existing balanced-uniqueness owner.
#check @Matrix.mul_apply
#check @Matrix.map
#check @Int.ModEq
#check @Int.castRingHom
#check @ZMod
#check Matrix.eq_of_modEq_of_balanced

end
