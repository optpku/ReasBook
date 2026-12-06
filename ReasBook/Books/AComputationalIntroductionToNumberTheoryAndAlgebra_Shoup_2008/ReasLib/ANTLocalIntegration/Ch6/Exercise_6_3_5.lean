/-
Authors: Yankun Wang
-/

module

public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch6.Notation_6_3_2

/-!
# Exercise 6.3.5: integer multiples of congruent elements are congruent

Shoup, Exercise 6.19 (labelled Exercise 6.3.5 here), §6.3 *Cosets and quotient groups*. Let `H`
be a subgroup of an abelian group `G`, written additively, and let `a, b ∈ G` with
`a ≡ b (mod H)`, i.e. `a - b ∈ H`. Then `k • a ≡ k • b (mod H)` for every integer `k`.

The congruence is the item-owned additive owner `Ch6.AddCongruentMod` from Notation 6.3.2, and
`k • a` is the canonical `ℤ`-scalar action (`zsmul`). The main labeled entry is the source's
implication for abelian `G`; the companion `addCongruentMod_zsmul` states the same stability over
the same class `[AddCommGroup G]`, where it is the direct consequence `k • (a - b) ∈ H` of
closure of `H` under integer multiples.
-/

public section

universe u

namespace Ch6

/-- Exercise 6.3.5: if `G` is an abelian additive group, `H : AddSubgroup G`, `a, b ∈ G` satisfy
`a ≡ b (mod H)` (that is, `a - b ∈ H`), then `k • a ≡ k • b (mod H)` for every `k : ℤ`. This is
Shoup's Exercise 6.19, using `k • a` for the integer multiple `ka`. -/
theorem exercise_6_3_5 {G : Type u} [AddCommGroup G] (H : AddSubgroup G) {a b : G}
    (h : AddCongruentMod H a b) (k : ℤ) : AddCongruentMod H (k • a) (k • b) :=
  sorry

/-- Reusable form of the congruence stability: over an abelian additive group, `a ≡ b (mod H)` implies
`k • a ≡ k • b (mod H)` for every `k : ℤ`, since `k • a - k • b = k • (a - b)` lies in the subgroup
`H` by `zsmul_mem`. -/
theorem addCongruentMod_zsmul {G : Type u} [AddCommGroup G] (H : AddSubgroup G) {a b : G}
    (h : AddCongruentMod H a b) (k : ℤ) : AddCongruentMod H (k • a) (k • b) :=
  sorry

end Ch6

end

-- Canonical mathlib and item-owned owners reused by Exercise 6.3.5: the subgroup membership law
-- `zsmul_mem`, the `zsmul_sub` for integer scalar multiplication, the congruence owner `Ch6.AddCongruentMod` with its
-- defining property, and the labeled source-facing entry with its reusable companion.
#check @zsmul_mem
#check @zsmul_sub
#check @Ch6.AddCongruentMod
#check @Ch6.addCongruentMod_iff
#check @Ch6.exercise_6_3_5
#check @Ch6.addCongruentMod_zsmul
