/-
Authors: Yankun Wang
-/

module

public import Mathlib.Algebra.Ring.Subring.Basic

/-!
# Exercise 7.2.8: a short criterion for subrings

Shoup, §7.1.2: to show that a subset `S` of a ring `R` is a subring, it suffices to prove that
`-1_R ∈ S` and that `S` is closed under addition and under multiplication. Indeed, if
`-1_R ∈ S` and `S` is closed under multiplication, then `S` is closed under negation, since
`-a = a * (-1_R)`, and further `1_R = (-1_R) * (-1_R) ∈ S`.

The bundled owner is `Subring R`. The source hypotheses build a `Subsemiring R` with carrier `S`
whose proof fields are supplied by the companion lemmas below, and `Subsemiring.toSubring` turns it
into a bundled subring; the named `def` `subring` records that construction. Theorem bodies are
`:= sorry`: this is the statement stage.
-/

public section

universe u

namespace Ch7

namespace Exercise_7_2_8

/-- If `S` contains `-1_R` and is closed under multiplication, then `1_R ∈ S`, since
`1_R = (-1_R) * (-1_R)`. -/
theorem one_mem_of_neg_one_mem {R : Type u} [Ring R] {S : Set R} (hneg : (-1 : R) ∈ S)
    (hmul : ∀ a ∈ S, ∀ b ∈ S, a * b ∈ S) : (1 : R) ∈ S := sorry

/-- If `S` contains `-1_R` and is closed under multiplication, then `S` is closed under
negation, since `-a = a * (-1_R)` for `a ∈ S`. -/
theorem neg_mem_of_neg_one_mem {R : Type u} [Ring R] {S : Set R} (hneg : (-1 : R) ∈ S)
    (hmul : ∀ a ∈ S, ∀ b ∈ S, a * b ∈ S) {a : R} (ha : a ∈ S) : -a ∈ S := sorry

/-- If `S` contains `-1_R` and is closed under addition and multiplication, then `0_R ∈ S`,
since `0_R = (-1_R) + 1_R` and `1_R` is obtained from the preceding lemma. -/
theorem zero_mem_of_neg_one_mem {R : Type u} [Ring R] {S : Set R} (hneg : (-1 : R) ∈ S)
    (hadd : ∀ a ∈ S, ∀ b ∈ S, a + b ∈ S)
    (hmul : ∀ a ∈ S, ∀ b ∈ S, a * b ∈ S) : (0 : R) ∈ S := sorry

/-- The subring of `R` with carrier `S` built from the source hypotheses: `S` contains `-1_R`, so
it contains `0_R` and `1_R` and is closed under negation. The carrier is `S` itself and the
additive and multiplicative closure proofs are the source hypotheses. -/
def subring (R : Type u) [Ring R] (S : Set R) (hneg : (-1 : R) ∈ S)
    (hadd : ∀ a ∈ S, ∀ b ∈ S, a + b ∈ S)
    (hmul : ∀ a ∈ S, ∀ b ∈ S, a * b ∈ S) : Subring R :=
  let hzero : (0 : R) ∈ S := zero_mem_of_neg_one_mem hneg hadd hmul
  let hone : (1 : R) ∈ S := one_mem_of_neg_one_mem hneg hmul
  let s : Subsemiring R :=
    { carrier := S
      zero_mem' := hzero
      add_mem' := fun ha hb ↦ hadd _ ha _ hb
      one_mem' := hone
      mul_mem' := fun ha hb ↦ hmul _ ha _ hb }
  Subsemiring.toSubring s hneg

/-- The carrier of the constructed subring `subring` is the source subset `S`. -/
theorem coe_subringOf (R : Type u) [Ring R] (S : Set R) (hneg : (-1 : R) ∈ S)
    (hadd : ∀ a ∈ S, ∀ b ∈ S, a + b ∈ S)
    (hmul : ∀ a ∈ S, ∀ b ∈ S, a * b ∈ S) :
    (subring R S hneg hadd hmul : Set R) = S := sorry

/-- Membership in the constructed subring `subring` is membership in the source subset `S`. -/
theorem mem_subringOf_iff (R : Type u) [Ring R] (S : Set R) (hneg : (-1 : R) ∈ S)
    (hadd : ∀ a ∈ S, ∀ b ∈ S, a + b ∈ S)
    (hmul : ∀ a ∈ S, ∀ b ∈ S, a * b ∈ S) (x : R) :
    x ∈ subring R S hneg hadd hmul ↔ x ∈ S := sorry

end Exercise_7_2_8

open Exercise_7_2_8

/-- **Exercise 7.2.8**. A subset `S` of a ring `R` containing `-1_R` and closed under addition
and under multiplication is the carrier of a bundled subring of `R`. It suffices to check
`-1_R ∈ S` together with additivity and multiplicative closure of `S`. -/
theorem exercise_7_2_8_neg_one_subring (R : Type u) [Ring R] (S : Set R)
    (hneg : (-1 : R) ∈ S)
    (hadd : ∀ a ∈ S, ∀ b ∈ S, a + b ∈ S)
    (hmul : ∀ a ∈ S, ∀ b ∈ S, a * b ∈ S) :
    ∃ T : Subring R, (T : Set R) = S := sorry

end Ch7

end

-- Canonical mathlib owners used by the source argument, and the new declarations.
#check @Subsemiring.toSubring
#check @Subring.one_mem
#check @Subring.neg_mem
#check @Subring.zero_mem
#check @Ch7.exercise_7_2_8_neg_one_subring
#check @Ch7.Exercise_7_2_8.one_mem_of_neg_one_mem
#check @Ch7.Exercise_7_2_8.neg_mem_of_neg_one_mem
#check @Ch7.Exercise_7_2_8.subring
#check @Ch7.Exercise_7_2_8.coe_subringOf
#check @Ch7.Exercise_7_2_8.mem_subringOf_iff
