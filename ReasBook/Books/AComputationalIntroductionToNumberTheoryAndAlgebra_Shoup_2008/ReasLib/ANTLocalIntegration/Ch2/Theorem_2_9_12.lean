/-
Authors: Yankun Wang
-/

module

public import Mathlib.Data.ZMod.Basic
public import Mathlib.Algebra.Group.Even
public import Mathlib.Algebra.Group.Subgroup.Even
public import Mathlib.GroupTheory.Index
public import Mathlib.RingTheory.ZMod.UnitsCyclic
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch2.Notation_2_8_1_MthPowers
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch2.Theorem_2_9_13

/-!
# Theorem 2.9.12: the product of two non-squares in `Z*_{p^e}` is a square

Source (Shoup, printed as Theorem 2.29, §2.8.2 "Quadratic residues modulo `p^e`"): let `p` be an
odd prime, `e` a positive integer, and `α, β ∈ Z*_{p^e}`. If `α ∉ (Z*_{p^e})²` and
`β ∉ (Z*_{p^e})²`, then `αβ ∈ (Z*_{p^e})²`.

The unit group `Z*_{p^e} = (ZMod (p ^ e))ˣ` is cyclic of even order for an odd prime `p` and a
positive exponent `e` (`ZMod.isCyclic_units_of_prime_pow`, `ZMod.card_units_eq_totient`), so its
subgroup of squares `(Z*_{p^e})²` has index `2`: the non-squares form the nontrivial coset, and the
product of two of them is a square. This is the abstract index-`2` subgroup mechanism
(`Subgroup.mul_mem_iff_of_index_two`) instantiated at the square subgroup
`Subgroup.square (ZMod (p ^ e))ˣ`.

Translation dictionary used below: the residue ring `Z_{p^e}` is `ZMod (p ^ e)` and its unit group
`Z*_{p^e}` is `(ZMod (p ^ e))ˣ`; the source's `α ∈ (Z*_{p^e})²` is the predicate `IsSquare α` on the
unit group, whose project owner `(Z*_n)^m` is `ZMod.Units.mthPowers` (bridged at `m = 2` by
`ZMod.mem_mthPowers_two_iff_isSquare`). Primality is carried as the canonical instance
`[Fact p.Prime]`; the oddness `Odd p` and positivity `0 < e` are explicit source hypotheses. Both
are mathematically necessary: `Odd p` fails at `p = 2, e ≥ 3` where `(ZMod 8)ˣ ≅ C₂ × C₂` has
square subgroup of index `4`, and `e` is required to be positive in the source.

The trailing sentence of the source passage ("an integer is a quadratic residue modulo `p^e` if and
only if it is a quadratic residue modulo `p`") is the statement of the following theorem
(Shoup Theorem 2.30) and is deliberately not encoded here.
-/

public section

namespace ZMod

/-- Theorem 2.9.12: let `p` be an odd prime and `e` a positive integer. If the units
`α, β ∈ Z*_{p^e} = (ZMod (p ^ e))ˣ` are both non-squares of the unit group, then their product
`α * β` is a square. Equivalently, the product of two elements of the non-square coset
`Z*_{p^e} \ (Z*_{p^e})²` lies in the square subgroup `(Z*_{p^e})²`. -/
theorem isSquare_mul_of_not_isSquare_prime_pow (p e : ℕ) [Fact p.Prime] (hpodd : Odd p) (he : 0 < e)
    {α β : (ZMod (p ^ e))ˣ} (hα : ¬ IsSquare α) (hβ : ¬ IsSquare β) : IsSquare (α * β) :=
  sorry

/-- Bridge recovering the source's set notation: for an odd prime `p` and a positive integer `e`,
if the units `α, β ∈ (ZMod (p ^ e))ˣ` both lie outside the set of squares
`(Z*_{p^e})² = ZMod.Units.mthPowers (p ^ e) 2`, then their product lies in that set. This is the
literal `α, β ∉ (Z*_{p^e})² ⟹ αβ ∈ (Z*_{p^e})²` phrasing of Theorem 2.9.12. -/
theorem isSquare_mul_of_not_isSquare_mem_mthPowers (p e : ℕ) [Fact p.Prime] (hpodd : Odd p)
    (he : 0 < e) {α β : (ZMod (p ^ e))ˣ} (hα : α ∉ ZMod.Units.mthPowers (p ^ e) 2)
    (hβ : β ∉ ZMod.Units.mthPowers (p ^ e) 2) :
    α * β ∈ ZMod.Units.mthPowers (p ^ e) 2 :=
  sorry

/-- The index-`2` prefix condition behind Theorem 2.9.12: for an odd prime `p` and a positive
integer `e`, the subgroup of squares `(Z*_{p^e})² = Subgroup.square (ZMod (p ^ e))ˣ` of the unit
group `Z*_{p^e}` has index `2`. This is what makes the non-squares a single coset, so that the
product of two non-squares is a square via `Subgroup.mul_mem_of_not_mem_of_index_two`. -/
theorem index_square_units_prime_pow (p e : ℕ) [Fact p.Prime] (hpodd : Odd p) (he : 0 < e) :
    (Subgroup.square (ZMod (p ^ e))ˣ).index = 2 :=
  sorry

end ZMod

namespace Subgroup

/-- Reusable abstract owner of the index-`2` coset mechanism: in a group `G`, if a subgroup `H` has
index `2`, then the product of two elements of the nontrivial coset `G \ H` lies in `H`. This is the
`False ↔ False` specialization of `Subgroup.mul_mem_iff_of_index_two`, and it yields Theorem 2.9.12
at `H = Subgroup.square (ZMod (p ^ e))ˣ`. -/
theorem mul_mem_of_not_mem_of_index_two {G : Type u} [Group G] {H : Subgroup G}
    (h : H.index = 2) {a b : G} (ha : a ∉ H) (hb : b ∉ H) : a * b ∈ H :=
  sorry

end Subgroup

end

-- Canonical anchors for this item: pure reuse, not new declarations.
#check @Subgroup.mul_mem_iff_of_index_two
#check @Subgroup.mem_square
#check @Subgroup.square
#check @IsSquare.mul
#check @ZMod.isCyclic_units_of_prime_pow
#check @ZMod.card_units_eq_totient

#check @ZMod.QuadraticResidue.primePow_iff_iff
