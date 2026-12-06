/-
Authors: Yankun Wang
-/

module

public import Mathlib.Data.ZMod.Basic
public import Mathlib.Algebra.Group.Even
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch2.Notation_2_8_1_MthPowers
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch2.Proposition_2_8_1

/-!
# Exercise 2.10.6 (Shoup, Exercise 2.38): the non-squares in `Z_n^*` are not closed under products

Source: let `n := pq`, where `p` and `q` are distinct, odd primes. Show that there exist
`α, β ∈ Z_n^*` such that `α ∉ (Z_n^*)^2`, `β ∉ (Z_n^*)^2`, and `α * β ∉ (Z_n^*)^2`.

Translation dictionary: the residue ring `Z_n` is `ZMod n` and its unit group `Z_n^*` is
`(ZMod n)ˣ`; the source's set of squares `(Z_n^*)^2 := { β^2 : β ∈ Z_n^* }` is the §2.8.1 project
owner `ZMod.Units.mthPowers n 2`, the range of the squaring endomorphism `β ↦ β^2` of `(ZMod n)ˣ`.
Thus `α ∉ (Z_n^*)^2` is the membership negation `α ∉ ZMod.Units.mthPowers n 2`, and the source's
modulus `n := pq` becomes the concrete modulus `p * q` in `(ZMod (p * q))ˣ`.

The point of the exercise is that, unlike the squares `(Z_n^*)^2` (which form a subgroup), the
complement of the squares in `Z_n^*` is *not* closed under multiplication: some product of two
non-squares is again a non-square. This is exactly the failure of the squaring map to be
surjective on `Z_n^*` together with a witness pair whose product is again a non-square, so the
non-squares do not form a subgroup of `Z_n^*`.

The reusable core (non-surjectivity of squaring on `(ZMod (p * q))ˣ` and the product-of-two-
non-squares existence) is captured by the labeled entries below, each stated under the short
`ZMod.Units` owner: the source-facing existence theorem and its directed clauses.

Statements only; every proof body is `:= sorry`.
-/

public section

namespace ZMod.Units

/-- Exercise 2.10.6 (1): for distinct odd primes `p` and `q`, there are units
`α, β ∈ Z_{pq}^*` whose classes are not squares, `α ∉ (Z_{pq}^*)^2` and `β ∉ (Z_{pq}^*)^2`, and
whose product is again not a square, `α * β ∉ (Z_{pq}^*)^2`. This is the source's main claim: the
set of non-squares in `Z_{pq}^*` is not closed under multiplication, so the non-squares do not form
a subgroup and the squaring map on `Z_{pq}^*` is not surjective. -/
theorem exists_nonsq_mul_nonsq_notMem_sq {p q : ℕ} (hp : p.Prime) (hq : q.Prime) (hpq : p ≠ q)
    (hpo : Odd p) (hqo : Odd q) :
    ∃ α β : (ZMod (p * q))ˣ,
      α ∉ ZMod.Units.mthPowers (p * q) 2 ∧
      β ∉ ZMod.Units.mthPowers (p * q) 2 ∧
      α * β ∉ ZMod.Units.mthPowers (p * q) 2 :=
  sorry

/-- Exercise 2.10.6 (2), the first clause isolated: for distinct odd primes `p` and `q`, the unit
group `Z_{pq}^*` contains a unit that is not a square, i.e. `∃ α ∈ Z_{pq}^*, α ∉ (Z_{pq}^*)^2`.
This is the failure of the squaring map on `Z_{pq}^*` to be surjective, in existential form. -/
theorem exists_nonsq_notMem_sq {p q : ℕ} (hp : p.Prime) (hq : q.Prime) (hpq : p ≠ q)
    (hpo : Odd p) (hqo : Odd q) :
    ∃ α : (ZMod (p * q))ˣ, α ∉ ZMod.Units.mthPowers (p * q) 2 :=
  sorry

/-- Exercise 2.10.6 (3), the complement is not multiplicatively closed: for distinct odd primes `p`
and `q`, it is not the case that the product of any two non-squares of `Z_{pq}^*` is again a square,
`¬ ∀ α β : Z_{pq}^*, α ∉ (Z_{pq}^*)^2 → β ∉ (Z_{pq}^*)^2 → α * β ∈ (Z_{pq}^*)^2`. This is the
source's point that the complement of the squares `(Z_{pq}^*)^2` fails to be closed under
multiplication, so the non-squares do not form a subgroup. -/
theorem nonSquares_not_mulClosed {p q : ℕ} (hp : p.Prime) (hq : q.Prime) (hpq : p ≠ q)
    (hpo : Odd p) (hqo : Odd q) :
    ¬ ∀ α β : (ZMod (p * q))ˣ,
      α ∉ ZMod.Units.mthPowers (p * q) 2 → β ∉ ZMod.Units.mthPowers (p * q) 2 →
        α * β ∈ ZMod.Units.mthPowers (p * q) 2 :=
  sorry

/-- Exercise 2.10.6 (4), the squaring-map form: for distinct odd primes `p` and `q`, the squaring
endomorphism `α ↦ α ^ 2` of `Z_{pq}^*` is not surjective. This is the reusable reformulation of the
source's existence claim, exposing the failure of surjectivity directly rather than through
membership in `(Z_{pq}^*)^2`. -/
theorem not_surjective_sq {p q : ℕ} (hp : p.Prime) (hq : q.Prime) (hpq : p ≠ q)
    (hpo : Odd p) (hqo : Odd q) :
    ¬ Function.Surjective (fun α : (ZMod (p * q))ˣ ↦ α ^ 2) :=
  sorry

/-- Exercise 2.10.6 (5), the residue-class reading of the first clause: for distinct odd primes `p`
and `q`, the unit group `Z_{pq}^*` has a unit whose class is not a quadratic residue modulo `pq`,
`∃ u ∈ Z_{pq}^*, ∀ a : ℤ, (u : ZMod (p * q)) = (a : ZMod (p * q)) →
¬ ZMod.QuadraticResidue (p * q) a`.
This recovers the source's `α ∉ (Z_{pq}^*)^2` phrasing through the §2.8 quadratic-residue predicate
`ZMod.QuadraticResidue` and the bridge `ZMod.QuadraticResidue.iff_mem_mthPowers`. -/
theorem exists_unit_forall_not_quadraticResidue {p q : ℕ} (hp : p.Prime) (hq : q.Prime)
    (hpq : p ≠ q) (hpo : Odd p) (hqo : Odd q) :
    ∃ u : (ZMod (p * q))ˣ,
      u ∉ ZMod.Units.mthPowers (p * q) 2 ∧
      ∀ a : ℤ, (u : ZMod (p * q)) = (a : ZMod (p * q)) →
        ¬ ZMod.QuadraticResidue (p * q) a :=
  sorry

end ZMod.Units

end
