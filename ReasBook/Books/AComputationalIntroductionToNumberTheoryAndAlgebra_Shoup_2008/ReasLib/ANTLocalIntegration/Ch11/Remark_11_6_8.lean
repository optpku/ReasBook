/-
Authors: Yankun Wang
-/

module

public import Mathlib.GroupTheory.OrderOfElement
public import Mathlib.Algebra.Group.Subgroup.ZPowers.Basic

/-!
# Remark 11.6.8: "short" exponents in groups of prime order

Source (Shoup §11.3, remark following the exercises on the small-prime factor `Q_p(y)` of `p - 1`):
the small-prime attack that can recover a "short" Diffie–Hellman exponent in `Z_p^*` does not apply
when one works in a subgroup of `Z_p^*` of prime order, the recommended practice.

The remark asserts no quantitative theorem and no security claim; its computable content is the
structural reason for this: in a group of prime order `p`, an element has order dividing `p`, hence
order `1` or `p`, so every nonidentity element of the working subgroup has the full order `p` and
there is no proper-order residue class to exploit. This is stated for an arbitrary prime-order
subgroup `Subgroup.zpowers γ ⊆ G` with `orderOf γ = p`, with the ambient group general.

Statements only; every proof body is exactly `:= sorry`.
-/

@[expose] public section

namespace DiscreteLog

/-- Remark 11.6.8: if `p` is prime and `γ` generates a subgroup of order `p` (`orderOf γ = p`),
then every nonidentity element `δ` of that subgroup — the prime-order working group of the source —
has order exactly `p`, not a proper divisor. Consequently the "short" exponent vulnerabilities that
arise in the full group `Z_p^*` of composite order do not arise in this subgroup. -/
theorem remark_11_6_8_prime_order_subgroup_nontrivial {G : Type u} [Group G] (p : ℕ) (hp : p.Prime)
    (γ δ : G) (hγ : orderOf γ = p) (hδ : δ ∈ Subgroup.zpowers γ) (hne : δ ≠ 1) :
    orderOf δ = p :=
  sorry

end DiscreteLog

end
