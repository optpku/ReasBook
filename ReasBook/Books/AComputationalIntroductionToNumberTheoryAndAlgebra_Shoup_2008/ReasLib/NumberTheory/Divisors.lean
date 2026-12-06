/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yankun Wang
-/

module

public import Mathlib.Data.Finset.NatDivisors
public import Mathlib.NumberTheory.ArithmeticFunction.Misc

/-!
# The divisor-product correspondence

For a natural number `n`, its positive divisors form the `Finset` `n.divisors`. When `m` and `n`
are coprime, every divisor of the product `m * n` factors uniquely as a product of a divisor of `m`
and a divisor of `n`. Consequently the multiplication map `(d₁, d₂) ↦ d₁ * d₂` is a bijection from
the pointwise product `m.divisors ×ˢ n.divisors` onto `(m * n).divisors`, and it bundles into an
equivalence `(m.divisors ×ˢ n.divisors) ≃ (m * n).divisors`.

Coprimality is what makes the map injective: `m.Coprime n` is the hypothesis of the bijectivity,
the bundled equivalence, and its value and inverse rules.
-/

open Nat Finset

@[expose] public section

namespace Nat.Coprime

/-- The product of a positive divisor of `m` and a positive divisor of `n` is a positive divisor of
`m * n`. -/
theorem mulMap_mem_divisors {m n : ℕ} (p : ↥(m.divisors ×ˢ n.divisors)) :
    (p.val.1 : ℕ) * (p.val.2 : ℕ) ∈ (m * n).divisors := by
  have hp := p.2
  rw [Finset.mem_product] at hp
  obtain ⟨hp1, hp2⟩ := hp
  rw [Nat.mem_divisors] at hp1 hp2 ⊢
  obtain ⟨hd1, hm0⟩ := hp1
  obtain ⟨hd2, hn0⟩ := hp2
  exact ⟨Nat.mul_dvd_mul hd1 hd2, Nat.mul_ne_zero hm0 hn0⟩

/-- The divisor-product map `(d₁, d₂) ↦ d₁ * d₂`, sending a pair of a positive divisor `d₁` of `m`
and a positive divisor `d₂` of `n` to their product, regarded as a positive divisor of `m * n`. -/
def divisorsMulMap (m n : ℕ) :
    ↥(m.divisors ×ˢ n.divisors) → (m * n).divisors :=
  fun p ↦ ⟨(p.val.1 : ℕ) * (p.val.2 : ℕ), mulMap_mem_divisors p⟩

/-- For coprime `m` and `n`, the divisor-product map `(d₁, d₂) ↦ d₁ * d₂` is a bijection from the
product of the divisor sets of `m` and `n` onto the divisor set of `m * n`: every divisor of
`m * n` is the product of a unique such pair. -/
theorem divisorsMulMap_bijective {m n : ℕ} (hmn : m.Coprime n) :
    Function.Bijective (divisorsMulMap m n) := by
  refine ⟨?_, ?_⟩
  · intro p q hpq
    have hval : (p.val.1 : ℕ) * (p.val.2 : ℕ) = (q.val.1 : ℕ) * (q.val.2 : ℕ) := by
      simpa [divisorsMulMap] using congrArg Subtype.val hpq
    exact Subtype.ext (hmn.mul_injOn_divisors p.2 q.2 hval)
  · intro d
    have hd : (d : ℕ) ∈ (m.divisors ×ˢ n.divisors).attach.map
        ⟨fun p => (p.val.1 : ℕ) * (p.val.2 : ℕ),
          fun i j hxy => Subtype.ext <| hmn.mul_injOn_divisors i.prop j.prop hxy⟩ := by
      rw [← hmn.divisors_mul]; exact d.2
    rw [Finset.mem_map] at hd
    obtain ⟨p, _, hp⟩ := hd
    exact ⟨p, Subtype.ext (by simpa [divisorsMulMap] using hp)⟩

/-- For coprime `m` and `n`, the divisor-product map `(d₁, d₂) ↦ d₁ * d₂` is a one-to-one
correspondence between the pairs of positive divisors of `m` and `n` and the positive divisors of
`m * n`. -/
noncomputable def divisorsMulEquiv {m n : ℕ} (hmn : m.Coprime n) :
    ↥(m.divisors ×ˢ n.divisors) ≃ (m * n).divisors :=
  Equiv.ofBijective (divisorsMulMap m n) (divisorsMulMap_bijective hmn)

/-- The bundled correspondence sends a divisor pair `(d₁, d₂)` to the product `d₁ * d₂`. -/
theorem divisorsMulEquiv_apply {m n : ℕ} (hmn : m.Coprime n)
    (p : ↥(m.divisors ×ˢ n.divisors)) :
    (divisorsMulEquiv hmn p : ℕ) = (p.val.1 : ℕ) * (p.val.2 : ℕ) := sorry

/-- The inverse of the bundled correspondence recovers a divisor of `m * n` as the product of the
two components of its preimage pair. -/
theorem divisorsMulEquiv_symm_apply_prod {m n : ℕ} (hmn : m.Coprime n)
    (d : (m * n).divisors) :
    ((divisorsMulEquiv hmn).symm d).val.1 * ((divisorsMulEquiv hmn).symm d).val.2 = (d : ℕ) :=
  sorry

/-- For coprime `m` and `n`, a natural number `k` is a divisor of `m * n` exactly when it is the
image under the bundled correspondence of a unique pair of positive divisors of `m` and `n`. -/
theorem mem_divisorsMulEquiv_iff {m n : ℕ} (hmn : m.Coprime n) {k : ℕ} :
    k ∈ (m * n).divisors ↔
      ∃! p : ↥(m.divisors ×ˢ n.divisors), (divisorsMulEquiv hmn p : ℕ) = k := sorry

end Nat.Coprime

end
