/-
Authors: Yankun Wang
-/

module

public import Mathlib.Algebra.Polynomial.Basic
public import Mathlib.RingTheory.Polynomial.UniqueFactorization
public import Mathlib.RingTheory.UniqueFactorizationDomain.FactorSet

open Polynomial

public section

/-- For a field `F` and `p g : F[X]`, `nu p g` is the multiplicity `ν_p g`, that is, the exponent
of the irreducible factor class of `p` in the unique factorization of `g` (and `0` if `p` is not
irreducible). It takes the value `⊤` (that is, `∞`) on the zero polynomial. -/
noncomputable def nu {F : Type u} [Field F] (p : Polynomial F) (g : Polynomial F) : WithTop ℕ :=
  open Classical in
  if g = 0 then ⊤
  else ((Associates.mk p).count (Associates.mk g).factors : WithTop ℕ)

/-- For nonzero `g`, the multiplicity `nu p g` is the factorization count of the associate class
of `p` in the associate class of `g`, independent of the chosen representatives. -/
theorem nu_eq_count {F : Type u} [Field F] (p : Polynomial F) (g : Polynomial F) (hg : g ≠ 0) :
    nu p g = @Associates.count (Polynomial F) _ (Classical.decEq _) (Classical.decPred _)
      (Associates.mk p) (Associates.mk g).factors := sorry

/-- The multiplicity `ν_p` of the zero polynomial is `∞`. -/
theorem nu_zero {F : Type u} [Field F] (p : Polynomial F) : nu p 0 = ⊤ := sorry

/-- For reducible `p`, the multiplicity `ν_p` vanishes identically. -/
theorem nu_of_reducible {F : Type u} [Field F] (p : Polynomial F) (hp : ¬ Irreducible p)
    (g : Polynomial F) (hg : g ≠ 0) : nu p g = 0 := sorry

/-- For nonzero `g` and irreducible `p`, count the monic representative of the
associate class of `p` in a factorization of `g`. -/
theorem nu_ne_zero {F : Type u} [Field F] (p : Polynomial F) (hp : Irreducible p)
    (g : Polynomial F) (hg : g ≠ 0) :
    ∃ (s : Multiset (Polynomial F)) (u : Polynomial F), IsUnit u ∧ (∀ q ∈ s, q.Monic) ∧
      (∀ q ∈ s, Irreducible q) ∧ u * s.prod = g ∧
      (@Multiset.countP (Polynomial F) (fun q ↦ q = p * C p.leadingCoeff⁻¹)
        (Classical.decPred (fun q ↦ q = p * C p.leadingCoeff⁻¹)) s : WithTop ℕ) = nu p g := sorry

/-- Additive form of the factorization count for nonzero polynomials: the exponent of an
irreducible factor class in a product is the sum of the exponents in the two factors. -/
theorem nu_mul_count {F : Type u} [Field F] (p g h : Polynomial F) (hp : Irreducible p)
    (hg : g ≠ 0) (hh : h ≠ 0) :
    @Associates.count (Polynomial F) _ (Classical.decEq _) (Classical.decPred _)
        (Associates.mk p) (Associates.mk (g * h)).factors =
      @Associates.count (Polynomial F) _ (Classical.decEq _) (Classical.decPred _)
          (Associates.mk p) (Associates.mk g).factors +
        @Associates.count (Polynomial F) _ (Classical.decEq _) (Classical.decPred _)
          (Associates.mk p) (Associates.mk h).factors := sorry

/-- For all polynomials `g, h` and all `p`, the multiplicity `ν_p` is additive,
`ν_p (g * h) = ν_p g + ν_p h` (source equation (16.1)), including the cases where `g` or `h` is
zero. Reducible `p` (including `p = 0`) contributes `0` to both sides. -/
theorem nu_mul {F : Type u} [Field F] (p g h : Polynomial F) :
    nu p (g * h) = nu p g + nu p h := sorry

end
