/-
Authors: Yankun Wang
-/

module

public import Mathlib.Algebra.Polynomial.Eval.Defs
public import Mathlib.Algebra.Ring.Subring.Basic

/-!
# Theorem 7.4.3: evaluation of sums, products, and constants of polynomials

Shoup, §7.2.3 "Polynomial evaluation" (source Theorem 7.11): let `R` be a subring of a ring `E`.
Writing `R ⊆ E` for the inclusion, for all `g h ∈ R[X]` and `α ∈ E` the evaluation map
`·(α) : R[X] ⟶ E` is additive and multiplicative,

`s(α) = g(α) + h(α)` for `s := g + h` and `p(α) = g(α) * h(α)` for `p := g * h`,

and a constant polynomial `c ∈ R` satisfies `c(α) = c` for every `α ∈ E`.

The subring `R ⊆ E` is encoded by the ring hom `Subring.subtype R : R →+* E`, so that
`g(α)` is the canonical `Polynomial.eval₂ (Subring.subtype R) α g`. Additivity and the constant
clause are then the shipped mathlib facts `Polynomial.eval₂_add` and `Polynomial.eval₂_C`. For a
possibly noncommutative `E`, multiplicativity requires the coefficients of `g h` to commute with
`α`; under that explicit hypothesis the shipped owners are `Polynomial.eval₂_mul_noncomm` and the
bundled hom `Polynomial.eval₂RingHom' (Subring.subtype R) α`.

All theorem bodies are `:= sorry`: this is the statement stage.
-/

public section

universe u

namespace Ch7

/-- Theorem 7.4.3 (1). Let `R` be a subring of a ring `E`. For `g h ∈ R[X]` and `α ∈ E`, the
evaluation at `α` is additive: with `s := g + h` we have `s(α) = g(α) + h(α)`, i.e.
`Polynomial.eval₂ (Subring.subtype R) α (g + h) = Polynomial.eval₂ (Subring.subtype R) α g +
Polynomial.eval₂ (Subring.subtype R) α h`. -/
theorem theorem_7_4_3_eval_add {E : Type u} [Ring E] (R : Subring E) (g h : Polynomial R)
    (α : E) :
    (g + h).eval₂ (Subring.subtype R) α = g.eval₂ (Subring.subtype R) α + h.eval₂ (Subring.subtype R) α :=
  Polynomial.eval₂_add (Subring.subtype R) α

/-- Theorem 7.4.3 (2). Let `R` be a subring of a ring `E`. For `g h ∈ R[X]` and `α ∈ E` such
that every coefficient of `g h` commutes with `α` (in particular when all images of `R` in `E`
commute with `α`), the evaluation at `α` is multiplicative: with `p := g * h` we have
`p(α) = g(α) * h(α)`, i.e.
`Polynomial.eval₂ (Subring.subtype R) α (g * h) = Polynomial.eval₂ (Subring.subtype R) α g *
Polynomial.eval₂ (Subring.subtype R) α h`. -/
theorem theorem_7_4_3_eval_mul {E : Type u} [Ring E] (R : Subring E) (g h : Polynomial R)
    (α : E) (hα : ∀ c : R, Commute (Subring.subtype R c) α) :
    (g * h).eval₂ (Subring.subtype R) α = g.eval₂ (Subring.subtype R) α * h.eval₂ (Subring.subtype R) α :=
  Polynomial.eval₂_mul_noncomm (Subring.subtype R) α (fun k => hα (h.coeff k))

/-- Theorem 7.4.3 (3). Let `R` be a subring of a ring `E`. For the constant polynomial `c ∈ R[X]`
and every `α ∈ E`, we have `c(α) = c`: the evaluation map sends constants to their image under
the inclusion, `Polynomial.eval₂ (Subring.subtype R) α (Polynomial.C c) = Subring.subtype R c`.
Mathlib's `Subring.subtype` sends `c ↦ ↑c`, recovering the source's literal `c(α) = c`. -/
theorem theorem_7_4_3_eval_C {E : Type u} [Ring E] (R : Subring E) (c : R) (α : E) :
    (Polynomial.C c).eval₂ (Subring.subtype R) α = Subring.subtype R c :=
  Polynomial.eval₂_C (Subring.subtype R) α

/-- Theorem 7.4.3 (4). Let `R` be a subring of a ring `E` and `α ∈ E` such that the image of
`R` in `E` commutes with `α`. Then evaluation at `α` is a ring homomorphism
`Polynomial.eval₂RingHom' (Subring.subtype R) α hα : R[X] →+* E` whose restriction to constant
polynomials is the inclusion `Subring.subtype R : R →+* E`. Its `map_add`/`map_mul` are exactly
the additivity and multiplicativity clauses above. -/
theorem theorem_7_4_3_evalRingHom {E : Type u} [Ring E] (R : Subring E) (α : E)
    (hα : ∀ c : R, Commute (Subring.subtype R c) α) :
    (Polynomial.eval₂RingHom' (Subring.subtype R) α hα).comp
        (Polynomial.C : R →+* Polynomial R) = Subring.subtype R :=
  by
    apply RingHom.ext
    intro c
    change (Polynomial.C c).eval₂ (Subring.subtype R) α = Subring.subtype R c
    exact Polynomial.eval₂_C (Subring.subtype R) α

theorem theorem_7_4_3_eval_mul_commRing {E : Type u} [CommRing E] (R : Subring E)
    (g h : Polynomial R) (α : E) :
    (g * h).eval₂ (Subring.subtype R) α =
      g.eval₂ (Subring.subtype R) α * h.eval₂ (Subring.subtype R) α :=
  theorem_7_4_3_eval_mul R g h α (fun c ↦ mul_comm (Subring.subtype R c) α)

end Ch7

end

/- Main labeled entry for this item: Shoup Theorem 7.11 (§7.2.3 Polynomial evaluation), recorded
under the item label `Theorem 7.4.3`. For a subring `R ⊆ E`, the evaluation map
`·(α) : R[X] ⟶ E` is additive and multiplicative, and evaluates constants `c ∈ R` to `c`.
The source-facing clauses `Ch7.theorem_7_4_3_eval_add`, `Ch7.theorem_7_4_3_eval_mul`, and
`Ch7.theorem_7_4_3_eval_C` above reuse the shipped mathlib owners `Polynomial.eval₂`,
`Polynomial.eval₂_add`, `Polynomial.eval₂_C`, `Polynomial.eval₂_mul_noncomm`,
`Polynomial.eval₂RingHom'`, and `Subring.subtype`, checked below. -/
#check @Polynomial.eval₂
#check @Polynomial.eval₂_add
#check @Polynomial.eval₂_mul_noncomm
#check @Polynomial.eval₂_C
#check @Polynomial.eval₂RingHom'
#check @Subring.subtype
#check @Ch7.theorem_7_4_3_eval_add
#check @Ch7.theorem_7_4_3_eval_mul
#check @Ch7.theorem_7_4_3_eval_C
#check @Ch7.theorem_7_4_3_evalRingHom
