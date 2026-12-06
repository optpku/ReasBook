/-
Authors: Yankun Wang
-/

module

public import Mathlib.Algebra.MvPolynomial.Eval
public import Mathlib.RingTheory.Ideal.Quotient.Basic
public import Mathlib.RingTheory.Ideal.Maximal
public import Mathlib.RingTheory.Ideal.Maps
public import Mathlib.RingTheory.Ideal.Span

/-!
# Exercise 7.5.20: evaluating `E = F[X, Y]/(f)` at points of `V(f)`, and the ideal `M_P`

Shoup, §7.3 "Ideals and quotient rings" (source prose prints this as EXERCISE 7.44):

> Let `F` be a field, let `f ∈ F[X, Y]`, and let `E := F[X, Y]/(f)`. Define
> `V(f) := {(x, y) ∈ F × F : f(x, y) = 0}`.
> (a) Every element `α` of `E` naturally defines a function from `V(f)` to `F`, as follows: if
> `α = [g]_f`, with `g ∈ F[X, Y]`, then for `P = (x, y) ∈ V(f)`, we define `α(P) := g(x, y)`. Show
> that this definition is unambiguous, that is, `g ≡ h (mod f)` implies `g(x, y) = h(x, y)`.
> (b) For `P = (x, y) ∈ V(f)`, define `M_P := {α ∈ E : α(P) = 0}`. Show that `M_P` is a maximal
> ideal of `E`, and that `M_P = μE + νE`, where `μ := [X − x]_f` and `ν := [Y − y]_f`.

Following the decision ladder, no new polynomial/quotient owner is introduced: `F[X, Y]` is
mathlib's `MvPolynomial (Fin 2) F`, the residue class `[·]_f` is
`Ideal.Quotient.mk (Ideal.span {f})`,
the class `[g]_f` of a polynomial `g` is `Ideal.Quotient.mk (Ideal.span {f}) g`, the evaluation
`g(x, y)` is `MvPolynomial.eval P g`, and `V(f)` is the set of `P : Fin 2 → F` with
`MvPolynomial.eval P f = 0`. The class of `X − x` is `[X 0 − C x]_f` and of `Y − y` is
`[X 1 − C y]_f`, and the ring-theoretic product `μE + νE` is the ideal sum of the pushforwards
`Ideal.map (Ideal.Quotient.mk (Ideal.span {f})) (Ideal.span {X 0 − C x})` and
`Ideal.map (Ideal.Quotient.mk (Ideal.span {f})) (Ideal.span {X 1 − C y})`; the membership `{α ∈ E :
α(P) = 0}` is expressed through the canonical induced algebra map `E → F` of clause (a).

Clause (a) is the well-definedness statement `exercise_7_5_20_eval_residue_eq`, together with the
canonical induced map `exercise_7_5_20_evalAt` and its defining computation rule
`exercise_7_5_20_evalAt_mk`. Clause (b) first names the source ideal `M_P = {α ∈ E : α(P) = 0}` as
`exercise_7_5_20_maximalIdeal`, then splits the claim into the membership characterization
`exercise_7_5_20_mem_maximalIdeal_iff`, the maximality
`exercise_7_5_20_maximalIdeal_isMaximal`, and the product description
`exercise_7_5_20_maximalIdeal_eq_product`. All theorem bodies are `:= sorry`: this is the statement
stage.
-/

public section

universe u

namespace Ch7

variable {F : Type u} [Field F]

/-- The polynomial ring `F[X, Y]` of the source, mathlib's `MvPolynomial (Fin 2) F` with
`X = MvPolynomial.X 0` and `Y = MvPolynomial.X 1`. -/
abbrev PlanePoly (F : Type u) [Field F] : Type u := MvPolynomial (Fin 2) F

/-- The point set `V(f) := {(x, y) ∈ F × F : f(x, y) = 0}` of the source, as a predicate on
`P : Fin 2 → F` (with `P 0 = x` and `P 1 = y`) reading `MvPolynomial.eval P f = 0`. -/
def PlaneCurveZeros (f : PlanePoly F) : Set (Fin 2 → F) := {P | MvPolynomial.eval P f = 0}

/-- The residue class map `[·]_f : F[X, Y] → E` of the source, mathlib's
`Ideal.Quotient.mk (Ideal.span {f})`. -/
noncomputable def residueMap (f : PlanePoly F) : PlanePoly F →+* (PlanePoly F ⧸ Ideal.span {f}) :=
  Ideal.Quotient.mk _

/-- Exercise 7.5.20 (a) (unambiguous evaluation). If `g ≡ h (mod f)`, i.e. `g - h ∈ (f)`, and `P`
lies on `V(f)`, then `g(x, y) = h(x, y)`: evaluating at a point of `V(f)` is well defined on residue
classes `[g]_f`. This is the source's "this definition is unambiguous". -/
theorem exercise_7_5_20_eval_residue_eq (f : PlanePoly F) (P : Fin 2 → F)
    (hP : P ∈ PlaneCurveZeros f) (g h : PlanePoly F) (hgh : g - h ∈ Ideal.span {f}) :
    MvPolynomial.eval P g = MvPolynomial.eval P h :=
  sorry

/-- Exercise 7.5.20 (a) (the induced function). Every element `α` of `E = F[X, Y]/(f)` defines a
function on `V(f)`: the canonical ring homomorphism `E → F` induced by evaluating representatives at
`P`. This produces the source's "every element `α` of `E` naturally defines a function from `V(f)`
to `F`", with `α(P)` computed by `exercise_7_5_20_evalAt_mk`. -/
noncomputable def exercise_7_5_20_evalAt (f : PlanePoly F) (P : Fin 2 → F)
    (hP : P ∈ PlaneCurveZeros f) : (PlanePoly F ⧸ Ideal.span {f}) →+* F :=
  Ideal.Quotient.lift (Ideal.span {f}) (MvPolynomial.eval P) fun g hg ↦
    have hf0 : MvPolynomial.eval P f = 0 := hP
    have hdvd : f ∣ g := Ideal.mem_span_singleton.1 hg
    have : MvPolynomial.eval P g = 0 := by
      obtain ⟨a, rfl⟩ := hdvd
      rw [map_mul, hf0, zero_mul]
    this

/-- Exercise 7.5.20 (a) (computation rule). The induced function `exercise_7_5_20_evalAt f P hP`
computes `α(P) = g(x, y)` on a residue class `α = [g]_f`, as in the source's definition
`α(P) := g(x, y)`. -/
theorem exercise_7_5_20_evalAt_mk (f : PlanePoly F) (P : Fin 2 → F)
    (hP : P ∈ PlaneCurveZeros f) (g : PlanePoly F) :
    exercise_7_5_20_evalAt f P hP (residueMap f g) = MvPolynomial.eval P g :=
  sorry

/-- Exercise 7.5.20 (b) (the ideal `M_P`). For `P = (x, y) ∈ V(f)`, the source's ideal
`M_P := {α ∈ E : α(P) = 0}` consists of the residue classes `[g]_f` whose representatives vanish at
`P`; as a submodule of `E` this is the kernel of the induced evaluation
`exercise_7_5_20_evalAt f P hP` produced by clause (a), so `M_P` is an explicit ideal of `E`. -/
noncomputable def exercise_7_5_20_maximalIdeal (f : PlanePoly F) (P : Fin 2 → F)
    (hP : P ∈ PlaneCurveZeros f) : Ideal (PlanePoly F ⧸ Ideal.span {f}) :=
  RingHom.ker (exercise_7_5_20_evalAt f P hP)

/-- Exercise 7.5.20 (b) (membership reading). For `P ∈ V(f)`, membership of `α` in the source ideal
`exercise_7_5_20_maximalIdeal f P hP = M_P` is exactly the vanishing condition `α(P) = 0` defining
`M_P := {α ∈ E : α(P) = 0}`. -/
theorem exercise_7_5_20_mem_maximalIdeal_iff (f : PlanePoly F) (P : Fin 2 → F)
    (hP : P ∈ PlaneCurveZeros f) (α : PlanePoly F ⧸ Ideal.span {f}) :
    α ∈ exercise_7_5_20_maximalIdeal f P hP ↔ exercise_7_5_20_evalAt f P hP α = 0 :=
  sorry

/-- Exercise 7.5.20 (b) (unfolding `M_P`). The source ideal `M_P` is the kernel of the induced
evaluation `exercise_7_5_20_evalAt f P hP`, i.e. `RingHom.ker` of the clause (a) map, so the
membership and maximality statements can be transported to `RingHom.ker` when needed. -/
theorem exercise_7_5_20_maximalIdeal_def (f : PlanePoly F) (P : Fin 2 → F)
    (hP : P ∈ PlaneCurveZeros f) :
    exercise_7_5_20_maximalIdeal f P hP = RingHom.ker (exercise_7_5_20_evalAt f P hP) :=
  sorry

/-- Exercise 7.5.20 (b) (the product `μE + νE`). The source's `M_P = μE + νE` is the ideal sum of
the pushforwards of `(X − x) = Ideal.span {X 0 − C x}` and `(Y − y) = Ideal.span {X 1 − C y}` along
the residue class map `[·]_f`, i.e. the submodule of `E` generated by the classes `μ := [X − x]_f`
and `ν := [Y − y]_f`. -/
noncomputable def exercise_7_5_20_productIdeal (f : PlanePoly F) (P : Fin 2 → F) :
    Ideal (PlanePoly F ⧸ Ideal.span {f}) :=
  Ideal.map (residueMap f) (Ideal.span {MvPolynomial.X 0 - MvPolynomial.C (P 0)}) ⊔
    Ideal.map (residueMap f) (Ideal.span {MvPolynomial.X 1 - MvPolynomial.C (P 1)})

/-- Exercise 7.5.20 (b) (maximality). For `P = (x, y) ∈ V(f)`, the ideal `M_P = {α ∈ E : α(P) = 0}`
is a maximal ideal of `E`, as stated in the source. -/
theorem exercise_7_5_20_maximalIdeal_isMaximal (f : PlanePoly F) (P : Fin 2 → F)
    (hP : P ∈ PlaneCurveZeros f) :
    Ideal.IsMaximal (exercise_7_5_20_maximalIdeal f P hP) :=
  sorry

/-- Exercise 7.5.20 (b) (the identification). For `P = (x, y) ∈ V(f)`, the source's identity
`M_P = μE + νE` holds: the kernel of the induced evaluation equals the ideal sum of the pushforwards
of `(X − x)` and `(Y − y)` along `[·]_f`. -/
theorem exercise_7_5_20_maximalIdeal_eq_product (f : PlanePoly F) (P : Fin 2 → F)
    (hP : P ∈ PlaneCurveZeros f) :
    exercise_7_5_20_maximalIdeal f P hP = exercise_7_5_20_productIdeal f P :=
  sorry

end Ch7

end

-- Canonical mathlib owners reused by Exercise 7.5.20: multivariate evaluation `MvPolynomial.eval`
-- at a point `P : Fin 2 → F`, the residue class map `Ideal.Quotient.mk`, the kernel/lift API for
-- quotient rings, the ideal pushforward `Ideal.map`, and maximality `Ideal.IsMaximal`.
#check @MvPolynomial.eval
#check @MvPolynomial.eval_X
#check @MvPolynomial.aeval
#check @Ideal.Quotient.mk
#check @Ideal.Quotient.lift
#check @Ideal.Quotient.eq_zero_iff_mem
#check @RingHom.ker
#check @Ideal.map
#check @Ideal.IsMaximal
#check @Ch7.PlanePoly
#check @Ch7.PlaneCurveZeros
#check @Ch7.exercise_7_5_20_eval_residue_eq
#check @Ch7.exercise_7_5_20_evalAt
#check @Ch7.exercise_7_5_20_evalAt_mk
#check @Ch7.exercise_7_5_20_maximalIdeal
#check @Ch7.exercise_7_5_20_mem_maximalIdeal_iff
#check @Ch7.exercise_7_5_20_maximalIdeal_def
#check @Ch7.exercise_7_5_20_productIdeal
#check @Ch7.exercise_7_5_20_maximalIdeal_isMaximal
#check @Ch7.exercise_7_5_20_maximalIdeal_eq_product
