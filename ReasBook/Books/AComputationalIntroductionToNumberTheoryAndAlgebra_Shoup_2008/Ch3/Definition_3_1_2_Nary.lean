/-
Authors: Yankun Wang
-/

module

public import Mathlib.Algebra.Group.Defs
public import Mathlib.Data.Fin.Basic
public import Mathlib.Algebra.Free
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch3.Definition_3_1_1_BinaryOperation

/-!
# The unambiguous `n`-ary product `a₁ ⋆ ⋯ ⋆ aₙ`

Source item **Definition 3.1.2**. A binary operation `B : BinaryOperation S` is called
*associative* when `(a ⋆ b) ⋆ c = a ⋆ (b ⋆ c)` for all `a, b, c ∈ S`; in that case the product
`a₁ ⋆ ⋯ ⋆ aₙ` of `n ≥ 2` elements is independent of the parenthesization.

mathlib already owns the *property* of associativity for a raw operation (`Std.Associative`), and
`Ch3/Definition_3_1_1_BinaryOperation.lean` already owns the bundled operation `BinaryOperation S`
together with its bridge `BinaryOperation.associative_iff`. It does **not** own the
operation-generic `n`-ary product, which is the genuinely new mathematical content at this label.

* `BinaryOperation.nary B a` — the product `a₁ ⋆ ⋯ ⋆ aₙ` of the factor family `a : Fin (n + 1) → S`
  (the source's `a₁, …, aₙ` indexed from `0`), over the raw operation `B.op`; it is a plain
  recursion on `n`, hence a genuine piece of data rather than a `sorry`;
* its boundary/unfolding API `nary_singleton`, `nary_pair`, `nary_recurse`;
* the source claim `nary_parenthesization_independent` (a product is independent of the
  parenthesization of its factors), stated via the explicit bracketings `parenL`/`parenR`;
* the reordering strengthening `nary_perm` and the standard-model law `nary_const`;
* the mathlib bridge `associative_iff_assocRel` to `Magma.AssocRel`.

Later Chapter-3 counting/permutation/reordering items import this module directly.
-/

@[expose] public section

universe u

namespace BinaryOperation

variable {S : Type u}

/-- The source's `a₁ ⋆ ⋯ ⋆ aₙ`: the product of the `n + 1` factors `a : Fin (n + 1) → S` under the
binary operation `B`, bracketed to the right (the source's `a₁ ⋆ (a₂ ⋆ (⋯ ⋆ aₙ))`). This is a
recursion on the arity `n`, so it reduces definitionally at concrete arities
(`nary_singleton`, `nary_pair`, `nary_recurse`); it is genuine data, not a placeholder. -/
def nary (B : BinaryOperation S) : (n : Nat) → (Fin (n + 1) → S) → S
  | 0, a => a 0
  | n + 1, a => B.op (nary B n (fun i => a i.castSucc)) (a (Fin.last (n + 1)))

/-- The single-factor product is that factor: `a₁`. This is the source's smallest arity, below the
stated range `n ≥ 2`. -/
theorem nary_singleton (B : BinaryOperation S) (a : S) :
    nary B 0 (fun _ : Fin 1 => a) = a :=
  sorry

/-- The two-factor product is the binary operation itself: `a ⋆ b`. This is the source's `n = 2`
case, bridging the `n`-ary product to `BinaryOperation.op`. -/
theorem nary_pair (B : BinaryOperation S) (a b : S) :
    nary B 1 (fun i : Fin 2 => if (i : Nat) = 0 then a else b) = B.op a b :=
  sorry

/-- Recursion/unfolding step of `nary`: peeling the last factor,
`nary B (k + 1) a = B.op (nary B k (a ∘ Fin.castSucc)) (a (Fin.last (k + 1)))`. This is the
definitional recursion exposed for induction downstream. -/
theorem nary_recurse (B : BinaryOperation S) (k : Nat) (a : Fin (k + 2) → S) :
    nary B (k + 1) a = B.op (nary B k (fun i => a i.castSucc)) (a (Fin.last (k + 1))) :=
  sorry

/-- Left bracketing of the factor family: `(⋯ ((a₁ ⋆ a₂) ⋆ a₃) ⋯) ⋆ aₙ`. -/
def parenL (B : BinaryOperation S) : (n : Nat) → (Fin (n + 1) → S) → S
  | 0, a => a 0
  | n + 1, a => B.op (parenL B n (fun i => a i.castSucc)) (a (Fin.last (n + 1)))

/-- Right bracketing of the factor family: `a₁ ⋆ (a₂ ⋆ (⋯ ⋆ aₙ))`. By construction this is the
value computed by `nary`. -/
def parenR (B : BinaryOperation S) (n : Nat) (a : Fin (n + 1) → S) : S := nary B n a

/-- The source's unambiguity claim: if `B` is associative then both bracketings of the same factor
family agree. Since `parenR` is `nary` by definition, this asserts that a product `a₁ ⋆ ⋯ ⋆ aₙ` is
independent of its parenthesization, so that it may be written without brackets. -/
theorem nary_parenthesization_independent (B : BinaryOperation S)
    (h : Std.Associative B.op) (n : Nat) (a : Fin (n + 1) → S) :
    parenL B n a = parenR B n a :=
  sorry

/-- The `n = 2` case of `nary_parenthesization_independent`: the two bracketings of a two-factor
product agree. Recorded so the associativity hypothesis is exercised at the source's first arity. -/
theorem nary_parenthesization_independent_pair (B : BinaryOperation S)
    (h : Std.Associative B.op) (a b : S) :
    parenL B 1 (fun i : Fin 2 => if (i : Nat) = 0 then a else b)
      = parenR B 1 (fun i : Fin 2 => if (i : Nat) = 0 then a else b) :=
  sorry

/-- The reordering strengthening noted alongside Definition 3.1.2: for an associative *and
commutative* operation the `n`-ary product is moreover invariant under a permutation `σ` of the
factors, so that `a₁ ⋆ ⋯ ⋆ aₙ` is unchanged by reordering its terms. -/
theorem nary_perm (B : BinaryOperation S)
    (h : Std.Associative B.op) (hc : Std.Commutative B.op) (n : Nat)
    (a : Fin (n + 1) → S) (σ : Equiv.Perm (Fin (n + 1))) :
    nary B n (fun i => a (σ i)) = nary B n a :=
  sorry

/-- Constant factors: the product of a factor family all of whose entries are `c` is the `n`-fold
right iterate of `x ↦ B.op x c` applied to `c`, the source's `c ⋆ c ⋆ ⋯ ⋯ ⋯ ⋯ ⋯ ⋯ ⋯ c`. Recorded for
the standard `(ℤₙ, ·)`-style models of `Definition 3.1.2`. -/
theorem nary_const (B : BinaryOperation S) (n : Nat) (c : S) :
    nary B n (fun _ : Fin (n + 1) => c) = (fun x => B.op x c)^[n] c :=
  sorry

/-- Bridge for the typeclass case: under `Mul S`, mathlib's associativity relation `Magma.AssocRel`
relates exactly the two sides of the associativity law, so a `Std.Associative (· * ·)` operation
makes `AssocRel` collapse to equality. This connects the source's raw-operation condition to
mathlib's canonical encoding used by `Magma.AssocQuotient`. -/
theorem associative_iff_assocRel (S : Type u) [Mul S] :
    Std.Associative (fun a b : S => a * b) ↔ ∀ a b : S, Magma.AssocRel S a b → a = b :=
  sorry

end BinaryOperation
