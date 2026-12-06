/-
Authors: Yankun Wang
-/

module

public import Mathlib.Analysis.Asymptotics.Defs
public import Mathlib.Data.Nat.Size
public import Mathlib.Analysis.SpecialFunctions.Sqrt

/-!
# Cost and space models for the Berlekamp / Cantor–Zassenhaus comparison

Reusable foundation for the item labeled `Exercise 20.6.4` (Shoup, *A Computational Introduction
to Number Theory and Algebra*, paragraph comparing Berlekamp's algorithm with the
Cantor–Zassenhaus algorithm). The source compares, for an input polynomial of degree `ℓ` over a
finite field `F` with `q` elements and `len (q) = Nat.size q`:

* Berlekamp: `ℓ^3 + ℓ^2 len (ℓ) len (q)` operations and `Θ (ℓ^2)` space;
* Cantor–Zassenhaus: `O (ℓ^3 len (q))` expected operations and `O (ℓ)` space;
* a Cantor–Zassenhaus variant: `O (ℓ^3 + ℓ^2 len (q))` operations and `O (ℓ^1.5)` space.

The concrete bound functions of the chapter's unit-cost model are owned here, together with the
bundled `CostModel` collecting all six of them; the source-facing comparison theorems live in
`Ch20/Exercise_20_6_4.lean`.
-/

open Filter Asymptotics

public section

namespace BerlekampCZ

/-- The chapter's `len q` for a field cardinality `q`, i.e. `len q = Nat.size q`. -/
def lenQ (q : ℕ) : ℝ := (Nat.size q : ℝ)

/-- The defining formula of `lenQ`: `lenQ q = Nat.size q`. -/
theorem lenQ_def (q : ℕ) : lenQ q = (Nat.size q : ℝ) := sorry

/-- The Berlekamp expected operation count bound of Theorem 20.12 for degree `ℓ` and field
cardinality `q`: `ℓ^3 + ℓ^2 · len (ℓ) · len (q)` operations in `F`. -/
noncomputable def berlekampCost (ℓ q : ℕ) : ℝ :=
  (ℓ : ℝ) ^ 3 + (ℓ : ℝ) ^ 2 * (Nat.size ℓ : ℝ) * lenQ q

/-- The defining formula of `berlekampCost`. -/
theorem berlekampCost_def (ℓ q : ℕ) :
    berlekampCost ℓ q = (ℓ : ℝ) ^ 3 + (ℓ : ℝ) ^ 2 * (Nat.size ℓ : ℝ) * lenQ q := sorry

/-- The Cantor–Zassenhaus expected operation count bound for degree `ℓ` and field cardinality
`q`: `ℓ^3 · len (q)` operations in `F`. -/
noncomputable def czCost (ℓ q : ℕ) : ℝ := (ℓ : ℝ) ^ 3 * lenQ q

/-- The defining formula of `czCost`. -/
theorem czCost_def (ℓ q : ℕ) : czCost ℓ q = (ℓ : ℝ) ^ 3 * lenQ q := sorry

/-- The operation count bound `ℓ^3 + ℓ^2 · len (q)` of the Cantor–Zassenhaus variant of
Exercise 20.13. -/
noncomputable def czVariantCost (ℓ q : ℕ) : ℝ := (ℓ : ℝ) ^ 3 + (ℓ : ℝ) ^ 2 * lenQ q

/-- The defining formula of `czVariantCost`. -/
theorem czVariantCost_def (ℓ q : ℕ) :
    czVariantCost ℓ q = (ℓ : ℝ) ^ 3 + (ℓ : ℝ) ^ 2 * lenQ q := sorry

/-- Berlekamp's space usage scale `ℓ^2` (elements of `F`), as a function of the degree. -/
noncomputable def berlekampSpace (ℓ : ℕ) : ℝ := (ℓ : ℝ) ^ 2

/-- The defining formula of `berlekampSpace`: `berlekampSpace ℓ = ℓ^2`. -/
theorem berlekampSpace_def (ℓ : ℕ) : berlekampSpace ℓ = (ℓ : ℝ) ^ 2 := sorry

/-- Cantor–Zassenhaus space usage scale `ℓ` (elements of `F`), as a function of the degree. -/
noncomputable def czSpace (ℓ : ℕ) : ℝ := (ℓ : ℝ)

/-- The defining formula of `czSpace`: `czSpace ℓ = ℓ`. -/
theorem czSpace_def (ℓ : ℕ) : czSpace ℓ = (ℓ : ℝ) := sorry

/-- Space usage scale `ℓ · sqrt ℓ = ℓ^1.5` (elements of `F`) of the Cantor–Zassenhaus variant,
as a function of the degree. -/
noncomputable def czVariantSpace (ℓ : ℕ) : ℝ := (ℓ : ℝ) * Real.sqrt (ℓ : ℝ)

/-- The defining formula of `czVariantSpace`: `czVariantSpace ℓ = ℓ · sqrt ℓ`. -/
theorem czVariantSpace_def (ℓ : ℕ) :
    czVariantSpace ℓ = (ℓ : ℝ) * Real.sqrt (ℓ : ℝ) := sorry

/-- The asymptotic comparison in the degree `ℓ` at the fixed field cardinality `q`: the cost
function `f (·) q` is `O (g (·) q)` as `ℓ → ∞`. -/
def fixedQIsBigO (q : ℕ) (f g : ℕ → ℕ → ℝ) : Prop :=
  (fun ℓ : ℕ ↦ f ℓ q) =O[atTop] fun ℓ : ℕ ↦ g ℓ q

/-- The defining property of `fixedQIsBigO`: it is ordinary `=O[atTop]` in the degree `ℓ`, at the
fixed field cardinality `q`. -/
theorem fixedQIsBigO_def (q : ℕ) (f g : ℕ → ℕ → ℝ) :
    fixedQIsBigO q f g ↔ (fun ℓ : ℕ ↦ f ℓ q) =O[atTop] fun ℓ : ℕ ↦ g ℓ q := sorry

/-- The explicit-constant form at fixed `q`: there is a constant `C` with `f (·) q` eventually
at most `C · g (·) q`. -/
def fixedQIsBigOWith (q : ℕ) (f g : ℕ → ℕ → ℝ) : Prop :=
  ∃ C : ℝ, (fun ℓ : ℕ ↦ f ℓ q) =O[atTop] fun ℓ : ℕ ↦ C * g ℓ q

/-- `fixedQIsBigOWith` entails the corresponding `fixedQIsBigO` at fixed `q`. -/
theorem fixedQIsBigOWith.isBigO {q : ℕ} {f g : ℕ → ℕ → ℝ}
    (h : fixedQIsBigOWith q f g) : fixedQIsBigO q f g := sorry

end BerlekampCZ
