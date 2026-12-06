/-
Authors: Yankun Wang
-/

module

public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch20.Exercise_20_7_3_FactorRootProduct
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch20.Exercise_20_7_3_RepFamily
public import Mathlib.Analysis.Asymptotics.Defs
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.ANTLocal.PolynomialEncoding

/-!
# Exercise 20.7.3: a separating set of degree `k` for a polynomial with equal-degree factors

Statement entry for the pipeline item labeled `Exercise 20.7.3` (Shoup, *A Computational
Introduction to Number Theory and Algebra*, §20.6 "Deterministic factorization algorithms"). Let
`f = f₁ ⋯ f_r` be a product of `r > 1` distinct monic irreducibles in `F[X]` over a finite field
`F` with `q := Fintype.card F`, all factors of the same degree `k`, and let `ℓ := deg f`. In
`E := F[X]/(f) = AdjoinRoot f`, set `ξ := [X]_f = AdjoinRoot.root f` and
`φ := ∏_{i = 0}^{k - 1} (Y - ξ ^ (q ^ i)) ∈ E[Y]`, written
`φ = Y ^ k + α_{k - 1} Y ^ {k - 1} + ⋯ + α_0`. Then `S := { rep(α_i) : 0 ≤ i ≤ k - 1 }`, with
`rep` the canonical representative of `AdjoinRoot.modByMonicHom hf`, is a separating set for `f`
over `F`, computable deterministically with `O(k ^ 2 + k · len(q))` operations in `E`, hence
`O(k ^ 2 ℓ ^ 2 + k ℓ ^ 2 · len(q))` operations in `F`.

The concrete data (`φ = factorRootProduct`, the coefficients `α_i = factorRootProductCoeff`,
the representatives `rep(α_i) = factorRootProductRep`, the family `factorRootProductRepFamily` and
the set `S = factorRootProductRepSet`) live in the sibling modules
`Ch20.Exercise_20_7_3_FactorRootProduct` and `Ch20.Exercise_20_7_3_RepFamily`. The source's two
independent clauses are the atomic entries `exercise_20_7_3_isSeparatingSet` and
`exercise_20_7_3_cost` / `exercise_20_7_3_cost_F` below.

## Main statements

- `FiniteFieldFactor.exercise_20_7_3_isSeparatingSet`: the family `i ↦ rep(α_i)` is a separating
  set for `f` over `F` (`IsSeparatingSetOver ℓ fk`), with the degree bound `deg rep(α_i) < ℓ` in
  the companion `exercise_20_7_3_isSeparatingSet_degree_lt`
- `FiniteFieldFactor.exercise_20_7_3_cost`: the `E`-side operation bound for the concrete
  construction cost `factorRootProductConstructionCostE`
- `FiniteFieldFactor.exercise_20_7_3_cost_F`: the transferred `F`-side operation bound
- `FiniteFieldFactor.factorRootProductCostE`, `factorRootProductCostF`: the source budgets
  `k ^ 2 + k · len(q)` and `k ^ 2 ℓ ^ 2 + k ℓ ^ 2 · len(q)`, with `len(q) = Nat.size q`
-/

open Polynomial Module Filter Asymptotics
open scoped Polynomial BigOperators

public section

variable {F : Type} [Field F]

namespace FiniteFieldFactor

-- Canonical anchors: `X` of the quotient is `AdjoinRoot.root f`, the source operator `rep` is
-- `AdjoinRoot.modByMonicHom hf`, and `len(q)` in the cost is the binary length `Nat.size q`.
#check @AdjoinRoot.root
#check @AdjoinRoot.modByMonicHom
#check @AdjoinRoot.modByMonicHom_mk
#check @Polynomial.natDegree_modByMonic_lt
#check @factorRootProduct
#check @factorRootProductCoeff
#check @factorRootProductRep
#check @factorRootProductRepFamily
#check @factorRootProductRepSet
#check @IsSeparatingSetOver

/-- Exercise 20.7.3 (1): if `f = ∏ j, f j` is a product of `r > 1` distinct monic irreducibles
`f j` of a common degree `k` (`[Nonempty κ]` and `hr : 1 < Fintype.card κ` carry the inherited
Exercise 20.14 setup), with `ℓ = deg f`, then the source set
`S := { rep(α_i) : 0 ≤ i ≤ k - 1 }` built from `φ := ∏_{i < k} (Y - ξ ^ (q ^ i))` is a
separating set for `f` over `F`: every member `rep(α_i)` has degree `< ℓ`, admits constants
`c_{ji} ∈ F` with `rep(α_i) ≡ c_{ji}` modulo `f_j`, and separates the distinct factors pairwise.

Here `q := Fintype.card F`, `E := AdjoinRoot f`, `ξ := AdjoinRoot.root f`, `α_i` is
`factorRootProductCoeff q k f ξ i`, and `rep` is the remainder `%ₘ f`, i.e.
`AdjoinRoot.modByMonicHom hf`. The common-degree hypothesis is `hdeg : ∀ j, (fk j).natDegree = k`
and the order of the field is the constant `q := Fintype.card F`; the source degree is
`ℓ = f.natDegree`. The family is `factorRootProductRepFamily` and the set `S` itself is
`factorRootProductRepSet`. The unbundled predicate `IsSeparatingSetOver ℓ fk` carries the degree
bound, the congruence and the separation conditions, so the conclusion is that single predicate. -/
theorem exercise_20_7_3_isSeparatingSet [Fintype F] (k ℓ : ℕ) (f : F[X])
    {κ : Type} [Fintype κ] [Nonempty κ]
    (fk : κ → F[X]) (hr : 1 < Fintype.card κ)
    (hmonic : ∀ j, (fk j).Monic) (hirr : ∀ j, Irreducible (fk j))
    (hinj : Function.Injective fk) (hdeg : ∀ j, (fk j).natDegree = k)
    (hprod : f = ∏ j, fk j) (hℓ : ℓ = f.natDegree) (hf : f.Monic) :
    IsSeparatingSetOver ℓ fk (factorRootProductRepFamily (Fintype.card F) k f hf) :=
  sorry

/-- Exercise 20.7.3 (1), degree clause: each member `rep(α_i)` of the source set `S` has degree
strictly below `ℓ = deg f`, obtained by projecting the separating-set entry. -/
theorem exercise_20_7_3_isSeparatingSet_degree_lt [Fintype F] (k ℓ : ℕ) (f : F[X])
    {κ : Type} [Fintype κ] [Nonempty κ]
    (fk : κ → F[X]) (hr : 1 < Fintype.card κ)
    (hmonic : ∀ j, (fk j).Monic) (hirr : ∀ j, Irreducible (fk j))
    (hinj : Function.Injective fk) (hdeg : ∀ j, (fk j).natDegree = k)
    (hprod : f = ∏ j, fk j) (hℓ : ℓ = f.natDegree) (hf : f.Monic) (i : Fin k) :
    (factorRootProductRepFamily (Fintype.card F) k f hf i).natDegree < ℓ :=
  sorry

/-- The source's `E`-cost budget `k ^ 2 + k · len(q)` for the deterministic construction of `S`,
with `len(q)` the binary length `Nat.size q`. -/
def factorRootProductCostE (k q : ℕ) : ℝ :=
  (k : ℝ) ^ 2 + (k : ℝ) * (Nat.size q : ℝ)

/-- The deterministic step count of the construction of `φ` and `S` in `E` under the source's
`O(k ^ 2 + k · len(q))` schedule: `k` Frobenius steps `x ↦ x ^ q`, each at `len(q) = Nat.size q`
squarings, one multiplication in `E` per entry of each of the `k` partial products
`∏_{i < j} (Y - ξ ^ (q ^ i))` (degree `< k`), and the `k` remainder reductions `α_i %ₘ f`. This
is the concrete count, not the budget itself. -/
def factorRootProductConstructionCostE (k q : ℕ) : ℝ :=
  (k : ℝ) * (Nat.size q : ℝ) + (k : ℝ) ^ 2 + (k : ℝ)

/-- The concrete `E`-side step count stays within the source budget `k ^ 2 + k · len(q)` for
`k ≥ 1`. -/
theorem factorRootProductConstructionCostE_le (k q : ℕ) (hk : 1 ≤ k) :
    factorRootProductConstructionCostE k q ≤ 2 * factorRootProductCostE k q :=
  sorry

/-- The concrete `E`-side step count is nonnegative. -/
theorem factorRootProductConstructionCostE_nonneg (k q : ℕ) :
    0 ≤ factorRootProductConstructionCostE k q :=
  sorry

/-- The concrete `E`-side step count is `O(k ^ 2 + k · len(q))` in the common degree `k`, with
`q` fixed. -/
theorem factorRootProductConstructionCostE_isBigO (q : ℕ) :
    (fun k : ℕ ↦ factorRootProductConstructionCostE k q) =O[atTop]
      (fun k : ℕ ↦ factorRootProductCostE k q) :=
  sorry

/-- The source's `F`-cost budget `k ^ 2 ℓ ^ 2 + k ℓ ^ 2 · len(q)`, the transfer of the
`E`-count through the degree-`ℓ` basis `1, ξ, …, ξ ^ (ℓ - 1)` of `E` over `F`. -/
def factorRootProductCostF (k ℓ q : ℕ) : ℝ :=
  (k : ℝ) ^ 2 * (ℓ : ℝ) ^ 2 + (k : ℝ) * (ℓ : ℝ) ^ 2 * (Nat.size q : ℝ)

/-- The source's transfer of the `E`-count into `F`: every operation in `E` costs at most
`ℓ ^ 2` coefficient operations in the basis `1, ξ, …, ξ ^ (ℓ - 1)`. -/
def factorRootProductConstructionCostF (k ℓ q : ℕ) : ℝ :=
  factorRootProductConstructionCostE k q * (ℓ : ℝ) ^ 2

/-- The transferred count in `F` is the `E`-side step count expanded by `ℓ ^ 2`. -/
theorem factorRootProductConstructionCostF_eq (k ℓ q : ℕ) :
    factorRootProductConstructionCostF k ℓ q =
      (k : ℝ) * (Nat.size q : ℝ) * (ℓ : ℝ) ^ 2 +
        (k : ℝ) ^ 2 * (ℓ : ℝ) ^ 2 + (k : ℝ) * (ℓ : ℝ) ^ 2 :=
  sorry

/-- The transferred count in `F` is nonnegative. -/
theorem factorRootProductConstructionCostF_nonneg (k ℓ q : ℕ) :
    0 ≤ factorRootProductConstructionCostF k ℓ q :=
  sorry

/-- The transferred count in `F` stays within the source budget `k ^ 2 ℓ ^ 2 + k ℓ ^ 2 · len(q)`
for `k ≥ 1`. -/
theorem factorRootProductConstructionCostF_le_costF (k ℓ q : ℕ) (hk : 1 ≤ k) :
    factorRootProductConstructionCostF k ℓ q ≤ 2 * factorRootProductCostF k ℓ q :=
  sorry

/-- The transferred count in `F` is `O(k ^ 2 ℓ ^ 2 + k ℓ ^ 2 · len(q))` in the common degree `k`,
with `ℓ` and `q` fixed. -/
theorem factorRootProductConstructionCostF_isBigO (ℓ q : ℕ) :
    (fun k : ℕ ↦ factorRootProductConstructionCostF k ℓ q) =O[atTop]
      (fun k : ℕ ↦ factorRootProductCostF k ℓ q) :=
  sorry

/-- Exercise 20.7.3 (2), `E`-side: the deterministic construction of `S` uses
`O(k ^ 2 + k · len(q))` operations in `E`; here `E := AdjoinRoot f` has the same underlying
`F`-module structure for every `f`, so the count depends on `k` and on `q := Fintype.card F`
(through `len(q) = Nat.size q`). The setup hypotheses record the source context (`r > 1` distinct
monic irreducibles `f j` of common degree `k`, `ℓ = deg f`); the bound is growth in `k` with `q`
fixed. -/
theorem exercise_20_7_3_cost [Fintype F] (k ℓ : ℕ) (f : F[X])
    {κ : Type} [Fintype κ] [Nonempty κ]
    (fk : κ → F[X]) (hr : 1 < Fintype.card κ)
    (hmonic : ∀ j, (fk j).Monic) (hirr : ∀ j, Irreducible (fk j))
    (hinj : Function.Injective fk) (hdeg : ∀ j, (fk j).natDegree = k)
    (hprod : f = ∏ j, fk j) (hℓ : ℓ = f.natDegree) (hf : f.Monic) :
    (fun k' : ℕ ↦ factorRootProductConstructionCostE k' (Fintype.card F)) =O[atTop]
      (fun k' : ℕ ↦ factorRootProductCostE k' (Fintype.card F)) :=
  sorry

/-- Exercise 20.7.3 (2), `F`-side: hence the construction of `S` uses
`O(k ^ 2 ℓ ^ 2 + k ℓ ^ 2 · len(q))` operations in `F`, the transferred count being the `E`-side
step count times `ℓ ^ 2` (one operation in `E` bounded by `ℓ ^ 2` coefficient operations in the
basis `1, ξ, …, ξ ^ (ℓ - 1)`). Growth is in the common degree `k` with `ℓ` and `q` fixed. -/
theorem exercise_20_7_3_cost_F [Fintype F] (k ℓ : ℕ) (f : F[X])
    {κ : Type} [Fintype κ] [Nonempty κ]
    (fk : κ → F[X]) (hr : 1 < Fintype.card κ)
    (hmonic : ∀ j, (fk j).Monic) (hirr : ∀ j, Irreducible (fk j))
    (hinj : Function.Injective fk) (hdeg : ∀ j, (fk j).natDegree = k)
    (hprod : f = ∏ j, fk j) (hℓ : ℓ = f.natDegree) (hf : f.Monic) :
    let ℓ₀ := f.natDegree
    let q := Fintype.card F
    (fun k' : ℕ ↦ factorRootProductConstructionCostF k' ℓ₀ q) =O[atTop]
      (fun k' : ℕ ↦ factorRootProductCostF k' ℓ₀ q) :=
  sorry

end FiniteFieldFactor

end

@[expose] public section
open Polynomial ANTLocal.Computation
namespace FiniteFieldFactor
theorem actual_factor_root_product_programs :
    ∃ (extension base : FieldRAM.Program) (C : ℕ), 0 < C ∧
      ∀ (F : Type) [Field F] [Fintype F] (f : F[X]) (hf : f.Monic) (k : ℕ),
        0 < f.natDegree → 0 < k →
        let q := Fintype.card F
        let ell := f.natDegree
        (∃ out : FieldRAM.Output (AdjoinRoot f),
          out.naturals = [] ∧ out.fields =
            List.ofFn (factorRootProductCoeff q k f (AdjoinRoot.root f)) ∧
          FieldRAM.ComputesWithWorkspace extension ⟨[k,q],[AdjoinRoot.root f]⟩ out
            (C*(k^2+k*Nat.size q)) (C*(k+1))) ∧
        (∃ out : FieldRAM.Output F,
          let reps := List.ofFn (factorRootProductRepFamily q k f hf)
          out.naturals = reps.map (fun g ↦ g.natDegree+1) ∧
          out.fields = (reps.map polynomialCoefficients).flatten ∧
          FieldRAM.ComputesWithWorkspace base (polynomialInput [k,q] [f]) out
            (C*(k^2*ell^2+k*ell^2*Nat.size q)) (C*(k+1)*(ell+1))) := by sorry
end FiniteFieldFactor
