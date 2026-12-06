/-
Authors: Yankun Wang
-/

module

public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch20.Exercise_20_7_2_SeparatingSet
public import Mathlib.FieldTheory.Minpoly.Basic
public import Mathlib.RingTheory.AdjoinRoot
public import Mathlib.Algebra.Polynomial.FieldDivision

/-!
# The conjugate product `φ = ∏_{i<k} (Y - ξ ^ (q ^ i))` of `ξ = [X]_f`

Reusable data for `Ch20/Exercise_20_7_3.lean` (pipeline label `Exercise 20.7.3`). For a field `F`,
a polynomial `f ∈ F[X]`, the class `ξ := AdjoinRoot.root f` of `X` in `E := F[X]/(f)`, and
`q := |F|`, the source defines the polynomial
`φ := ∏_{i = 0}^{k - 1} (Y - ξ ^ (q ^ i)) ∈ E[Y]`, writes
`φ = Y ^ k + α_{k - 1} Y ^ {k - 1} + ⋯ + α_0`, and considers the set
`S := { rep(α_i) : 0 ≤ i ≤ k - 1 }`.

This module owns the concrete non-Prop data: the polynomial `factorRootProduct`, its coefficient
family `factorRootProductCoeff` (indexed by the exponent `i`, so that index `i` is the coefficient
of `Y ^ i`; the source lists `α_{k - 1}, …, α_0` in decreasing order), the representatives
`factorRootProductRep` via the canonical remainder `%ₘ f` (equivalently `AdjoinRoot.modByMonicHom`),
and the source set `factorRootProductRepSet` with its membership API. The separation and operation
count claims are stated in the item file.
-/

open Polynomial
open scoped Polynomial BigOperators

public section

namespace FiniteFieldFactor

variable {F : Type} [Field F]

/-- The source polynomial `φ := ∏_{i = 0}^{k - 1} (Y - ξ ^ (q ^ i))` in `(F[X]/(f))[Y]`, where
`ξ ^ (q ^ i)` is the conjugate `ξ ^ (q ^ i)` of `ξ` under the `q`-th power (Frobenius) map. No
hypothesis on `f` or on `k` is needed for this data. -/
noncomputable def factorRootProduct (q k : ℕ) (f : F[X]) (ξ : AdjoinRoot f) :
    (AdjoinRoot f)[X] :=
  ∏ i ∈ Finset.range k, ((X : (AdjoinRoot f)[X]) - C (ξ ^ (q ^ i)))

/-- Evaluating the product `factorRootProduct q k f ξ` at a point `y` gives the product of the
conjugate differences `y - ξ ^ (q ^ i)`, `i < k`. -/
theorem factorRootProduct_eval (q k : ℕ) (f : F[X]) (ξ : AdjoinRoot f)
    (y : AdjoinRoot f) :
    (factorRootProduct q k f ξ).eval y =
      ∏ i ∈ Finset.range k, (y - ξ ^ (q ^ i)) :=
  sorry

/-- The coefficient of `Y ^ j` in the source's `φ = ∏_{i < k} (Y - ξ ^ (q ^ i))` vanishes for
`j > k`: the polynomial has degree at most `k`. -/
theorem factorRootProduct_coeff_eq_zero (q k : ℕ) (f : F[X]) (ξ : AdjoinRoot f)
    {j : ℕ} (hj : k < j) :
    (factorRootProduct q k f ξ).coeff j = (0 : AdjoinRoot f) :=
  sorry

/-- Companion to `factorRootProduct_coeff_eq_zero` in degree form: the source polynomial
`φ = ∏_{i < k} (Y - ξ ^ (q ^ i))` has `natDegree ≤ k`. -/
theorem factorRootProduct_natDegree_le (q k : ℕ) (f : F[X]) (ξ : AdjoinRoot f) :
    (factorRootProduct q k f ξ).natDegree ≤ k :=
  sorry

/-- The source's `φ` is monic of degree exactly `k`: the product of the `k` monic factors
`Y - ξ ^ (q ^ i)` has leading coefficient `1` and degree `k`. -/
theorem factorRootProduct_monic (q k : ℕ) (f : F[X]) (ξ : AdjoinRoot f) :
    (factorRootProduct q k f ξ).Monic :=
  sorry

/-- The companion degree fact to `factorRootProduct_monic`: `φ = ∏_{i < k} (Y - ξ ^ (q ^ i))` has
`natDegree = k`. -/
theorem factorRootProduct_natDegree (q k : ℕ) (f : F[X]) (ξ : AdjoinRoot f)
    (hf : 0 < f.natDegree) :
    (factorRootProduct q k f ξ).natDegree = k :=
  sorry

/-- The coefficient family `α_0, …, α_{k - 1}` of the source expansion
`φ = Y ^ k + α_{k - 1} Y ^ {k - 1} + ⋯ + α_0`: `factorRootProductCoeff q k f ξ i` is the
coefficient of `Y ^ i` in `φ`. -/
noncomputable def factorRootProductCoeff (q k : ℕ) (f : F[X]) (ξ : AdjoinRoot f) :
    Fin k → AdjoinRoot f :=
  fun i ↦ (factorRootProduct q k f ξ).coeff i

/-- The defining property of the coefficient family: `factorRootProductCoeff q k f ξ i` is the
coefficient of `Y ^ i` in `φ`. -/
theorem factorRootProductCoeff_apply (q k : ℕ) (f : F[X]) (ξ : AdjoinRoot f) (i : Fin k) :
    factorRootProductCoeff q k f ξ i = (factorRootProduct q k f ξ).coeff i :=
  sorry

/-- The source expansion of `φ` in terms of its coefficients: the product
`∏_{i < k} (Y - ξ ^ (q ^ i))` equals `Y ^ k + ∑_{j < k} α_j Y ^ j`, read as the identity of
polynomials `φ = Y ^ k + (φ %ₘ X ^ k)` with the coefficient family of `φ`. -/
theorem factorRootProduct_eq_X_pow_add_sum (q k : ℕ) (f : F[X]) (ξ : AdjoinRoot f) :
    factorRootProduct q k f ξ =
      (X : (AdjoinRoot f)[X]) ^ k + (factorRootProduct q k f ξ) %ₘ (X : (AdjoinRoot f)[X]) ^ k :=
  sorry

/-- The expansion of `φ` in the source's coefficient notation: the low-degree part
`φ %ₘ X ^ k` is the sum `∑_{j < k} α_j Y ^ j` of the coefficient family `α_j`. -/
theorem factorRootProduct_modByMonic_eq_sum (q k : ℕ) (f : F[X]) (ξ : AdjoinRoot f) :
    (factorRootProduct q k f ξ) %ₘ (X : (AdjoinRoot f)[X]) ^ k =
      ∑ j ∈ Finset.range k,
        C ((factorRootProduct q k f ξ).coeff j) * (X : (AdjoinRoot f)[X]) ^ j :=
  sorry

/-- Surjectivity of the polynomial quotient map supplies a representative. -/
theorem factorRootProductCoeff_mem_range (q k : ℕ) (f : F[X]) (ξ : AdjoinRoot f)
    [Fact (Irreducible f)] (i : Fin k) :
    ∃ g : F[X], AdjoinRoot.mk f g = factorRootProductCoeff q k f ξ i :=
  sorry

/-- The representative `rep(α_i)` of the source's set `S`: the canonical remainder of `α_i`
modulo `f`, computed by `AdjoinRoot.modByMonicHom hf` and given by `%ₘ f`. -/
noncomputable def factorRootProductRep (q k : ℕ) (f : F[X]) (hf : f.Monic)
    (ξ : AdjoinRoot f) : Fin k → F[X] :=
  fun i ↦ AdjoinRoot.modByMonicHom hf (factorRootProductCoeff q k f ξ i)

/-- Representation API: the representative `factorRootProductRep q k f hf ξ i` is the image of the
coefficient `α_i` under `AdjoinRoot.modByMonicHom hf`, i.e. the canonical representative chosen by
the source's operator `rep`. -/
theorem factorRootProductRep_eq_modByMonic (q k : ℕ) (f : F[X]) (hf : f.Monic)
    (ξ : AdjoinRoot f) (i : Fin k) :
    factorRootProductRep q k f hf ξ i =
      AdjoinRoot.modByMonicHom hf (factorRootProductCoeff q k f ξ i) :=
  sorry

/-- Degree API for the representative: `rep(α_i) = α_i %ₘ f` has degree below `deg f`. -/
theorem factorRootProductRep_natDegree_lt (q k : ℕ) (f : F[X]) (hf : f.Monic)
    (ξ : AdjoinRoot f) (hℓ : 0 < f.natDegree) (i : Fin k) :
    (factorRootProductRep q k f hf ξ i).natDegree < f.natDegree :=
  sorry

/-- Evaluation bridge: `rep(α_i)` represents the coefficient `α_i` in `E`, i.e.
`[rep(α_i)]_f = α_i`. Hence the constants `c_{ki}` recovered from
`λ_k ≡ c_{ki} (mod f i)` are the evaluations of the representatives at the roots `ξ_i = [X]_{f_i}`,
and `α_i = φ_i(ξ) = 0` for the source's `φ` is what makes `S` separating. -/
theorem factorRootProductRep_mk (q k : ℕ) (f : F[X]) (hf : f.Monic)
    (ξ : AdjoinRoot f) (i : Fin k) :
    AdjoinRoot.mk f (factorRootProductRep q k f hf ξ i) =
      factorRootProductCoeff q k f ξ i :=
  sorry

/-- The source set `S := { rep(α_i) : 0 ≤ i ≤ k - 1 }` as a `Finset F[X]`. -/
noncomputable def factorRootProductRepSet [DecidableEq F[X]] (q k : ℕ) (f : F[X])
    (hf : f.Monic) (ξ : AdjoinRoot f) : Finset F[X] :=
  Finset.univ.image (factorRootProductRep q k f hf ξ)

/-- Membership in the source set `S`: `x ∈ factorRootProductRepSet q k f hf ξ` exactly when `x` is
the representative `rep(α_i)` of some `i < k`. -/
theorem mem_factorRootProductRepSet [DecidableEq F[X]] (q k : ℕ) (f : F[X])
    (hf : f.Monic) (ξ : AdjoinRoot f) (x : F[X]) :
    x ∈ factorRootProductRepSet q k f hf ξ ↔
      ∃ i : Fin k, factorRootProductRep q k f hf ξ i = x :=
  sorry

end FiniteFieldFactor

end
