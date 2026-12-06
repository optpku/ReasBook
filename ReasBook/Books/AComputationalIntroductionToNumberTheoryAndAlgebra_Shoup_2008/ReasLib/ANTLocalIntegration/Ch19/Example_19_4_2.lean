/-
Authors: Yankun Wang
-/

module
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch19.Theorem_19_4_2
public import Mathlib.FieldTheory.SplittingField.IsSplittingField
public import Mathlib.RingTheory.RootsOfUnity.PrimitiveRoots
public import Mathlib.GroupTheory.QuotientGroup.Basic
public import Mathlib.Data.Nat.Totient
public import Mathlib.Algebra.GCDMonoid.Basic
public import Mathlib.RingTheory.Polynomial.UniqueFactorization
public import Mathlib.Algebra.Polynomial.FieldDivision

/-! Example 19.4.2 = printed Example 19.1, pp.519–520. The JSON is only
the opening sentence: the factorization and Frobenius-coset conclusions below
are recovered from the book. A splitting-field hypothesis, not just splitting
in an arbitrary larger field, is essential for the generation assertion. -/
@[expose] public section
namespace ANTLocal.Ch19.UnityFactorization
open Polynomial
universe u v
variable {F : Type u} {E : Type v} [Field F] [Fintype F] [Field E] [Algebra F E]

theorem separable (r : ℕ) (hr : 0 < r) (hq : Nat.Coprime (Fintype.card F) r) :
    (X ^ r - 1 : F[X]).Separable := by sorry

theorem splitting_structure (r : ℕ) (hr : 0 < r)
    (hq : Nat.Coprime (Fintype.card F) r)
    [IsSplittingField F E (X ^ r - 1 : F[X])] :
    ∃ ζ : E, IsPrimitiveRoot ζ r ∧
      Nat.card (rootsOfUnity r E) = r ∧
      IsCyclic (rootsOfUnity r E) ∧
      IntermediateField.adjoin F ({ζ} : Set E) = ⊤ ∧
      (X ^ r - 1 : E[X]) = ∏ i : Fin r, (X - C (ζ ^ (i : ℕ))) := by
  sorry

def frobeniusSubgroup (q s : ℕ) (h : Nat.Coprime q s) : Subgroup (ZMod s)ˣ :=
  Subgroup.zpowers (ZMod.unitOfCoprime q h)

/-- Frobenius conjugacy is equality of minimal polynomials. -/
def rootClasses (F : Type u) [Field F] (E : Type v) [Field E] [Algebra F E]
    (s : ℕ) : Set (F[X]) :=
  {g | ∃ α : Eˣ, orderOf α = s ∧ minpoly F (α : E) = g}

/-- General s|r: degree k, φ(s)/k conjugacy classes, and the actual coset
correspondence via powers of a primitive s-th root. -/
theorem frobenius_classes (r s : ℕ) (hs : 0 < s) (hsr : s ∣ r)
    (hq : Nat.Coprime (Fintype.card F) r)
    (hqs : Nat.Coprime (Fintype.card F) s)
    [IsSplittingField F E (X ^ r - 1 : F[X])] :
    let k := orderOf (ZMod.unitOfCoprime (Fintype.card F) hqs)
    (∀ α : Eˣ, orderOf α = s → (minpoly F (α : E)).natDegree = k) ∧
    Nat.card (rootClasses F E s) = Nat.totient s / k ∧
    ∃ ζ : E, IsPrimitiveRoot ζ s ∧
      ∃ e : ((ZMod s)ˣ ⧸ frobeniusSubgroup (Fintype.card F) s hqs) ≃
          rootClasses F E s,
        ∀ a : (ZMod s)ˣ, (e (QuotientGroup.mk a)).val =
          minpoly F (ζ ^ (a.val.val)) := by
  sorry

theorem prime_factorization (r : ℕ) (hr : r.Prime)
    (hq : Nat.Coprime (Fintype.card F) r) :
    let k := orderOf (ZMod.unitOfCoprime (Fintype.card F) hq)
    ∃ fs : Fin ((r - 1) / k) → F[X], Function.Injective fs ∧
      (∀ i, (fs i).Monic ∧ Irreducible (fs i) ∧ (fs i).natDegree = k) ∧
      (X ^ r - 1 : F[X]) = (X - 1) * ∏ i, fs i := by
  sorry

/-- Any irreducible polynomial of degree ord_r(q) supplies the splitting
field; it need not itself be a factor of X^r−1. -/
theorem alternative_construction (r : ℕ) (hr : 0 < r)
    (hq : Nat.Coprime (Fintype.card F) r) (f : F[X])
    [Fact (Irreducible f)]
    (hf : f.natDegree = orderOf (ZMod.unitOfCoprime (Fintype.card F) hq)) :
    IsSplittingField F (AdjoinRoot f) (X ^ r - 1 : F[X]) := by
  sorry

/-- The canonical multiset of normalized factors of the roots-of-unity polynomial. -/
noncomputable def unityFactors (r : ℕ) : Multiset F[X] := by
  classical
  exact UniqueFactorizationMonoid.normalizedFactors (X ^ r - 1 : F[X])

/-- The irreducible factors in every order class exhaust the actual normalized
factorization of X^r−1 (printed Example 19.1, PDF pp. 537–538). -/
theorem unity_normalized_factors (r : ℕ) (hr : 0 < r)
    (hq : Nat.Coprime (Fintype.card F) r)
    [IsSplittingField F E (X ^ r - 1 : F[X])] :
    let factors := unityFactors (F := F) r
    factors.Nodup ∧ factors.prod = X ^ r - 1 ∧
      ∀ g : F[X], g ∈ factors ↔
        ∃ s : ℕ, 0 < s ∧ s ∣ r ∧ g ∈ rootClasses F E s := sorry

end ANTLocal.Ch19.UnityFactorization
