/-
Authors: Yankun Wang
-/

module

public import Mathlib.Data.Set.Card
public import Mathlib.RingTheory.RootsOfUnity.PrimitiveRoots
public import Mathlib.Algebra.Polynomial.Eval.Defs
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch21.Assumption_21_3_4
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch21.Remark_21_3_7
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch21.Definition_21_3_6

/-! The two-sided cardinality estimate (21.3), PDF p. 576.
The target is a field and the lower estimate uses a primitive r-th root,
as fixed in the preceding source construction of tau. -/

public section

universe v

namespace AKSSetup

/-- The set `P` of Lemma 21.10: the products `∏ (X + j) ^ e_j ∈ Z_p[X]`, `j = 1, …, m`, whose
exponents `e_j ∈ {0, 1}` have `∑ e_j < m`, i.e. the products over the proper subsets of
`{X + j : j = 1, …, m}`. Its cardinality is `2 ^ m - 1`, recorded in
`mem_familyPolynomials` and `familyPolynomials_ncard`. -/
noncomputable def familyPolynomials (S : AKSSetup) (m : ℕ) : Set (Polynomial (ZMod S.p)) :=
  {f | ∃ e : Finset ℕ, e ⊆ Finset.Icc 1 m ∧ e.card < m ∧
    f = ∏ j ∈ Finset.Icc 1 m,
      (Polynomial.X + Polynomial.C (j : ZMod S.p)) ^ (if j ∈ e then 1 else 0)}

/-- Membership specification of the Lemma 21.10 family `P`: a polynomial lies in
`S.familyPolynomials m` exactly when it is the product `∏ (X + j) ^ e_j` over a proper subset
`e ⊊ {1, …, m}`. -/
theorem mem_familyPolynomials (S : AKSSetup) (m : ℕ) (f : Polynomial (ZMod S.p)) :
    f ∈ S.familyPolynomials m ↔
      ∃ e : Finset ℕ, e ⊆ Finset.Icc 1 m ∧ e.card < m ∧
        f = ∏ j ∈ Finset.Icc 1 m,
          (Polynomial.X + Polynomial.C (j : ZMod S.p)) ^ (if j ∈ e then 1 else 0) :=
  sorry

/-- Cardinality of the Lemma 21.10 family: the proper subsets of `{1, …, m}` give `2 ^ m - 1`
distinct products in `Z_p[X]`. -/
theorem familyPolynomials_ncard (S : AKSSetup) (m : ℕ) (hm : m ≤ S.p) :
    (S.familyPolynomials m).ncard = 2 ^ m - 1 :=
  sorry

variable {F : Type v} [Field F]

/-- The set `P(ζ) = τ(P(ξ))` of Lemma 21.10: the image in `F` under `τ` of the products
`∏ (X + j) ^ e_j`, `j = 1, …, min(t, ell)`, over the proper subsets. It is kept distinct from the
source set `S = τ(D(n))`; only its containment in `S` is asserted by Lemma 21.10. -/
def properSubsetFamilyImage (S : AKSSetup) (τ : S.QuotientRing →+* F) : Set F :=
  τ '' {α | ∃ f ∈ S.familyPolynomials (min S.t S.ell),
    Polynomial.aeval S.quotientXi f = α}

/-- Membership companion for `properSubsetFamilyImage`: `y` lies in `τ(P(ξ))` exactly when
`y = τ(f(ξ))` for a product `f = ∏ (X + j) ^ e_j` over a proper subset of `{1, …, min(t, ell)}`. -/
theorem mem_properSubsetFamilyImage (S : AKSSetup) (τ : S.QuotientRing →+* F) (y : F) :
    y ∈ S.properSubsetFamilyImage τ ↔
      ∃ f ∈ S.familyPolynomials (min S.t S.ell),
        τ (Polynomial.aeval S.quotientXi f) = y :=
  sorry

/-- Lemma 21.9 conclusion: under (A1), the set `S = τ(D(n))` has at most
`n ^ (2 * ⌊t ^ (1/2)⌋)` elements, where `⌊t ^ (1/2)⌋ = Nat.sqrt S.t`. -/
def Lemma21_9Conclusion (S : AKSSetup) (τ : S.QuotientRing →+* F) : Prop :=
  (PowAction.image τ (S.sigma S.n).toRingHom S.n).ncard ≤ S.n ^ (2 * Nat.sqrt S.t)

/-- Lemma 21.10 conclusion: under (A2) and (A3), the image `P(ζ) = τ(P(ξ))` of the proper-subset
family consists of elements of `D(n)`, each element of `P(ξ)` has a distinct image under `τ`
(so `|P(ζ)| = |P(ξ)| = 2 ^ min(t, ell) - 1`), and `τ` is the source's homomorphism to a field
`F` of degree `S.s` over `Z_p` sending `ξ` to a root of unity of order `r`. -/
def Lemma21_10Conclusion (S : AKSSetup) (τ : S.QuotientRing →+* F) : Prop :=
  S.properSubsetFamilyImage τ ⊆ PowAction.image τ (S.sigma S.n).toRingHom S.n ∧
    Set.InjOn (fun f ↦ τ (Polynomial.aeval S.quotientXi f))
      (S.familyPolynomials (min S.t S.ell)) ∧
    (S.properSubsetFamilyImage τ).ncard = 2 ^ min S.t S.ell - 1

/-- Remark 21.3.8 (1): under assumption (A1), the conclusion of Lemma 21.9 gives the upper
estimate `|S| ≤ n ^ (2 * ⌊t ^ (1/2)⌋)` of (21.3), where `⌊t ^ (1/2)⌋ = Nat.sqrt S.t`. -/
theorem imageCard_le (S : AKSSetup) (τ : S.QuotientRing →+* F) (hA1 : S.NotPrimePower)
    :
    (PowAction.image τ (S.sigma S.n).toRingHom S.n).ncard ≤ S.n ^ (2 * Nat.sqrt S.t) :=
  sorry

/-- Remark 21.3.8 (2): under assumptions (A2) and (A3), the conclusion of Lemma 21.10 for the
concrete family `P(ξ)` gives the lower estimate `2 ^ min(t, ell) - 1 ≤ |S|` of (21.3). -/
theorem imageCard_ge (S : AKSSetup) (τ : S.QuotientRing →+* F)
    (hA2 : S.PrimeGtR) (hA3 : S.CongruencesHold)
    (hζ : IsPrimitiveRoot (τ S.quotientXi) S.r) :
    2 ^ min S.t S.ell - 1 ≤ (PowAction.image τ (S.sigma S.n).toRingHom S.n).ncard :=
  sorry

/-- Remark 21.3.8 (3): under assumptions (A1), (A2) and (A3), Lemmas 21.9
and 21.10 imply the two-sided estimate (21.3)

`2 ^ min(t, ell) - 1 ≤ |S| ≤ n ^ (2 * ⌊t ^ (1/2)⌋)`

for `S = τ(D(n)) = PowAction.image τ (S.sigma S.n).toRingHom S.n`, with
`⌊t ^ (1/2)⌋ = Nat.sqrt S.t`. -/
theorem imageCard_bounds (S : AKSSetup) (τ : S.QuotientRing →+* F)
    (hA1 : S.NotPrimePower) (hA2 : S.PrimeGtR) (hA3 : S.CongruencesHold)
    (hζ : IsPrimitiveRoot (τ S.quotientXi) S.r) :
    2 ^ min S.t S.ell - 1 ≤ (PowAction.image τ (S.sigma S.n).toRingHom S.n).ncard ∧
      (PowAction.image τ (S.sigma S.n).toRingHom S.n).ncard ≤ S.n ^ (2 * Nat.sqrt S.t) :=
  sorry

end AKSSetup

end
