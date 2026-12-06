/-
Authors: Yankun Wang
-/

module

public import Mathlib.Algebra.GCDMonoid.Finset
public import Mathlib.Algebra.GCDMonoid.Nat
public import Mathlib.Data.Int.GCD
public import Mathlib.NumberTheory.Padics.PadicVal.Basic
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch1.Definition_1_3_3
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch1.Definition_1_2_4
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch1.Definition_1_3_4_CommonDivisors

/-!
# Definition 1.3.4: greatest common divisors of many integers

The source (Section 1.3, "Some consequences of unique factorization") generalizes the greatest
common divisor from two integers to a finite family `a₁, …, a_k`. An integer `d` is a *common
divisor* of the family when `d ∣ aᵢ` for every `i`; it is *the greatest common divisor* when
additionally `d` is nonnegative and every common divisor divides `d`. The source then records the
prime-by-prime characterization `vₚ(gcd(a₁, …, a_k)) = min(vₚ(a₁), …, vₚ(a_k))` and the resulting
uniqueness of the nonnegative greatest common divisor.

The family-level predicates `Int.IsCommonDivisorOf` and `Int.IsGreatestCommonDivisorOf` live in the
directly importable foundation module `Ch1.Definition_1_3_4_CommonDivisors`, where they specialize
`Int.IsCommonDivisor`/`Int.IsGreatestCommonDivisor` of Definition 1.2.4. This file keeps the
source-facing finite-family vocabulary `{aᵢ}ᵢ₌₁ᵏ` (rendered as `a : Fin k → ℤ`), its bridge to the
canonical normalized value `gcd(a₁, …, a_k) = Finset.univ.gcd a`, and the valuation identity. Extended multiplicity gives the source convention `vₚ(0) = ∞`.
-/

public section

namespace Int

/-- Common-divisor clause for the finite family `a₁, …, a_k`, rendered as `a : Fin k → ℤ`: an
integer `d` is a common divisor of the family exactly when `d ∣ aᵢ` for all `i = 1, …, k`. -/
theorem isCommonDivisorOf_fin_iff {k : ℕ} (a : Fin k → ℤ) (d : ℤ) :
    IsCommonDivisorOf Finset.univ a d ↔ ∀ i : Fin k, d ∣ a i := sorry

/-- Definition 1.3.4: for the finite family `a₁, …, a_k`, rendered as `a : Fin k → ℤ`, an
integer `d` is the greatest common divisor of the family exactly when `d` is nonnegative,
`d ∣ aᵢ` for all `i = 1, …, k`, and every common divisor `e` of the family divides `d`. -/
theorem isGreatestCommonDivisorOf_fin_iff {k : ℕ} (a : Fin k → ℤ) (d : ℤ) :
    IsGreatestCommonDivisorOf Finset.univ a d ↔
      0 ≤ d ∧ (∀ i : Fin k, d ∣ a i) ∧
        ∀ e : ℤ, (∀ i : Fin k, e ∣ a i) → e ∣ d := sorry

/-- The normalized finite-family gcd `gcd(a₁, …, a_k) = Finset.univ.gcd a` is a greatest common
divisor of the family. -/
theorem isGreatestCommonDivisorOf_finsetGcd {k : ℕ} (a : Fin k → ℤ) :
    IsGreatestCommonDivisorOf Finset.univ a ((Finset.univ : Finset (Fin k)).gcd a) := sorry

/-- Uniqueness of the family gcd: for a nonnegative integer `d`, `d` is the greatest common divisor
of the family `a₁, …, a_k` exactly when
`d = gcd(a₁, …, a_k)`, the normalized `Finset.gcd` of the family. -/
theorem isGreatestCommonDivisorOf_iff_eq_finsetGcd {k : ℕ} (a : Fin k → ℤ) {d : ℤ}
    (h_nonneg : 0 ≤ d) :
    IsGreatestCommonDivisorOf Finset.univ a d ↔ d = (Finset.univ : Finset (Fin k)).gcd a := sorry

/-- The greatest common divisor of the finite family `a₁, …, a_k` exists and is unique: there is
exactly one integer `d` that is nonnegative, divides every `aᵢ`, and is divisible by every common
divisor of the family. -/
theorem existsUnique_isGreatestCommonDivisorOf {k : ℕ} (a : Fin k → ℤ) :
    ∃! d : ℤ, IsGreatestCommonDivisorOf Finset.univ a d := sorry

/-- Compatibility of the finite-family gcd with the two-element integer gcd of Definition 1.2.4:
for the pair `![a, b]` with `a ≠ 0` or `b ≠ 0`, the normalized `Finset.gcd` is
`(Int.gcd a b : ℤ)`. This is the nonzero branch of the pair identity. -/
theorem gcd_pair_of_ne_zero (a b : ℤ) (hab : a ≠ 0 ∨ b ≠ 0) :
    (Finset.univ : Finset (Fin 2)).gcd ![a, b] = (Int.gcd a b : ℤ) := sorry

/-- Prime-by-prime characterization of the family gcd: for a family `a₁, …, a_k` of nonzero
integers and a prime `p`,
`vₚ(gcd(a₁, …, a_k)) = min(vₚ(a₁), …, vₚ(a_k))`, rendered with `padicValInt` and the nonempty
finite infimum `Finset.inf'`. The formula below uses finite valuations for a nonzero family. -/
theorem padicValInt_gcd_univ {k : ℕ} (hk : 0 < k) (a : Fin k → ℤ)
    (ha : ∀ i : Fin k, a i ≠ 0) {p : ℕ} (hp : p.Prime) :
    padicValInt p ((Finset.univ : Finset (Fin k)).gcd a) =
      Finset.univ.inf' ⟨⟨0, hk⟩, Finset.mem_univ _⟩ (fun i ↦ padicValInt p (a i)) := sorry

/-- The gcd of a nonempty family has the minimum extended valuation at each prime. -/
theorem emultiplicity_finsetGcd {k : ℕ} (hk : 0 < k) (a : Fin k → ℤ)
    {p : ℕ} (hp : p.Prime) :
    _root_.emultiplicity (p : ℤ) (Finset.univ.gcd a) =
      Finset.univ.inf' ⟨⟨0, hk⟩, Finset.mem_univ _⟩
        (fun i ↦ _root_.emultiplicity (p : ℤ) (a i)) := by sorry

/-- The prime-wise formula characterizes the nonnegative gcd, including zero. -/
theorem IsGreatestCommonDivisorOf_iff_emultiplicity {k : ℕ} (hk : 0 < k)
    (a : Fin k → ℤ) (d : ℤ) (h : 0 ≤ d) :
    IsGreatestCommonDivisorOf Finset.univ a d ↔
      ∀ p : ℕ, p.Prime → _root_.emultiplicity (p : ℤ) d =
        Finset.univ.inf' ⟨⟨0, hk⟩, Finset.mem_univ _⟩
          (fun i ↦ _root_.emultiplicity (p : ℤ) (a i)) := by sorry

end Int

end
