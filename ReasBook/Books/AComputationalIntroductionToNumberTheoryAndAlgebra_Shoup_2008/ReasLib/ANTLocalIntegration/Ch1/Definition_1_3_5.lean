/-
Authors: Yankun Wang
-/

module

public import Mathlib.Algebra.GCDMonoid.Finset
public import Mathlib.Data.Int.GCD
public import Mathlib.NumberTheory.Padics.PadicVal.Basic
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch1.Definition_1_3_3
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch1.Definition_1_3_2
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch1.Definition_1_3_5_CommonMultiples

/-!
# Definition 1.3.5: least common multiples of a finite family of integers

The source (Section 1.3, "Some consequences of unique factorization") generalizes the common
multiple and the least common multiple from two integers to a finite family `a₁, …, a_k`. An
integer `m` is a *common multiple* of the family when every `aᵢ` divides `m`; it is the
*least common multiple* when it is nonnegative, is a common multiple, and divides every common
multiple.

The family-level predicates `Int.IsCommonMultipleOf` and `Int.IsLeastCommonMultipleOf` live in the
directly importable foundation module `Ch1.Definition_1_3_5_CommonMultiples`. This file keeps the
source-facing finite-family vocabulary `a₁, …, a_k` (rendered as `a : Fin k → ℤ`), its bridge to
the canonical normalized value `lcm(a₁, …, a_k) = Finset.univ.lcm a`, the existence and uniqueness
of the nonnegative least common multiple, the compatibility with Definition 1.3.2 on pairs, and
the prime-by-prime characterization.

The normalized lcm is zero if any member is zero. The extended valuation uses `vₚ(0) = ∞`.
-/

open Finset

public section

namespace Int

/-- Definition 1.3.5 (1): common-multiple clause for the finite family `a₁, …, a_k`, rendered as
`a : Fin k → ℤ`: an integer `m` is a common multiple of the family exactly when `aᵢ ∣ m` for all
`i = 1, …, k`. -/
theorem isCommonMultipleOf_fin_iff {k : ℕ} (a : Fin k → ℤ) (m : ℤ) :
    IsCommonMultipleOf Finset.univ a m ↔ ∀ i : Fin k, a i ∣ m := sorry

/-- Definition 1.3.5 (2): for the finite family `a₁, …, a_k`, rendered as `a : Fin k → ℤ`, an
integer `m` is a least common multiple of the family exactly when `m` is nonnegative, `aᵢ ∣ m`
for all `i = 1, …, k`, and `m` divides every common multiple of the family; uniqueness is
clause (5). -/
theorem isLeastCommonMultipleOf_fin_iff {k : ℕ} (a : Fin k → ℤ) (m : ℤ) :
    IsLeastCommonMultipleOf Finset.univ a m ↔
      0 ≤ m ∧ (∀ i : Fin k, a i ∣ m) ∧
        ∀ n : ℤ, (∀ i : Fin k, a i ∣ n) → m ∣ n := sorry

/-- The normalized lcm on the nonzero branch. -/
theorem isLeastCommonMultipleOf_finsetLcm {k : ℕ} (a : Fin k → ℤ)
    (ha : ∀ i : Fin k, a i ≠ 0) :
    IsLeastCommonMultipleOf Finset.univ a ((Finset.univ : Finset (Fin k)).lcm a) := sorry

/-- A zero member forces the least common multiple to be zero. -/
theorem isLeastCommonMultipleOf_zero_of_exists_eq_zero {k : ℕ} (hk : 0 < k)
    (a : Fin k → ℤ) (ha : ∃ i : Fin k, a i = 0) :
    IsLeastCommonMultipleOf Finset.univ a 0 := sorry

/-- Definition 1.3.5 (5): the least common multiple of the nonempty finite family
`a₁, …, a_k` exists and is unique, as stated through the family predicate: there is exactly one
integer `m` with `IsLeastCommonMultipleOf Finset.univ a m`. -/
theorem existsUnique_isLeastCommonMultipleOf {k : ℕ} (hk : 0 < k) (a : Fin k → ℤ) :
    ∃! m : ℤ, IsLeastCommonMultipleOf Finset.univ a m := sorry

/-- Definition 1.3.5 (6): the value of the family lcm in the nonzero branch: for a family
`a₁, …, a_k` with no zero member and a nonnegative integer `m`, `m` is the least common multiple
of the family exactly when `m = lcm(a₁, …, a_k)`, the normalized `Finset.lcm` of the family. -/
theorem isLeastCommonMultipleOf_iff_eq_finsetLcm {k : ℕ} (a : Fin k → ℤ)
    (ha : ∀ i : Fin k, a i ≠ 0) {m : ℤ} (h_nonneg : 0 ≤ m) :
    IsLeastCommonMultipleOf Finset.univ a m ↔ m = (Finset.univ : Finset (Fin k)).lcm a := sorry

/-- The unique nonnegative value when some member is zero. -/
theorem isLeastCommonMultipleOf_iff_eq_zero_of_exists_eq_zero {k : ℕ} (hk : 0 < k)
    (a : Fin k → ℤ) (ha : ∃ i : Fin k, a i = 0) {m : ℤ} (h_nonneg : 0 ≤ m) :
    IsLeastCommonMultipleOf Finset.univ a m ↔ m = 0 := sorry

/-- Definition 1.3.5 (8): compatibility with Definition 1.3.2: for distinct indices `i ≠ j`, an
integer `m` is the least common multiple of the two-element family `{i, j}` exactly when it is the
least common multiple of `a i` and `a j`. -/
theorem isLeastCommonMultipleOf_pair_iff {ι : Type u} {a : ι → ℤ} {i j : ι}
    [DecidableEq ι] (hij : i ≠ j) (m : ℤ) :
    IsLeastCommonMultipleOf ({i, j} : Finset ι) a m ↔ IsLeastCommonMultiple (a i) (a j) m := sorry

/-- The finite-valued formula for a nonzero family and positive candidate. -/
theorem isLeastCommonMultipleOf_iff_forall_padicValInt {k : ℕ} (hk : 0 < k)
    (a : Fin k → ℤ) (ha : ∀ i : Fin k, a i ≠ 0) {m : ℤ} (hm : 0 < m) :
    IsLeastCommonMultipleOf Finset.univ a m ↔
      ∀ p : ℕ, p.Prime →
        padicValInt p m =
          Finset.univ.sup' ⟨⟨0, hk⟩, Finset.mem_univ _⟩ (fun i ↦ padicValInt p (a i)) := sorry

/-- The maximum of the finite valuations for a nonzero family. -/
theorem padicValInt_finsetLcm {k : ℕ} (hk : 0 < k) (a : Fin k → ℤ)
    (ha : ∀ i : Fin k, a i ≠ 0) {p : ℕ} (hp : p.Prime) :
    padicValInt p ((Finset.univ : Finset (Fin k)).lcm a) =
      Finset.univ.sup' ⟨⟨0, hk⟩, Finset.mem_univ _⟩ (fun i ↦ padicValInt p (a i)) := sorry

/-- Canonical lcm for all finite families, including zero members. -/
theorem isLeastCommonMultipleOf_finsetLcm_all {k : ℕ} (a : Fin k → ℤ) :
    IsLeastCommonMultipleOf Finset.univ a (Finset.univ.lcm a) := by sorry

/-- The lcm of a nonempty family has the maximum extended valuation at each prime. -/
theorem emultiplicity_finsetLcm {k : ℕ} (hk : 0 < k) (a : Fin k → ℤ)
    {p : ℕ} (hp : p.Prime) :
    _root_.emultiplicity (p : ℤ) (Finset.univ.lcm a) =
      Finset.univ.sup' ⟨⟨0, hk⟩, Finset.mem_univ _⟩
        (fun i ↦ _root_.emultiplicity (p : ℤ) (a i)) := by sorry

/-- The prime-wise formula characterizes the nonnegative lcm, including zero. -/
theorem IsLeastCommonMultipleOf_iff_emultiplicity {k : ℕ} (hk : 0 < k)
    (a : Fin k → ℤ) (m : ℤ) (h : 0 ≤ m) :
    IsLeastCommonMultipleOf Finset.univ a m ↔
      ∀ p : ℕ, p.Prime → _root_.emultiplicity (p : ℤ) m =
        Finset.univ.sup' ⟨⟨0, hk⟩, Finset.mem_univ _⟩
          (fun i ↦ _root_.emultiplicity (p : ℤ) (a i)) := by sorry

end Int

end
