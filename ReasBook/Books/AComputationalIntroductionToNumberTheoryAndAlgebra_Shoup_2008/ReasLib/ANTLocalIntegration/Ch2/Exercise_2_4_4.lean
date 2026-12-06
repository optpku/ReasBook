/-
Authors: Yankun Wang
-/

module

public import Mathlib.NumberTheory.Padics.PadicVal.Basic
public import Mathlib.Data.Int.ModEq
public import Mathlib.Data.Nat.Prime.Basic
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch1.Remark_1_3_1
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch2.Remark_2_4_1

/-!
# Exercise 2.4.4: prescribed `p`-adic valuations at distinct primes

The source states: for each prime `p`, let `ν_p` be defined as in §1.3; let `p₁, …, pᵣ` be
distinct primes, `a₁, …, aᵣ` arbitrary integers, and `e₁, …, eᵣ` arbitrary nonnegative integers.
Then there exists an integer `a` with `ν_{pᵢ} (a - aᵢ) = eᵢ` for `i = 1, …, r`.

Here the §1.3 valuation `ν_p` on integers is mathlib's `padicValInt p : ℤ → ℕ`, whose API and
factorization dictionary were established in `Ch1.Remark_1_3_1` (`Int.padicValInt_mul`,
`Int.padicValInt_eq_factorization`). The finite family `i = 1, …, r` is carried by an index type
`ι` with a `Finset t`, mirroring the chapter's Chinese-remainder idiom in `Ch2.Remark_2_4_1` and
`Ch2.Theorem_2_4_1`; the primes are `p i`, the target integers are `aFam i : ℤ`, and the requested
exponents are `e i : ℕ`.

The system of prescribed valuations is the transparent `∀`-indexed predicate
`IsPrescribedPadicVals`, and the source assertion is the labeled theorem
`exists_prescribedPadicVals`. The exact-valuation content is made explicit through divisibility via
`padicValInt_sub_eq_iff` (valuation `e` means `p^e ∣ a - aᵢ` but `p^{e+1} ∤ a - aᵢ`, with
`a - aᵢ ≠ 0`), which is the form on which the constructive argument rests;
`exists_prescribedPadicVals_dvd` records that reading and `prescribedPadicVals_modEq` shows that the
stronger source condition implies the canonical congruence system `a ≡ aᵢ [ZMOD pᵢ^{eᵢ}]`
underlying `Nat.chineseRemainderOfFinset`.

Note on `ν_p (0)`: mathlib sets `padicValInt p 0 = 0`, whereas the source's §1.3 `ν_p` is defined on
non-zero integers (with `ν_p (0) = ∞`). The main statement uses `padicValInt` directly, and the spec
lemma `padicValInt_sub_eq_iff` records the intended non-zero/non-divisibility reading so the source
meaning is recoverable.
-/

public section

universe u

/-- The source's system of prescribed valuations `ν_{pᵢ} (a - aᵢ) = eᵢ` for `i = 1, …, r`: the
candidate integer `a : ℤ` has `p`-adic valuation exactly `e i` at the prime `p i` offset by the
target integer `aFam i`, for every index `i ∈ t`. This is the transparent hypothesis form of the
system, kept as a `∀`-indexed predicate so that later items may assume "`a` realizes the prescribed
valuations" and rewrite it index by index with `isPrescribedPadicVals_iff`. -/
-- The source extends the valuation at zero to infinity. Mathlib's natural-valued
-- valuation is used here only on nonzero differences.
def IsPrescribedPadicVals {ι : Type u} (p : ι → ℕ) (t : Finset ι) (aFam : ι → ℤ)
    (e : ι → ℕ) (a : ℤ) : Prop :=
  ∀ i ∈ t, a - aFam i ≠ 0 ∧ padicValInt (p i) (a - aFam i) = e i

/-- Unfolding of `IsPrescribedPadicVals`: an integer `a` realizes the valuations prescribed by the
prime family `p`, the target integers `aFam`, and the exponents `e` exactly when
`padicValInt (p i) (a - aFam i) = e i` for every index `i ∈ t`. -/
theorem isPrescribedPadicVals_iff {ι : Type u} {p : ι → ℕ} {t : Finset ι} {aFam : ι → ℤ}
    {e : ι → ℕ} {a : ℤ} :
    IsPrescribedPadicVals p t aFam e a ↔ ∀ i ∈ t, a - aFam i ≠ 0 ∧ padicValInt (p i) (a - aFam i) = e i :=
  sorry

/-- Core semantic dictionary for the source's `ν_p`: for a prime `p` and an offset with
`a - a₀ ≠ 0`, the exact-valuation condition `ν_p (a - a₀) = e` is equivalent to the pair of
divisibility statements `p^e ∣ (a - a₀)` and `¬ p^{e+1} ∣ (a - a₀)`. The first is the divisibility
read of `ν ≥ e` (`padicValInt_dvd_iff`), the second rules out a larger valuation, together pinning
the valuation to `e`; the explicit non-vanishing hypothesis records the source's §1.3 convention
that `ν_p` is defined on non-zero integers. -/
theorem padicValInt_sub_eq_iff {p : ℕ} (hp : p.Prime) {e : ℕ} {a a₀ : ℤ}
    (h : a - a₀ ≠ 0) :
    padicValInt p (a - a₀) = e ↔
      (p : ℤ) ^ e ∣ (a - a₀) ∧ ¬ (p : ℤ) ^ (e + 1) ∣ (a - a₀) :=
  sorry

/-- Exercise 2.4.4: let `p i` for `i ∈ t` be distinct primes, let `aFam i` be arbitrary integers,
and let `e i` be arbitrary nonnegative exponents. Then there exists an integer `a` such that
`ν_{p i} (a - aFam i) = e i` for every `i ∈ t`, where `ν_p` is the §1.3 valuation on integers
(mathlib's `padicValInt`). The witness is produced by the Chinese remainder theorem applied to the
prime-power moduli `(p i)^{e i}`, whose pairwise coprimality follows from the distinctness of the
primes via `pairwiseCoprime_pow_of_distinct_primes`. -/
theorem exists_prescribedPadicVals {ι : Type u} (p : ι → ℕ) (t : Finset ι) (aFam : ι → ℤ)
    (e : ι → ℕ) (hp : ∀ i ∈ t, (p i).Prime)
    (hpair : Set.Pairwise t (fun i j ↦ p i ≠ p j)) :
    ∃ a : ℤ, IsPrescribedPadicVals p t aFam e a :=
  sorry

/-- Divisibility form of Exercise 2.4.4: under the same hypotheses there exists an integer `a` such
that for every `i ∈ t` the offset `a - aFam i` is non-zero, divisible by `(p i)^{e i}` but not by
`(p i)^{e i + 1}`. This is the exact-valuation content of the source assertion re-expressed through
`padicValInt_sub_eq_iff`, and it is the form closest to the constructive Chinese-remainder
argument — the congruence `a ≡ aFam i [ZMOD (p i)^{e i}]` supplies divisibility, and a chosen
representative supplies the failure of divisibility by the next power. -/
theorem exists_prescribedPadicVals_dvd {ι : Type u} (p : ι → ℕ) (t : Finset ι) (aFam : ι → ℤ)
    (e : ι → ℕ) (hp : ∀ i ∈ t, (p i).Prime)
    (hpair : Set.Pairwise t (fun i j ↦ p i ≠ p j)) :
    ∃ a : ℤ, ∀ i ∈ t,
      a - aFam i ≠ 0 ∧ (p i : ℤ) ^ e i ∣ (a - aFam i) ∧
        ¬ (p i : ℤ) ^ (e i + 1) ∣ (a - aFam i) :=
  sorry

/-- Derived setup for the canonical Chinese remainder theorem: the prime-power moduli
`(p i)^{e i}` of distinct primes `p i` are pairwise coprime over `t`
(`Set.Pairwise t (Function.onFun Nat.Coprime fun i ↦ (p i)^{e i})`). This transports the source's
"distinct primes" hypothesis into the form consumed by `Nat.chineseRemainderOfFinset` and
`ZMod.chineseRemainder`, anchored by `Nat.coprime_pow_primes`. -/
theorem pairwiseCoprime_pow_of_distinct_primes {ι : Type u} {p : ι → ℕ} {t : Finset ι}
    {e : ι → ℕ} (hp : ∀ i ∈ t, (p i).Prime)
    (hpair : Set.Pairwise t (fun i j ↦ p i ≠ p j)) :
    Set.Pairwise t (Function.onFun Nat.Coprime fun i ↦ (p i) ^ (e i)) :=
  sorry

/-- Bridge/view of Exercise 2.4.4 to the canonical congruence system: if `a` realizes the prescribed
valuations at the distinct primes `p i` with exponents `e i`, then `a` is congruent to `aFam i`
modulo `(p i)^{e i}` for every `i ∈ t`. Thus the source's stronger exact-valuation conclusion
implies the congruence system of `Ch2.Theorem_2_4_1` / `Nat.chineseRemainderOfFinset`, which is the
weaker half of the source statement. -/
theorem prescribedPadicVals_modEq {ι : Type u} {p : ι → ℕ} {t : Finset ι} {aFam : ι → ℤ}
    {e : ι → ℕ} {a : ℤ} (hp : ∀ i ∈ t, (p i).Prime)
    (ha : IsPrescribedPadicVals p t aFam e a) :
    ∀ i ∈ t, a ≡ aFam i [ZMOD (p i) ^ (e i)] :=
  sorry

-- Canonical mathlib/project owners underlying this item: the §1.3 `p`-adic valuation on `ℤ`, its
-- divisibility dictionary, the factorization bridge, the finite-family Chinese remainder producer,
-- and the pairwise-coprimality-of-prime-powers lemma used to feed it.
#check padicValInt
#check padicValInt_dvd_iff
#check padicValInt_dvd
#check Nat.chineseRemainderOfFinset
#check Nat.coprime_pow_primes
#check Int.ModEq
#check Int.modEq_zero_iff_dvd
#check Int.padicValInt_eq_factorization
#check Int.padicValInt_mul

end
