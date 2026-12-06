/-
Authors: Yankun Wang
-/

module

public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch20.Definition_20_5_9_OmegaCount
public import Mathlib.Data.Nat.Find
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic

/-!
# The pair indicators `δᵢⱼ` and the pair indices `Lᵢⱼ` of the EDF analysis

Reusable foundation for `Ch20/Definition_20_5_10.lean` (source Definition 20.5.10, inside the
proof of Theorem 20.7, Shoup, *A Computational Introduction to Number Theory and Algebra*).

Throughout, `f₁, …, f_r` are the (distinct, monic, irreducible) factors of `f` and `Hₙ` is the
value of the block family at the start of iteration `n` of Algorithm EDF. The source defines:

* `δᵢⱼ(h) := 1` if `fᵢ ∣ h` and `fⱼ ∣ h`, and `0` otherwise (for polynomial `h`);
* `Lᵢⱼ` to be the largest `n` with `1 ≤ n ≤ L` such that `fᵢ ∣ h` and `fⱼ ∣ h` for some `h ∈ Hₙ`.

Both are concrete `ℕ`-valued data. Iteration `n` (`1 ≤ n ≤ L`) is represented by the `Fin L`
index `n - 1`, i.e. `H ⟨n - 1, _⟩` is the source block `Hₙ`, and `Lᵢⱼ` is computed from the
bounded maximum `Nat.findGreatest` over `Fin L` positions, so that `Lᵢⱼ = 0` means "no iteration
`1 ≤ n ≤ L` has a witness" (and `L = 0` gives `0` for all pairs).

The companion API gives the defining normal forms (`factorSplitIndicator_apply`,
`factorSplitIndicator_eq_one_iff`, `factorSplitIndicator_eq_zero_iff`), the maximality and
attainability specification of `Lᵢⱼ` (`factorPairIndex_spec`, `factorPairIndex_eq_zero_iff`,
`factorPairIndex_pos_iff`, `factorPairIndex_le`), and the sum identities behind the source
equality `S = Σᵢⱼ Lᵢⱼ` (`sum_factorSplitIndicator_eq_sum_omegaFactors`,
`sum_factorSplitIndicator_eq_omegaSqSum`, `sum_factorSplitIndicator_comm`,
`omegaStepCount_eq_sum_factorPairIndex`).
-/

open Polynomial

public section

namespace EdFComplexity

/-- A decidable instance for divisibility in any ring, obtained from classical decidability of the
`Prop` `fs i ∣ h ∧ fs j ∣ h`; it is noncomputable. -/
noncomputable instance instDecidableDvdPolynomial {R : Type u} [CommRing R] {r : ℕ}
    (fs : Fin r → R[X]) {i j : Fin r} :
    DecidablePred (fun h : R[X] => fs i ∣ h ∧ fs j ∣ h) :=
  fun _ => Classical.dec _

/-- A decidable instance for "the listed factor `fᵢ` divides `h`", used in the filter counting the
listed factors of `h`. -/
noncomputable instance instDecidableDvdFactorOfPolynomial {R : Type u} [CommRing R] {r : ℕ}
    (fs : Fin r → R[X]) (h : R[X]) :
    DecidablePred (fun i : Fin r => fs i ∣ h) :=
  fun _ => Classical.dec _

/-- The number of listed factors of `f` that divide the polynomial `h`. -/
noncomputable def divisorFactorCount (R : Type u) [CommRing R] {r : ℕ} (fs : Fin r → R[X])
    (h : R[X]) : ℕ :=
  (Finset.univ.filter fun i => fs i ∣ h).card

/-- The number of listed factors dividing `h` is the cardinality of the filtered index set. -/
theorem divisorFactorCount_apply (R : Type u) [CommRing R] {r : ℕ} (fs : Fin r → R[X])
    (h : R[X]) :
    divisorFactorCount R fs h = (Finset.univ.filter fun i => fs i ∣ h).card :=
  sorry

/-- The number of listed factors dividing `h` is at most the length `r` of the factor list. -/
theorem divisorFactorCount_le (R : Type u) [CommRing R] {r : ℕ} (fs : Fin r → R[X])
    (h : R[X]) :
    divisorFactorCount R fs h ≤ r :=
  sorry

/-- If all listed factors divide `h`, then the number of listed factors dividing `h` is `r`. -/
theorem divisorFactorCount_eq_of_forall_dvd (R : Type u) [CommRing R] {r : ℕ} (fs : Fin r → R[X])
    (h : R[X]) (hfs : ∀ k : Fin r, fs k ∣ h) :
    divisorFactorCount R fs h = r :=
  sorry

/-- Definition 20.5.10: the indicator `δᵢⱼ(h)`, equal to `1` when both listed factors `fᵢ` and
`fⱼ` divide `h`, and `0` otherwise. -/
noncomputable def factorSplitIndicator (R : Type u) [CommRing R] [IsDomain R]
    [UniqueFactorizationMonoid R] {r : ℕ} (fs : Fin r → R[X]) (i j : Fin r) (h : R[X]) : ℕ :=
  if fs i ∣ h ∧ fs j ∣ h then 1 else 0

/-- The defining normal form of `δᵢⱼ`. -/
theorem factorSplitIndicator_apply (R : Type u) [CommRing R] [IsDomain R]
    [UniqueFactorizationMonoid R] {r : ℕ} (fs : Fin r → R[X]) (i j : Fin r) (h : R[X]) :
    factorSplitIndicator R fs i j h = if fs i ∣ h ∧ fs j ∣ h then 1 else 0 :=
  sorry

/-- `δᵢⱼ(h) = 1` exactly when both `fᵢ` and `fⱼ` divide `h`. -/
theorem factorSplitIndicator_eq_one_iff (R : Type u) [CommRing R] [IsDomain R]
    [UniqueFactorizationMonoid R] {r : ℕ} (fs : Fin r → R[X]) (i j : Fin r) (h : R[X]) :
    factorSplitIndicator R fs i j h = 1 ↔ fs i ∣ h ∧ fs j ∣ h :=
  sorry

/-- `δᵢⱼ(h) = 0` exactly when at least one of `fᵢ`, `fⱼ` fails to divide `h`. -/
theorem factorSplitIndicator_eq_zero_iff (R : Type u) [CommRing R] [IsDomain R]
    [UniqueFactorizationMonoid R] {r : ℕ} (fs : Fin r → R[X]) (i j : Fin r) (h : R[X]) :
    factorSplitIndicator R fs i j h = 0 ↔ ¬(fs i ∣ h ∧ fs j ∣ h) :=
  sorry

/-- The indicator `δᵢⱼ` is symmetric in `i` and `j`. -/
theorem factorSplitIndicator_comm (R : Type u) [CommRing R] [IsDomain R]
    [UniqueFactorizationMonoid R] {r : ℕ} (fs : Fin r → R[X]) (i j : Fin r) (h : R[X]) :
    factorSplitIndicator R fs i j h = factorSplitIndicator R fs j i h :=
  sorry

/-- The individual term of the source's step count: when `h` has as many listed factors dividing it
as its irreducible-factor count, the double sum `Σᵢ Σⱼ δᵢⱼ(h)` is `ω(h)²`. -/
theorem sum_factorSplitIndicator_eq_sum_omegaFactors (R : Type u) [CommRing R] [IsDomain R]
    [UniqueFactorizationMonoid R] {r : ℕ} (fs : Fin r → R[X]) (h : R[X])
    (homega : omegaFactors R h = divisorFactorCount R fs h) :
    (∑ i : Fin r, ∑ j : Fin r, factorSplitIndicator R fs i j h) = (omegaFactors R h) ^ 2 :=
  sorry

/-- Over one block `H`, the double sum of the indicators `Σ_{h ∈ H} Σᵢ Σⱼ δᵢⱼ(h)` agrees with
the source quantity `Σ_{h ∈ H} ω(h)²`. -/
theorem sum_factorSplitIndicator_eq_omegaSqSum (R : Type u) [CommRing R] [IsDomain R]
    [UniqueFactorizationMonoid R] {r : ℕ} (fs : Fin r → R[X]) (H : Finset R[X])
    (hcount : ∀ h ∈ H, omegaFactors R h = divisorFactorCount R fs h) :
    (∑ h ∈ H, ∑ i : Fin r, ∑ j : Fin r, factorSplitIndicator R fs i j h) = omegaSqSum R H :=
  sorry

/-- The triple sum of the indicators over the iterations `n`, the block elements `h ∈ Hₙ`, and the
factor pairs `(i, j)`; this is the middle term of the source chain of equalities. -/
noncomputable def factorSplitTripleSum (R : Type u) [CommRing R] [IsDomain R]
    [UniqueFactorizationMonoid R] {r : ℕ} (L : ℕ) (H : Fin L → Finset R[X])
    (fs : Fin r → R[X]) : ℕ :=
  ∑ n : Fin L, ∑ h ∈ H n, ∑ i : Fin r, ∑ j : Fin r, factorSplitIndicator R fs i j h

/-- The triple sum of the indicators in its defining expanded form. -/
theorem factorSplitTripleSum_apply (R : Type u) [CommRing R] [IsDomain R]
    [UniqueFactorizationMonoid R] {r : ℕ} (L : ℕ) (H : Fin L → Finset R[X])
    (fs : Fin r → R[X]) :
    factorSplitTripleSum R L H fs =
      ∑ n : Fin L, ∑ h ∈ H n, ∑ i : Fin r, ∑ j : Fin r, factorSplitIndicator R fs i j h :=
  sorry

/-- The triple sum of the indicators is the step count `S`, i.e. the source equality
`Σₙ Σ_{h ∈ Hₙ} Σ_{i,j} δᵢⱼ(h) = Σₙ Σ_{h ∈ Hₙ} ω(h)²`. -/
theorem factorSplitTripleSum_eq_omegaStepCount (R : Type u) [CommRing R] [IsDomain R]
    [UniqueFactorizationMonoid R] {r : ℕ} (L : ℕ) (H : Fin L → Finset R[X])
    (fs : Fin r → R[X])
    (hcount : ∀ (n : Fin L) (h : R[X]), h ∈ H n →
      omegaFactors R h = divisorFactorCount R fs h) :
    factorSplitTripleSum R L H fs = omegaStepCount R L H :=
  sorry

/-- The source's exchange of sums: summing `δᵢⱼ(h)` first over the iterations and block elements,
then over the factor pairs, gives the same total as summing first over the factor pairs. -/
theorem sum_factorSplitIndicator_comm (R : Type u) [CommRing R] [IsDomain R]
    [UniqueFactorizationMonoid R] {r : ℕ} (L : ℕ) (H : Fin L → Finset R[X])
    (fs : Fin r → R[X]) :
    (∑ n : Fin L, ∑ h ∈ H n, ∑ i : Fin r, ∑ j : Fin r, factorSplitIndicator R fs i j h) =
      ∑ i : Fin r, ∑ j : Fin r, ∑ n : Fin L, ∑ h ∈ H n,
        factorSplitIndicator R fs i j h :=
  sorry

/-- The witness predicate for `Lᵢⱼ`: the block `H n` contains an element divisible by both `fᵢ`
and `fⱼ`. On `Fin L` positions, `n.val + 1` is the source iteration `n + 1`. -/
noncomputable def factorPairWitness (R : Type u) [CommRing R] [IsDomain R]
    [UniqueFactorizationMonoid R] {r : ℕ} {L : ℕ} (H : Fin L → Finset R[X])
    (fs : Fin r → R[X]) (i j : Fin r) (n : Fin L) : Prop :=
  ∃ h ∈ H n, fs i ∣ h ∧ fs j ∣ h

/-- The witness predicate of `Lᵢⱼ` in its defining form. -/
theorem factorPairWitness_apply (R : Type u) [CommRing R] [IsDomain R]
    [UniqueFactorizationMonoid R] {r L : ℕ} (H : Fin L → Finset R[X])
    (fs : Fin r → R[X]) (i j : Fin r) (n : Fin L) :
    factorPairWitness R H fs i j n ↔
      ∃ h ∈ H n, fs i ∣ h ∧ fs j ∣ h :=
  sorry

/-- The witness predicate is decidable: it is the block membership of a pair-divisible element. -/
noncomputable instance factorPairWitness.instDecidable (R : Type u) [CommRing R] [IsDomain R]
    [UniqueFactorizationMonoid R] {r L : ℕ} (H : Fin L → Finset R[X])
    (fs : Fin r → R[X]) (i j : Fin r) : DecidablePred (factorPairWitness R H fs i j) :=
  fun _ => Classical.dec _

/-- The decidable instance for the predicate of the bounded maximum `Nat.findGreatest` defining
`Lᵢⱼ`; it is obtained from classical decidability. -/
noncomputable def factorPairPred (R : Type u) [CommRing R] [IsDomain R]
    [UniqueFactorizationMonoid R] {r : ℕ} (L : ℕ) (H : Fin L → Finset R[X])
    (fs : Fin r → R[X]) (i j : Fin r) (n : ℕ) : Prop :=
  ∃ e : Fin L, e.val + 1 = n ∧ factorPairWitness R H fs i j e

/-- The witness predicate of `Lᵢⱼ` in its defining form. -/
theorem factorPairPred_apply (R : Type u) [CommRing R] [IsDomain R]
    [UniqueFactorizationMonoid R] {r : ℕ} (L : ℕ) (H : Fin L → Finset R[X])
    (fs : Fin r → R[X]) (i j : Fin r) (n : ℕ) :
    factorPairPred R L H fs i j n ↔
      ∃ e : Fin L, e.val + 1 = n ∧ factorPairWitness R H fs i j e :=
  sorry

/-- The predicate of `Lᵢⱼ`'s bounded maximum is decidable, as it is obtained from classical
decidability of the witness predicate. -/
noncomputable instance factorPairPred.instDecidable (R : Type u) [CommRing R] [IsDomain R]
    [UniqueFactorizationMonoid R] {r L : ℕ} (H : Fin L → Finset R[X])
    (fs : Fin r → R[X]) (i j : Fin r) :
    DecidablePred (factorPairPred R L H fs i j) :=
  fun _ => Classical.dec _

/-- Definition 20.5.10: the pair index `Lᵢⱼ`, the largest iteration index `n` with `1 ≤ n ≤ L`
such that some `h ∈ Hₙ` is divisible by both `fᵢ` and `fⱼ`, with value `0` when no such iteration
exists. In this representation `Lᵢⱼ = d` means that source iteration `d` is the largest witness
iteration, and the source block `Hₙ` is `H ⟨n - 1, _⟩`. -/
noncomputable def factorPairIndex (R : Type u) [CommRing R] [IsDomain R]
    [UniqueFactorizationMonoid R] {r : ℕ} (L : ℕ) (H : Fin L → Finset R[X])
    (fs : Fin r → R[X]) (i j : Fin r) : ℕ :=
  if _ : (∃ n : Fin L, factorPairWitness R H fs i j n) then
    Nat.findGreatest (factorPairPred R L H fs i j) L
  else 0

/-- The defining normal form of `Lᵢⱼ`: a bounded maximum of the witness predicate, or `0` when no
iteration carries a witness. -/
theorem factorPairIndex_apply (R : Type u) [CommRing R] [IsDomain R]
    [UniqueFactorizationMonoid R] {r : ℕ} (L : ℕ) (H : Fin L → Finset R[X])
    (fs : Fin r → R[X]) (i j : Fin r) :
    factorPairIndex R L H fs i j =
      if h : (∃ n : Fin L, factorPairWitness R H fs i j n) then
        Nat.findGreatest (factorPairPred R L H fs i j) L
      else 0 :=
  sorry

/-- The `Fin L` index of the source iteration `Lᵢⱼ` (`Lᵢⱼ - 1`) as an optional index, used to
state the witness clause of `factorPairIndex_spec`; it is `some ⟨Lᵢⱼ - 1, _⟩` exactly when
`Lᵢⱼ - 1 < L`, which holds under the side condition `0 < Lᵢⱼ ≤ L`, where it agrees with the source
iteration `Lᵢⱼ`. -/
noncomputable def factorPairIndexPosIndex (R : Type u) [CommRing R] [IsDomain R]
    [UniqueFactorizationMonoid R] {r : ℕ} (L : ℕ) (H : Fin L → Finset R[X])
    (fs : Fin r → R[X]) (i j : Fin r) : Option (Fin L) :=
  if h : 0 < factorPairIndex R L H fs i j ∧ factorPairIndex R L H fs i j - 1 < L then
    some ⟨factorPairIndex R L H fs i j - 1, h.2⟩
  else none

/-- Specification of `Lᵢⱼ`: it is at most `L`; when it is nonzero, source iteration `Lᵢⱼ` (the
`Fin L` index `Lᵢⱼ - 1`, exposed by `factorPairIndexPosIndex`) carries a pair-divisible element;
and `Lᵢⱼ` bounds every witness iteration from above. In particular `Lᵢⱼ` is the largest `n` with
`1 ≤ n ≤ L` carrying a witness. -/
theorem factorPairIndex_spec (R : Type u) [CommRing R] [IsDomain R]
    [UniqueFactorizationMonoid R] {r : ℕ} (L : ℕ) (H : Fin L → Finset R[X])
    (fs : Fin r → R[X]) (i j : Fin r) :
    factorPairIndex R L H fs i j ≤ L ∧
      (0 < factorPairIndex R L H fs i j →
        ∃ e : Fin L, factorPairIndexPosIndex R L H fs i j = some e ∧
          ∃ h ∈ H e, fs i ∣ h ∧ fs j ∣ h) ∧
      (∀ (n : Fin L) (h : R[X]), h ∈ H n → fs i ∣ h ∧ fs j ∣ h →
        n.val + 1 ≤ factorPairIndex R L H fs i j) :=
  sorry

/-- `Lᵢⱼ = 0` exactly when no iteration `1 ≤ n ≤ L` carries an element divisible by both `fᵢ` and
`fⱼ`. -/
theorem factorPairIndex_eq_zero_iff (R : Type u) [CommRing R] [IsDomain R]
    [UniqueFactorizationMonoid R] {r : ℕ} (L : ℕ) (H : Fin L → Finset R[X])
    (fs : Fin r → R[X]) (i j : Fin r) :
    factorPairIndex R L H fs i j = 0 ↔
      ∀ (n : Fin L) (h : R[X]), h ∈ H n → ¬(fs i ∣ h ∧ fs j ∣ h) :=
  sorry

/-- `Lᵢⱼ > 0` exactly when some iteration `1 ≤ n ≤ L` carries an element divisible by both `fᵢ`
and `fⱼ`. -/
theorem factorPairIndex_pos_iff (R : Type u) [CommRing R] [IsDomain R]
    [UniqueFactorizationMonoid R] {r : ℕ} (L : ℕ) (H : Fin L → Finset R[X])
    (fs : Fin r → R[X]) (i j : Fin r) :
    0 < factorPairIndex R L H fs i j ↔
      ∃ (n : Fin L) (h : R[X]), h ∈ H n ∧ fs i ∣ h ∧ fs j ∣ h :=
  sorry

/-- Each `Lᵢⱼ` is at most the run length `L`, the per-pair bound behind the expectation estimate of
Theorem 20.7. -/
theorem factorPairIndex_le (R : Type u) [CommRing R] [IsDomain R]
    [UniqueFactorizationMonoid R] {r : ℕ} (L : ℕ) (H : Fin L → Finset R[X])
    (fs : Fin r → R[X]) (i j : Fin r) :
    factorPairIndex R L H fs i j ≤ L :=
  sorry

/-- A factor occupies at most one block per round. Later blocks divide
an earlier block, so a pair's common-block witnesses form an initial segment. -/
def RefiningFactorBlocks (R : Type u) [CommRing R] {r L : ℕ}
    (H : Fin L → Finset R[X]) (fs : Fin r → R[X]) : Prop :=
  (∀ n i a b, a ∈ H n → b ∈ H n → fs i ∣ a → fs i ∣ b → a = b) ∧
  ∀ (n m : Fin L), n ≤ m → ∀ b ∈ H m, ∃ a ∈ H n, b ∣ a

/-- Definition 20.5.10: the identity `S = Σᵢⱼ Lᵢⱼ` of the step count and the pair indices, obtained
by exchanging the iterated sums in `S = Σₙ Σ_{h ∈ Hₙ} Σ_{i,j} δᵢⱼ(h)`, under the assumption that
each block element has its irreducible-factor count equal to the number of listed factors dividing
it (`fs` enumerates the factors `f₁, …, f_r` of `f`). -/
theorem omegaStepCount_eq_sum_factorPairIndex (R : Type u) [CommRing R] [IsDomain R]
    [UniqueFactorizationMonoid R] {r : ℕ} (L : ℕ) (H : Fin L → Finset R[X])
    (fs : Fin r → R[X]) (hrefine : RefiningFactorBlocks R H fs)
    (hcount : ∀ (n : Fin L) (h : R[X]), h ∈ H n →
      omegaFactors R h = divisorFactorCount R fs h) :
    omegaStepCount R L H = ∑ i : Fin r, ∑ j : Fin r, factorPairIndex R L H fs i j :=
  sorry

end EdFComplexity
