/-
Authors: Yankun Wang
-/

module

public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch6.Exercise_6_6_2_InvariantFactors
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch6.Theorem_6_6_2
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch6.Theorem_6_6_1
public import Mathlib.NumberTheory.PrimeCounting

/-! # Exercise 6.6.2: prime-power and invariant-factor presentations

Shoup Exercise 6.47. Each invariant factor is split into its coprime prime-power factors by
the Chinese remainder theorem. Conversely, the positive valuations of each prime are
sorted, with repetitions retained, and aligned at the largest invariant factor.
-/

@[expose] public section

universe u v w

namespace Ch6

def PrimePowerClassification {G : Type u} [AddCommGroup G] [Finite G] (_ : Nontrivial G) : Prop :=
  ∃ (ι : Type u) (_ : Fintype ι) (p e : ι → ℕ) (_ : PrimePowerFactorization p e),
    Nonempty (G ≃+ (∀ i : ι, ZMod (p i ^ e i)))

def InvariantFactorClassification {G : Type u} [AddCommGroup G] [Finite G] (_ : Nontrivial G) :
    Prop :=
  ∃ (t : ℕ) (m : Fin (t + 1) → ℕ), (∀ i, 1 < m i) ∧ InvariantFactorChain m ∧
    Nonempty (G ≃+ ((i : Fin (t + 1)) → ZMod (m i))) ∧
    AddMonoid.exponent G = m (Fin.last t)

theorem primePowerClassification_iff {G : Type u} [AddCommGroup G] [Finite G]
    (hnt : Nontrivial G) :
    PrimePowerClassification hnt ↔
      ∃ (ι : Type u) (_ : Fintype ι) (p e : ι → ℕ) (_ : PrimePowerFactorization p e),
        Nonempty (G ≃+ (∀ i : ι, ZMod (p i ^ e i))) :=
  Iff.rfl

theorem invariantFactorClassification_iff {G : Type u} [AddCommGroup G] [Finite G]
    (hnt : Nontrivial G) :
    InvariantFactorClassification hnt ↔
      ∃ (t : ℕ) (m : Fin (t + 1) → ℕ), (∀ i, 1 < m i) ∧ InvariantFactorChain m ∧
        Nonempty (G ≃+ ((i : Fin (t + 1)) → ZMod (m i))) ∧
        AddMonoid.exponent G = m (Fin.last t) :=
  Iff.rfl

theorem primePowerClassification_of {G : Type u} [AddCommGroup G] [Finite G]
    (hnt : Nontrivial G) {ι : Type u} [Fintype ι] {p e : ι → ℕ}
    (hpe : PrimePowerFactorization p e) (hG : Nonempty (G ≃+ (∀ i : ι, ZMod (p i ^ e i)))) :
    PrimePowerClassification hnt :=
  ⟨ι, inferInstance, p, e, hpe, hG⟩

theorem invariantFactorClassification_of_exponent {G : Type u} [AddCommGroup G] [Finite G]
    (hnt : Nontrivial G) : InvariantFactorClassification hnt :=
  finiteAbelian_invariantFactors_with_exponent hnt

/-- A label is a factor index together with one of its prime divisors. -/
def invariantFactorLabels {t : ℕ} (m : Fin (t + 1) → ℕ) : Type :=
  Σ i : Fin (t + 1), ↥((m i).factorization.support)

instance invariantFactorLabelsFintype {t : ℕ} (m : Fin (t + 1) → ℕ) :
    Fintype (invariantFactorLabels m) :=
  inferInstanceAs (Fintype (Σ i : Fin (t + 1), ↥((m i).factorization.support)))

def invariantFactorPrime {t : ℕ} (m : Fin (t + 1) → ℕ) (a : invariantFactorLabels m) : ℕ :=
  a.2.val

def invariantFactorExponent {t : ℕ} (m : Fin (t + 1) → ℕ) (a : invariantFactorLabels m) : ℕ :=
  (m a.1).factorization (invariantFactorPrime m a)

theorem invariantFactorFactorization {t : ℕ} (m : Fin (t + 1) → ℕ) (hmone : ∀ i, 1 < m i)
    (hm : InvariantFactorChain m) :
    PrimePowerFactorization (invariantFactorPrime m) (invariantFactorExponent m) :=
  sorry

def invariantFactorFamily {t : ℕ} (m : Fin (t + 1) → ℕ) (_ : ∀ i, 1 < m i)
    (_ : InvariantFactorChain m) (a : invariantFactorLabels m) : ℕ :=
  invariantFactorPrime m a ^ invariantFactorExponent m a

theorem invariantFactorFamily_apply {t : ℕ} {m : Fin (t + 1) → ℕ} (hmone : ∀ i, 1 < m i)
    (hm : InvariantFactorChain m) (a : invariantFactorLabels m) :
    invariantFactorFamily m hmone hm a = invariantFactorPrime m a ^ invariantFactorExponent m a :=
  rfl

theorem invariantFactorFamily_invariantFactor {t : ℕ} {m : Fin (t + 1) → ℕ}
    (hmone : ∀ i, 1 < m i) (hm : InvariantFactorChain m) :
    (∀ j : Fin (t + 1), invariantFactor (invariantFactorFamily m hmone hm) j.val = m j) ∧
      invariantFactorLength (invariantFactorFamily m hmone hm) = t :=
  sorry

theorem invariantFactorFamily_invariantFactor_apply {t : ℕ} {m : Fin (t + 1) → ℕ}
    (hmone : ∀ i, 1 < m i) (hm : InvariantFactorChain m) (j : Fin (t + 1)) :
    invariantFactor (invariantFactorFamily m hmone hm) j.val = m j :=
  (invariantFactorFamily_invariantFactor hmone hm).1 j

theorem invariantFactorLength_invariantFactorFamily {t : ℕ} {m : Fin (t + 1) → ℕ}
    (hmone : ∀ i, 1 < m i) (hm : InvariantFactorChain m) :
    invariantFactorLength (invariantFactorFamily m hmone hm) = t :=
  (invariantFactorFamily_invariantFactor hmone hm).2

/-- The CRT in each coordinate identifies the cyclic product with its prime-power product. -/
theorem invariantFactorFamily_product_equiv {t : ℕ} {m : Fin (t + 1) → ℕ}
    (hmone : ∀ i, 1 < m i) (hm : InvariantFactorChain m) :
    Nonempty ((∀ i : Fin (t + 1), ZMod (m i)) ≃+
      (∀ a : invariantFactorLabels m, ZMod (invariantFactorFamily m hmone hm a))) :=
  sorry

theorem invariantFactors_chain_and_one_lt {ι : Type v} [Fintype ι] [Nonempty ι] {p e : ι → ℕ}
    (_ : PrimePowerFactorization p e) :
    (∀ j, 1 < invariantFactors (fun i => p i ^ e i) j) ∧
      InvariantFactorChain (invariantFactors (fun i => p i ^ e i)) :=
  sorry

def IsInvariantFactorSequence {ι : Type v} [Fintype ι] {p e : ι → ℕ}
    (_ : PrimePowerFactorization p e)
    (m : Fin (invariantFactorLength (fun i => p i ^ e i) + 1) → ℕ) : Prop :=
  ∀ j, m j = invariantFactor (fun i => p i ^ e i) j.val

theorem isInvariantFactorSequence_iff {ι : Type v} [Fintype ι] {p e : ι → ℕ}
    (F : PrimePowerFactorization p e)
    (m : Fin (invariantFactorLength (fun i => p i ^ e i) + 1) → ℕ) :
    IsInvariantFactorSequence F m ↔ ∀ j, m j = invariantFactor (fun i => p i ^ e i) j.val :=
  Iff.rfl

theorem isInvariantFactorSequence_invariantFactor {ι : Type v} [Fintype ι] {p e : ι → ℕ}
    (F : PrimePowerFactorization p e)
    {m : Fin (invariantFactorLength (fun i => p i ^ e i) + 1) → ℕ} (hm : IsInvariantFactorSequence F m)
    (j : Fin (invariantFactorLength (fun i => p i ^ e i) + 1)) :
    invariantFactor (fun i => p i ^ e i) j.val = m j :=
  (hm j).symm

theorem primePowerFactorization_invariantFactors_exists {ι : Type v} [Fintype ι] [Nonempty ι]
    {p e : ι → ℕ} (F : PrimePowerFactorization p e) :
    ∃ m : Fin (invariantFactorLength (fun i => p i ^ e i) + 1) → ℕ,
      (∀ j, 1 < m j) ∧ InvariantFactorChain m ∧ IsInvariantFactorSequence F m :=
  ⟨invariantFactors (fun i => p i ^ e i), (invariantFactors_chain_and_one_lt F).1,
    (invariantFactors_chain_and_one_lt F).2, fun _ => rfl⟩

/-- The cyclic product is preserved in the opposite direction by regrouping coprime factors. -/
theorem primePowerFactorization_invariantFactors_equiv {ι : Type v} [Fintype ι] [Nonempty ι]
    {p e : ι → ℕ} (_ : PrimePowerFactorization p e) :
    Nonempty ((∀ i : ι, ZMod (p i ^ e i)) ≃+
      (∀ j : Fin (invariantFactorLength (fun i => p i ^ e i) + 1),
        ZMod (invariantFactors (fun i => p i ^ e i) j))) :=
  sorry

/-- The recovered prime-power family agrees up to reindexing, including repeated factors. -/
theorem primePowerFactorization_recover {ι : Type v} [Fintype ι] [Nonempty ι] {p e : ι → ℕ}
    (F : PrimePowerFactorization p e) :
    let m := invariantFactors (fun i => p i ^ e i)
    ∃ σ : invariantFactorLabels m ≃ ι,
      (∀ a, invariantFactorPrime m a = p (σ a)) ∧
      (∀ a, invariantFactorExponent m a = e (σ a)) :=
  sorry

theorem primePowerFactorization_recover_of_invariantFactors {ι : Type v} {κ : Type w}
    [Fintype ι] [Fintype κ] [Nonempty ι] [Nonempty κ]
    {p e : ι → ℕ} {q f : κ → ℕ} (F : PrimePowerFactorization p e) (F' : PrimePowerFactorization q f)
    (h : List.ofFn (invariantFactors (fun i => p i ^ e i)) =
      List.ofFn (invariantFactors (fun i => q i ^ f i))) :
    ∃ σ : κ ≃ ι, (∀ j, p (σ j) = q j) ∧ ∀ j, e (σ j) = f j :=
  sorry

theorem primePowerClassification_iff_invariantFactorClassification {G : Type u} [AddCommGroup G]
    [Finite G] (hnt : Nontrivial G) :
    PrimePowerClassification hnt ↔ InvariantFactorClassification hnt :=
  sorry

theorem primePowerClassification_imp_invariantFactorClassification {G : Type u}
    [AddCommGroup G] [Finite G] (hnt : Nontrivial G) :
    PrimePowerClassification hnt → InvariantFactorClassification hnt :=
  (primePowerClassification_iff_invariantFactorClassification hnt).mp

theorem invariantFactorClassification_imp_primePowerClassification {G : Type u}
    [AddCommGroup G] [Finite G] (hnt : Nontrivial G) :
    InvariantFactorClassification hnt → PrimePowerClassification hnt :=
  (primePowerClassification_iff_invariantFactorClassification hnt).mpr

end Ch6
end
