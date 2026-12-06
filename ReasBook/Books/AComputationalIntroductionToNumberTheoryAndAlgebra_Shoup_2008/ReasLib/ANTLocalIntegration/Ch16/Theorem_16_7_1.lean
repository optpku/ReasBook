/-
Authors: Yankun Wang
-/

module

public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch16.Theorem_16_7_1_NormalizedFactorization
import Mathlib.Data.Multiset.Bind

/-!
# Theorem 16.7.1: unique factorization into monic irreducibles over a field

Source (Shoup, Theorem 16.7.1, whose body calls it Theorem 16.11): every nonzero polynomial
`f ∈ F[X]` over a field `F` can be written as
`f = c · p₁^{e₁} ⋯ pᵣ^{eᵣ}` with `c ∈ Fˣ`, `p₁, …, pᵣ` distinct monic irreducibles and positive
exponents `e₁, …, eᵣ`, and this expression is unique up to reordering of the irreducibles.

Mathlib owns the canonical unordered factorization `UniqueFactorizationMonoid.normalizedFactors f`
and the identity `C f.leadingCoeff * (normalizedFactors f).prod = f`. The labeled statements below
spell out existence in the source's distinct-factors form and uniqueness through equality of the
canonical factor multisets together with their multiplicities.
-/

open Polynomial UniqueFactorizationMonoid

public section

variable {F : Type u} [Field F]

/-- Theorem 16.7.1 (1): every nonzero polynomial `f ∈ F[X]` factors as
`f = C f.leadingCoeff * ∏ pᵢ^{eᵢ}`, where the `pᵢ` are distinct monic irreducible polynomials with
positive exponents; the constant `C f.leadingCoeff` lies in the image of `Fˣ`. The multiset `s` holds
exponent pairs, and `NormalizedFactorsEntry.factors s` is `Nodup`, expressing distinctness. -/
theorem exists_monic_irreducible_factorization (f : Polynomial F) (hf : f ≠ 0) :
    ∃ s : Multiset (Polynomial F × ℕ),
      (NormalizedFactorsEntry.factors s).Nodup ∧
        (∀ p ∈ s, NormalizedMonicFactorization f p) ∧
          C f.leadingCoeff * (s.map fun p ↦ p.1 ^ p.2).prod = f := by
  classical
  obtain ⟨hn,hm⟩ := canonical_normalizedFactorsEntry f hf
  exact ⟨NormalizedFactorsEntry.canonical f, hn, hm, canonical_normalizedFactorsEntry_prod f hf⟩

private def expanded (s : Multiset (F[X] × ℕ)) : Multiset F[X] :=
  s.bind fun p => Multiset.replicate p.2 p.1

private theorem expanded_count [DecidableEq F] {s : Multiset (F[X] × ℕ)}
    (hn : (NormalizedFactorsEntry.factors s).Nodup) {p : F[X] × ℕ} (hp : p ∈ s) :
    (expanded s).count p.1 = p.2 := by
  obtain ⟨tail, rfl⟩ := Multiset.exists_cons_of_mem hp
  rw [NormalizedFactorsEntry.factors, Multiset.map_cons] at hn
  have notmem : p.1 ∉ tail.map Prod.fst := (Multiset.nodup_cons.mp hn).1
  have empty : p.1 ∉ expanded tail := by
    intro h
    obtain ⟨q,hq,he⟩ := Multiset.mem_bind.mp h
    have eq := Multiset.eq_of_mem_replicate he
    exact notmem (eq ▸ Multiset.mem_map_of_mem Prod.fst hq)
  rw [expanded, Multiset.cons_bind, Multiset.count_add, Multiset.count_replicate_self]
  change p.2 + (expanded tail).count p.1 = p.2
  simp [Multiset.count_eq_zero_of_notMem empty]

private theorem expanded_normalizedFactors [DecidableEq F]
    {f : F[X]} (hf : f ≠ 0) {s : Multiset (F[X] × ℕ)}
    (hm : ∀ p ∈ s, NormalizedMonicFactorization f p)
    (hp : C f.leadingCoeff * (s.map fun p ↦ p.1 ^ p.2).prod = f) :
    expanded s = normalizedFactors f := by
  have hlc : IsUnit (C f.leadingCoeff) := isUnit_C.mpr (isUnit_iff_ne_zero.mpr (leadingCoeff_ne_zero.mpr hf))
  have eq : (expanded s).prod = (s.map fun p ↦ p.1 ^ p.2).prod := by
    simp [expanded, Multiset.prod_bind, Multiset.prod_replicate]
  have hn : (expanded s).prod ≠ 0 := by
    rw [eq]
    intro hz
    exact hf (by simpa [hz] using hp.symm)
  have norm (p : F[X]) (h : p ∈ expanded s) : p.Monic ∧ Irreducible p := by
    obtain ⟨x,hx,he⟩ := Multiset.mem_bind.mp h
    have hspec := (normalizedMonicFactorization_iff f x).mp (hm x hx)
    simpa only [Multiset.eq_of_mem_replicate he] using And.intro hspec.1 hspec.2.1
  calc
    expanded s = (expanded s).map normalize := by
      symm
      exact (Multiset.map_congr rfl fun p h => (norm p h).1.normalize_eq_self).trans (Multiset.map_id _)
    _ = normalizedFactors (expanded s).prod :=
      (normalizedFactors_prod_eq _ fun p h => (norm p h).2).symm
    _ = normalizedFactors f := by
      rw [← hp, ← eq, normalizedFactors_mul hlc.ne_zero hn, normalizedFactors_of_isUnit hlc, zero_add]

/- A duplicate-free multiset of entries satisfies the source factorization conditions for the
nonzero `f` exactly when it is the canonical pairing of `normalizedFactors f` with the
multiplicities; this is the normal form behind the uniqueness clause. -/
theorem normalizedMonicFactorization_factors_eq_iff [DecidableEq F]
    (f : Polynomial F) (_ : f ≠ 0) (s : Multiset (Polynomial F × ℕ)) :
    (NormalizedFactorsEntry.factors s).Nodup ∧
        (∀ p ∈ s, NormalizedMonicFactorization f p) ∧
          C f.leadingCoeff * (s.map fun p ↦ p.1 ^ p.2).prod = f ↔
      s = NormalizedFactorsEntry.canonical f := by
  rename_i hf
  constructor
  · rintro ⟨hn, hm, hp⟩
    have ex := expanded_normalizedFactors hf hm hp
    obtain ⟨hc,_⟩ := canonical_normalizedFactorsEntry f hf
    apply (Multiset.Nodup.ext (Multiset.Nodup.of_map Prod.fst hn) (Multiset.Nodup.of_map Prod.fst hc)).mpr
    intro p
    rcases p with ⟨q,i⟩
    rw [mem_canonical_iff]
    constructor
    · intro hin
      refine ⟨?_, ?_⟩
      · rw [← ex]
        exact Multiset.mem_bind.mpr ⟨(q,i),hin,Multiset.mem_replicate.mpr ⟨((normalizedMonicFactorization_iff f _).mp (hm _ hin)).2.2.1.ne',rfl⟩⟩
      · rw [← ex]
        exact expanded_count hn hin
    · rintro ⟨hin, hcount⟩
      rw [← ex] at hin hcount
      obtain ⟨p,hp,he⟩ := Multiset.mem_bind.mp hin
      have hq : q = p.1 := Multiset.eq_of_mem_replicate he
      have hi : p.2 = i := by rw [hq,expanded_count hn hp] at hcount; exact hcount
      have hpeq : p = (q,i) := Prod.ext hq.symm hi
      exact hpeq ▸ hp
  · rintro rfl
    obtain ⟨hn,hm⟩ := canonical_normalizedFactorsEntry f hf
    exact ⟨hn,hm,canonical_normalizedFactorsEntry_prod f hf⟩

/-- Theorem 16.7.1 (2): uniqueness up to reordering. If `s` and `t` are duplicate-free multisets of
monic irreducible factors, each with its exponent, of the same nonzero `f`, each multiplying to
`f` after scaling by `C f.leadingCoeff`, then they have the same distinct monic irreducible factors
and the same multiplicities: the polynomial factor multisets coincide and each factor occurs with
the same exponent in both. Duplicate-free lists of entries are the encoding of the source's
`p₁, …, pᵣ` distinct irreducibles listed once with exponents `e_i > 0`. -/
theorem monic_irreducible_factorization_unique [DecidableEq F]
    (f : Polynomial F) (hf : f ≠ 0)
    (s t : Multiset (Polynomial F × ℕ))
    (hs : (NormalizedFactorsEntry.factors s).Nodup) (ht : (NormalizedFactorsEntry.factors t).Nodup)
    (hfs : ∀ p ∈ s, NormalizedMonicFactorization f p)
    (hft : ∀ p ∈ t, NormalizedMonicFactorization f p)
    (hprod_s : C f.leadingCoeff * (s.map fun p ↦ p.1 ^ p.2).prod = f)
    (hprod_t : C f.leadingCoeff * (t.map fun p ↦ p.1 ^ p.2).prod = f) :
    NormalizedFactorsEntry.factors s = NormalizedFactorsEntry.factors t ∧
      ∀ p : Polynomial F,
        NormalizedFactorsEntry.exponent s p = NormalizedFactorsEntry.exponent t p := by
  have left := (normalizedMonicFactorization_factors_eq_iff f hf s).mp ⟨hs,hfs,hprod_s⟩
  have right := (normalizedMonicFactorization_factors_eq_iff f hf t).mp ⟨ht,hft,hprod_t⟩
  rw [left,right]
  exact ⟨rfl, fun _ => rfl⟩

/- The canonical normal form is mathlib's existing
`Polynomial.leadingCoeff_mul_prod_normalizedFactors`: `C f.leadingCoeff * (normalizedFactors f).prod
= f`, so the source constant `c` is `f.leadingCoeff` and the monic part is that product. -/
#check Polynomial.leadingCoeff_mul_prod_normalizedFactors

end
