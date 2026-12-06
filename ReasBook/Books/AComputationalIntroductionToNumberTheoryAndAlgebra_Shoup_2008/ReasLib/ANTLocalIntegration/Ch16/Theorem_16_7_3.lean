/-
Authors: Yankun Wang
-/

module

public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch16.Definition_16_17_2
import all AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.ReasLib.ANTLocalIntegration.Ch16.Definition_16_17_2
public import Mathlib.Algebra.Polynomial.FieldDivision
public import Mathlib.RingTheory.Ideal.Span

/-!
# Theorem 16.7.3: greatest common divisors of polynomials

Source (Shoup, Theorem 16.13). For a field `F` and `g, h : F[X]` there is a greatest common
divisor `d` of `g` and `h` — a polynomial that is monic or zero, divides both `g` and `h`, and is
divisible by every common divisor of `g` and `h` — and moreover `gF[X] + hF[X] = dF[X]`.

Translation. `Ch16.IsGCD` (Definition 16.17.2) supplies the two divisibility clauses and
maximality among common divisors but deliberately omits normalization; the source's extra
condition "monic or zero" is packaged as `Polynomial.IsGreatestCommonDivisor`, which is
`Ch16.IsGCD` together with `d.Monic ∨ d = 0`. The sum of principal ideals `gF[X] + hF[X]` is the
ideal `Ideal.span {g, h}`, and `dF[X]` is `Ideal.span {d}`.

The canonical value is `Polynomial.normalizedGCD g h = normalize (EuclideanDomain.gcd g h)`.
Mathlib's `EuclideanDomain.gcd` is not monic-normalized, so the normalization is recorded
explicitly (via `Polynomial.normalize`, which needs `[DecidableEq F]`); `EuclideanDomain.gcd`
is only used as a raw greatest common divisor, related to the normalized one by
`Polynomial.isGCD_gcd` and `Polynomial.normalizedGCD_associated_gcd`.
Uniqueness is uniqueness among candidates satisfying the source's monic-or-zero condition, not
uniqueness up to associates.

The normalized-value statements take an explicit `DecidableEq F[X]` instance, because the
polynomial normalization needs a decidable equality on the coefficient ring and Lean does not
derive one from `[DecidableEq F]` for this statement.
-/

open Polynomial
open Ch16

public section

variable {F : Type u} [Field F] [DecidableEq F]

/-- The canonical normalized gcd of `g` and `h`: the monic normalization of the Euclidean gcd
`EuclideanDomain.gcd g h`. -/
noncomputable def Polynomial.normalizedGCD {F : Type u} [Field F] [DecidableEq F]
    (g h : Polynomial F) : Polynomial F :=
  normalize (EuclideanDomain.gcd g h)

/-- `d` is a greatest common divisor of `g` and `h` in the sense of Shoup (Theorem 16.7.3, printed
as Theorem 16.13): `d` is a greatest common divisor in the divisibility sense
(`Ch16.IsGCD g h d`) and in addition `d` is monic or zero. -/
def Polynomial.IsGreatestCommonDivisor (g h d : Polynomial F) : Prop :=
  IsGCD g h d ∧ (d.Monic ∨ d = 0)

/-- Characterization of `Polynomial.IsGreatestCommonDivisor`: `d` divides `g` and `h`, every
common divisor of `g` and `h` divides `d`, and `d` is monic or zero. -/
theorem Polynomial.isGreatestCommonDivisor_iff (g h d : Polynomial F) :
    Polynomial.IsGreatestCommonDivisor g h d ↔
      d ∣ g ∧ d ∣ h ∧ (∀ e : Polynomial F, e ∣ g → e ∣ h → e ∣ d) ∧ (d.Monic ∨ d = 0) :=
  by
    unfold Polynomial.IsGreatestCommonDivisor Ch16.IsGCD Ch16.IsCommonDivisor
    constructor
    · rintro ⟨⟨⟨hg, hh⟩, hm⟩, hn⟩
      exact ⟨hg, hh, fun e heg heh => hm e ⟨heg, heh⟩, hn⟩
    · rintro ⟨hg, hh, hm, hn⟩
      exact ⟨⟨⟨hg, hh⟩, fun e he => hm e he.1 he.2⟩, hn⟩

/-- A greatest common divisor of `g` and `h` in the sense of Theorem 16.7.3 divides `g`. -/
theorem Polynomial.IsGreatestCommonDivisor.dvd_left
    {g h d : Polynomial F} (hd : Polynomial.IsGreatestCommonDivisor g h d) : d ∣ g :=
  (Polynomial.isGreatestCommonDivisor_iff g h d).mp hd |>.1

/-- A greatest common divisor of `g` and `h` in the sense of Theorem 16.7.3 divides `h`. -/
theorem Polynomial.IsGreatestCommonDivisor.dvd_right
    {g h d : Polynomial F} (hd : Polynomial.IsGreatestCommonDivisor g h d) : d ∣ h :=
  (Polynomial.isGreatestCommonDivisor_iff g h d).mp hd |>.2.1

/-- Every common divisor of `g` and `h` divides a greatest common divisor in the sense of
Theorem 16.7.3. -/
theorem Polynomial.IsGreatestCommonDivisor.dvd_of_dvd
    {g h d e : Polynomial F} (hd : Polynomial.IsGreatestCommonDivisor g h d)
    (heg : e ∣ g) (heh : e ∣ h) : e ∣ d :=
  ((Polynomial.isGreatestCommonDivisor_iff g h d).mp hd).2.2.1 e heg heh

/-- A greatest common divisor of `g` and `h` in the sense of Theorem 16.7.3 is monic or zero. -/
theorem Polynomial.IsGreatestCommonDivisor.monic_or_zero
    {g h d : Polynomial F} (hd : Polynomial.IsGreatestCommonDivisor g h d) :
    d.Monic ∨ d = 0 :=
  ((Polynomial.isGreatestCommonDivisor_iff g h d).mp hd).2.2.2

/-- The canonical normalized gcd `Polynomial.normalizedGCD g h` is a greatest common divisor in
the normalized sense of Theorem 16.7.3. -/
theorem Polynomial.isGreatestCommonDivisor_normalizedGCD [inst : DecidableEq (Polynomial F)]
    (g h : Polynomial F) :
    Polynomial.IsGreatestCommonDivisor g h (Polynomial.normalizedGCD g h) :=
  by
    clear inst
    apply (Polynomial.isGreatestCommonDivisor_iff _ _ _).mpr
    have ha : Associated (Polynomial.normalizedGCD g h) (EuclideanDomain.gcd g h) := by
      exact normalize_associated _
    refine ⟨ha.dvd.trans (EuclideanDomain.gcd_dvd_left _ _), ha.dvd.trans (EuclideanDomain.gcd_dvd_right _ _), ?_, ?_⟩
    · intro e heg heh
      exact (EuclideanDomain.dvd_gcd heg heh).trans ha.dvd'
    · unfold Polynomial.normalizedGCD
      by_cases hzero : EuclideanDomain.gcd g h = 0
      · exact Or.inr (by simp [hzero])
      · exact Or.inl (Polynomial.monic_normalize hzero)

/-- The canonical normalized gcd is monic or zero. -/
theorem Polynomial.normalizedGCD_monic_or_zero [inst : DecidableEq (Polynomial F)]
    (g h : Polynomial F) :
    (Polynomial.normalizedGCD g h).Monic ∨ Polynomial.normalizedGCD g h = 0 :=
  (Polynomial.isGreatestCommonDivisor_normalizedGCD g h).monic_or_zero

/-- The unnormalized `EuclideanDomain.gcd g h` is a greatest common divisor in the divisibility
sense; only the monic-or-zero normalization is missing. -/
theorem Polynomial.isGCD_gcd (g h : Polynomial F) : IsGCD g h (EuclideanDomain.gcd g h) :=
  by
    unfold Ch16.IsGCD Ch16.IsCommonDivisor
    exact ⟨⟨EuclideanDomain.gcd_dvd_left _ _, EuclideanDomain.gcd_dvd_right _ _⟩,
      fun _ he => EuclideanDomain.dvd_gcd he.1 he.2⟩

/-- The normalized gcd is associated to the raw Euclidean gcd. -/
theorem Polynomial.normalizedGCD_associated_gcd [inst : DecidableEq (Polynomial F)]
    (g h : Polynomial F) :
    Associated (Polynomial.normalizedGCD g h) (EuclideanDomain.gcd g h) :=
  by
    unfold Polynomial.normalizedGCD
    convert normalize_associated (EuclideanDomain.gcd g h) using 2 <;>
      congr <;>
      first
      | rfl
      | funext a b
        exact Subsingleton.elim _ _

/-- Divisibility by the normalized gcd agrees with divisibility by the raw Euclidean gcd. -/
theorem Polynomial.dvd_normalizedGCD_iff [inst : DecidableEq (Polynomial F)]
    (g h z : Polynomial F) :
    Polynomial.normalizedGCD g h ∣ z ↔ EuclideanDomain.gcd g h ∣ z :=
  by
    have ha := Polynomial.normalizedGCD_associated_gcd g h
    exact ⟨fun hz => ha.dvd'.trans hz, fun hz => ha.dvd.trans hz⟩

/-- Theorem 16.7.3: for all `g, h ∈ F[X]` there exists a greatest common divisor `d` of `g` and
`h` (Shoup, printed as Theorem 16.13). -/
theorem Polynomial.exists_isGreatestCommonDivisor (g h : Polynomial F) :
    ∃ d : Polynomial F, Polynomial.IsGreatestCommonDivisor g h d :=
  ⟨Polynomial.normalizedGCD g h, Polynomial.isGreatestCommonDivisor_normalizedGCD g h⟩

/-- Theorem 16.7.3: for all `g, h ∈ F[X]` and every pair `d`, `e` of greatest common divisors of
`g` and `h`, we have `d = e`; uniqueness comes from the monic-or-zero normalization. -/
theorem Polynomial.isGreatestCommonDivisor_unique {g h d e : Polynomial F}
    (hd : Polynomial.IsGreatestCommonDivisor g h d)
    (he : Polynomial.IsGreatestCommonDivisor g h e) : d = e :=
  by
    have hde := hd.dvd_of_dvd he.dvd_left he.dvd_right
    have hed := he.dvd_of_dvd hd.dvd_left hd.dvd_right
    rcases hd.monic_or_zero with hdm | rfl
    · rcases he.monic_or_zero with hem | rfl
      · exact Polynomial.eq_of_monic_of_associated hdm hem (associated_of_dvd_dvd hed hde)
      · exact (hdm.ne_zero (zero_dvd_iff.mp hde)).elim
    · exact (zero_dvd_iff.mp hed).symm

/-- Theorem 16.7.3: the greatest common divisor `d` of `g` and `h` generates the sum of the
principal ideals generated by `g` and `h`, `gF[X] + hF[X] = dF[X]`, expressed with the canonical
normalized gcd as `Ideal.span {Polynomial.normalizedGCD g h} = Ideal.span {g, h}`. -/
theorem Polynomial.span_pair_isGreatestCommonDivisor (g h : Polynomial F) :
    Ideal.span {Polynomial.normalizedGCD g h} = Ideal.span {g, h} :=
  by
    have hgcd := Polynomial.isGreatestCommonDivisor_normalizedGCD g h
    apply le_antisymm
    · rw [Ideal.span_singleton_le_iff_mem]
      have hraw : EuclideanDomain.gcd g h ∈ Ideal.span {g, h} := by
        apply Ideal.mem_span_pair.mpr
        refine ⟨EuclideanDomain.gcdA g h, EuclideanDomain.gcdB g h, ?_⟩
        rw [EuclideanDomain.gcd_eq_gcd_ab g h]
        ac_rfl
      exact Ideal.mem_of_dvd (Ideal.span {g, h}) (Polynomial.normalizedGCD_associated_gcd g h).dvd' hraw
    · apply Ideal.span_le.mpr
      intro x hx
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx
      rcases hx with rfl | rfl
      · exact Ideal.mem_span_singleton.mpr hgcd.dvd_left
      · exact Ideal.mem_span_singleton.mpr hgcd.dvd_right

/-- The sum-of-principal-ideals form of the `moreover` clause of Theorem 16.7.3:
`gF[X] + hF[X] = span {g} ⊔ span {h}`. -/
theorem Polynomial.span_pair_eq_sup (g h : Polynomial F) :
    Ideal.span {g, h} = Ideal.span {g} ⊔ Ideal.span {h} :=
  by
    rw [← Ideal.span_union]
    congr 1

/-- Membership in `Ideal.span {g, h}` is divisibility by the canonical normalized gcd
`Polynomial.normalizedGCD g h`: this is the construction form of
`gF[X] + hF[X] = gcd(g, h)F[X]` from Theorem 16.7.3. -/
theorem Polynomial.mem_span_pair_iff_gcd_dvd (g h z : Polynomial F) :
    z ∈ Ideal.span {g, h} ↔ Polynomial.normalizedGCD g h ∣ z :=
  by
    rw [← Polynomial.span_pair_isGreatestCommonDivisor, Ideal.mem_span_singleton]

/-- Bézout form of Theorem 16.7.3: every element of `gF[X] + hF[X]` is a combination
`g * s + h * t`, and every such combination lies in it. -/
theorem Polynomial.exists_mul_add_eq_iff_mem_span_pair (g h z : Polynomial F) :
    (∃ s t : Polynomial F, g * s + h * t = z) ↔ z ∈ Ideal.span {g, h} :=
  by
    rw [Ideal.mem_span_pair]
    simp only [mul_comm]

end
