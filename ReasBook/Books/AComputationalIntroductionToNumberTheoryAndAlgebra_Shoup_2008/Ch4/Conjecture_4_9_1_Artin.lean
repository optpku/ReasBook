/-
Authors: Yankun Wang
-/

module

public import Mathlib.GroupTheory.OrderOfElement
public import Mathlib.Data.ZMod.Basic
public import Mathlib.Data.Nat.Prime.Basic
public import Mathlib.RingTheory.RootsOfUnity.PrimitiveRoots

/-!
# Artin's conjecture on primitive roots (source §4.6.3)

Reusable foundation for `Conjecture 4.9.1`: the order / primitive-root vocabulary over `ZMod t`
and the named proposition `ArithmeticProgression.artinsConjecture` that the source-facing target
restates.

The source renders "`d` has multiplicative order `t - 1` modulo `t`" by the multiplicative order of
the image of `d` in `(ZMod t)ˣ`; mathlib's canonical `IsPrimitiveRoot.iff_orderOf` ties this to the
`IsPrimitiveRoot` formulation
`IsPrimitiveRoot ((d : ZMod t)) (t - 1) ↔ orderOf ((d : ZMod t)) = t - 1`, so downstream items can
read the condition either way.
-/

public section

namespace ArithmeticProgression

/-- The unit `d` modulo `t`, for `t` prime and `t ∤ d`: the concrete datum whose multiplicative
order in `(ZMod t)ˣ` is the source's "multiplicative order of `d` modulo `t`". The coprimality
proof is derived from `t.Prime` and `¬ t ∣ d`, so this carries genuine data with no proof debt. -/
noncomputable def artinUnit (d t : ℕ) (ht : t.Prime) (hd : ¬ t ∣ d) : (ZMod t)ˣ :=
  ZMod.unitOfCoprime d ((Nat.Prime.coprime_iff_not_dvd ht).mpr hd).symm

/-- The unit `artinUnit d t ht hd` reduces to `d` modulo `t`. -/
theorem artinUnit_val (d t : ℕ) (ht : t.Prime) (hd : ¬ t ∣ d) :
    ((artinUnit d t ht hd : (ZMod t)ˣ) : ZMod t) = (d : ZMod t) :=
  sorry

/-- Unfolding equation for `artinUnit`: it is `ZMod.unitOfCoprime d` applied to the coprimality
proof recovered from `t.Prime` and `¬ t ∣ d`. -/
theorem artinUnit_def (d t : ℕ) (ht : t.Prime) (hd : ¬ t ∣ d) :
    artinUnit d t ht hd =
      ZMod.unitOfCoprime d ((Nat.Prime.coprime_iff_not_dvd ht).mpr hd).symm :=
  sorry

/-- At a prime `t` not dividing `d`, `orderOf` of the unit `d` modulo `t` equals `orderOf` of the
image of `d` in `(ZMod t)ˣ`; this is the same multiplicative order the source's claim refers to. -/
theorem orderOf_artinUnit_eq (d t : ℕ) (ht : t.Prime) (hd : ¬ t ∣ d) :
    orderOf (artinUnit d t ht hd) =
      orderOf (ZMod.unitOfCoprime d ((Nat.Prime.coprime_iff_not_dvd ht).mpr hd).symm) :=
  sorry

/-- **Artin's conjecture on primitive roots.** For every integer `d` different from `-1` and from
the square of an integer, there are infinitely many primes `t` for which `d` has multiplicative
order `t - 1` modulo `t`. The order is the multiplicative order of the image of `d` in `(ZMod t)ˣ`,
and by mathlib's `IsPrimitiveRoot.iff_orderOf` this is equivalent to that image being a primitive
root modulo `t`. -/
noncomputable def artinsConjecture : Prop :=
  ∀ d : ℤ, d ≠ -1 → ¬ IsSquare d →
    {t : ℕ | t.Prime ∧ orderOf ((d : ZMod t)) = t - 1}.Infinite

/-- Unfolding characterization of `artinsConjecture`: it is the universally quantified statement
that the prime set with prescribed multiplicative order `t - 1` is infinite. -/
theorem artinsConjecture_iff :
    artinsConjecture ↔
      ∀ d : ℤ, d ≠ -1 → ¬ IsSquare d →
        {t : ℕ | t.Prime ∧ orderOf ((d : ZMod t)) = t - 1}.Infinite :=
  sorry

end ArithmeticProgression

namespace ArithmeticProgression.Artin

/-- The `t`-level prime-set form of the source's conclusion at a fixed integer `d`: infinitely many
primes `t` with `orderOf` of `d` in `(ZMod t)ˣ` equal to `t - 1` (the primitive-root condition). -/
noncomputable def orderPrimes (d : ℤ) : Set ℕ :=
  {t : ℕ | t.Prime ∧ orderOf ((d : ZMod t)) = t - 1}

/-- The defining equation of `orderPrimes`. -/
theorem orderPrimes_def (d : ℤ) :
    orderPrimes d = {t : ℕ | t.Prime ∧ orderOf ((d : ZMod t)) = t - 1} :=
  sorry

end ArithmeticProgression.Artin

end
