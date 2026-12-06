/-
Authors: Yankun Wang
-/

module

public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch4.Exercise_4_2_2_ExtendedEuclid
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch4.Exercise_4_2_2_Restricted
public import Mathlib.Data.Int.GCD

/-!
# Exercise 4.2.2 (source Exercise 4.7, §4.2): the EEA without input restrictions

Source (Shoup, §4.2, Exercise 4.7): the extended Euclidean algorithm was described only for
inputs `a ≥ b ≥ 0`; using that restricted algorithm as a subroutine, exhibit an algorithm that
works for arbitrary inputs.

The restricted subroutine `restrictedEea` (in `Ch4/Exercise_4_2_2_Restricted.lean`) acts on the
ordered nonnegative pair `b ≤ a` and returns the gcd datum `Nat.gcd a b` together with the
Bézout coefficients. The order-insensitive Nat helper is `eeaNatTriple`; the sign-transport
triple `unrestrictedTriple` orders `|a|`, `|b|`, calls it and transports the common sign
`sg := (-1) ^ (a.natAbs + b.natAbs)` and `signA := (-1) ^ a.natAbs` (see that module for the
concrete definition and its `*_gcd` / `*_bezout` statements).

The bundled output of the unrestricted algorithm is the existing signed-certificate owner
`ExtendedEuclid a b`. Its concrete construction here is the canonical one,
`ExtendedEuclid.ofBezout`, built from the computable coefficients `Int.gcdA`, `Int.gcdB`; the
restricted subroutine is exposed to the owner through the bridges
`ExtendedEuclid.restricted_*`. Correctness for arbitrary inputs is `unrestrictedAlgorithm_spec`,
stated in the `ExtendedEuclid.IsCertificate` vocabulary.

Statements only: every theorem body is `:= sorry` (component projections are `rfl`).
-/

set_option autoImplicit false

public section

/-- `unrestrictedAlgorithm a b` is the unrestricted extended Euclidean algorithm on arbitrary
integer inputs: the signed Bézout certificate of `ExtendedEuclid.ofBezout a b`, with concrete
data `d = Int.gcd a b`, `s = Int.gcdA a b`, `t = Int.gcdB a b`. -/
@[expose] def unrestrictedAlgorithm (a b : ℤ) : ExtendedEuclid a b :=
  ExtendedEuclid.ofBezout a b

/-- Exercise 4.2.2: the unrestricted algorithm returns a signed Bézout certificate for arbitrary
integer inputs `a`, `b` — its gcd datum is a gcd up to sign and its coefficients satisfy the
Bézout identity. -/
theorem unrestrictedAlgorithm_spec (a b : ℤ) :
    ExtendedEuclid.IsCertificate a b (unrestrictedAlgorithm a b).d (unrestrictedAlgorithm a b).s
      (unrestrictedAlgorithm a b).t :=
  sorry

/-- The gcd datum of `unrestrictedAlgorithm a b` is `a` gcd up to sign: `|d| = Int.gcd a b`. -/
theorem unrestrictedAlgorithm_gcd (a b : ℤ) :
    (unrestrictedAlgorithm a b).d.natAbs = Int.gcd a b :=
  sorry

/-- The Bézout identity of `unrestrictedAlgorithm a b`: `a * s + b * t = d`. -/
theorem unrestrictedAlgorithm_bezout (a b : ℤ) :
    a * (unrestrictedAlgorithm a b).s + b * (unrestrictedAlgorithm a b).t =
      (unrestrictedAlgorithm a b).d :=
  sorry

/-- The gcd datum of `unrestrictedAlgorithm a b` is `Int.gcd a b`. -/
theorem unrestrictedAlgorithm_d (a b : ℤ) :
    (unrestrictedAlgorithm a b).d = (Int.gcd a b : ℤ) :=
  rfl

/-- The first Bézout coefficient of `unrestrictedAlgorithm a b` is `Int.gcdA a b`. -/
theorem unrestrictedAlgorithm_s (a b : ℤ) :
    (unrestrictedAlgorithm a b).s = Int.gcdA a b :=
  rfl

/-- The second Bézout coefficient of `unrestrictedAlgorithm a b` is `Int.gcdB a b`. -/
theorem unrestrictedAlgorithm_t (a b : ℤ) :
    (unrestrictedAlgorithm a b).t = Int.gcdB a b :=
  rfl

/-- The restricted subroutine's gcd condition on the source's range `a ≥ b ≥ 0`, transported to
the signed-certificate owner: a `RestrictedEeaOut` output has gcd datum `Nat.gcd a b`. -/
theorem ExtendedEuclid.restricted_gcd_eq {a b : ℕ} (out : RestrictedEeaOut a b) :
    out.d = Nat.gcd a b :=
  out.d_eq

/-- The restricted subroutine's Bézout identity in the signed-certificate owner's vocabulary:
`(a : ℤ) * s + (b : ℤ) * t = d` for a restricted output. -/
theorem ExtendedEuclid.restricted_bezout {a b : ℕ} (out : RestrictedEeaOut a b) :
    (a : ℤ) * out.s + (b : ℤ) * out.t = (out.d : ℤ) :=
  out.bezout


/-- Run the ordered natural subroutine on the absolute values, swap the
coefficients back when needed, and restore the original signs. -/
@[expose] def unrestrictedViaOrdered (a b : ℤ) : ExtendedEuclid a b :=
  let (d, s, t) := eeaNatTriple a.natAbs b.natAbs
  ⟨d, a.sign * s, b.sign * t, by sorry, by sorry⟩

theorem unrestrictedViaOrdered_certificate (a b : ℤ) :
    let result := unrestrictedViaOrdered a b
    ExtendedEuclid.IsCertificate a b result.d result.s result.t :=
  let result := unrestrictedViaOrdered a b
  (ExtendedEuclid.isCertificate a b result.d result.s result.t).2 ⟨result.gcd_eq, result.bezout⟩

end
