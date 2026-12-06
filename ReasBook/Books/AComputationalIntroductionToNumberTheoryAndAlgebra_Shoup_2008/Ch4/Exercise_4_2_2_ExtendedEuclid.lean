/-
Authors: Yankun Wang
-/

module

public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch4.Exercise_4_2_2_Restricted
public import Mathlib.Data.Int.GCD

/-!
# Signed Bézout certificates for the extended Euclidean algorithm

Source (Shoup, §4.2, Exercise 4.7 / item "Exercise 4.2.2"): the extended Euclidean algorithm is
presented only for inputs `a ≥ b ≥ 0`, and the exercise asks for an algorithm that works without
any restriction on the input. The output convention of the restricted algorithm is the triple of
Bézout data in the source's table: the gcd `d` together with coefficients `s`, `t` satisfying
`a * s + b * t = d`. The source quietly adds data, so we also need a means to express the
correctness of outputs of such an algorithm for arbitrary integer inputs,

The source specifies neither a sign convention for `d` nor a normalization of the coefficients
for the unrestricted case. `ExtendedEuclid a b` therefore stores a signed certificate for the
pair `(a, b)`: concrete data `d`, `s`, `t : ℤ` with `d.natAbs = Int.gcd a b` ("`d` is a gcd up
to sign") and the Bézout identity `a * s + b * t = d`. The fields themselves are `Prop`; the
`d`, `s`, `t` are the explicit non-`Prop` payload. `ExtendedEuclid.IsCertificate` is the
unbundled hypothesis-level form of the same conditions.

The canonical construction `ExtendedEuclid.ofBezout` uses mathlib's computable coefficients
`Int.gcdA` and `Int.gcdB` together with `Int.gcd`; only the two laws are deferred here.
-/

public section

/-- `ExtendedEuclid a b` is the output of an extended Euclidean algorithm on the integer pair
`(a, b)`: concrete data `d`, `s`, `t : ℤ`, the gcd condition `d.natAbs = Int.gcd a b` and the
Bézout identity `a * s + b * t = d`. No sign convention for `d` is imposed, since the source
fixes one only inside the restricted (nonnegative, ordered) input range. -/
structure ExtendedEuclid (a b : ℤ) where
  /-- The gcd datum `d` of the EEA output. -/
  d : ℤ
  /-- The coefficient `s` of `a` in the Bézout identity. -/
  s : ℤ
  /-- The coefficient `t` of `b` in the Bézout identity. -/
  t : ℤ
  /-- The gcd condition: `d` is a greatest common divisor of `a` and `b`, up to sign. -/
  gcd_eq : d.natAbs = Int.gcd a b
  /-- The Bézout identity `a * s + b * t = d`. -/
  bezout : a * s + b * t = d

namespace ExtendedEuclid

/-- The certificate `((d, s, t)` satisfies the EEA output conditions: `d.natAbs = Int.gcd a b`
and `a * s + b * t = d`. This is the unbundled form of the conditions stored by
`ExtendedEuclid a b`, for use as a theorem hypothesis. -/
def IsCertificate (a b d s t : ℤ) : Prop :=
  d.natAbs = Int.gcd a b ∧ a * s + b * t = d

/-- Spec of `IsCertificate`: an output triple is a signed Bézout certificate for `(a, b)` exactly
when its first component is a gcd up to sign and it satisfies the Bézout identity. -/
theorem isCertificate (a b d s t : ℤ) :
    IsCertificate a b d s t ↔ d.natAbs = Int.gcd a b ∧ a * s + b * t = d :=
  sorry

/-- The canonical signed Bézout certificate for the pair `(a, b)`: mathlib's computable
coefficients `Int.gcdA a b` and `Int.gcdB a b`, with `d = Int.gcd a b`. This is the concrete
output for arbitrary integer inputs. -/
@[expose] def ofBezout (a b : ℤ) : ExtendedEuclid a b :=
  ⟨(Int.gcd a b : ℤ), Int.gcdA a b, Int.gcdB a b, sorry, sorry⟩

/-- The gcd component of `ofBezout a b` is `Int.gcd a b`: the extended Euclidean algorithm's
output gcd for the pair `(a, b)`. -/
theorem d_eq (a b : ℤ) : (ofBezout a b).d = (Int.gcd a b : ℤ) :=
  sorry

/-- The first Bézout coefficient of `ofBezout a b` is `Int.gcdA a b`. -/
theorem s_eq (a b : ℤ) : (ofBezout a b).s = Int.gcdA a b :=
  sorry

/-- The second Bézout coefficient of `ofBezout a b` is `Int.gcdB a b`. -/
theorem t_eq (a b : ℤ) : (ofBezout a b).t = Int.gcdB a b :=
  sorry

/-- Named projection of the gcd condition of an `ExtendedEuclid` output:
`E.d.natAbs = Int.gcd a b`. -/
theorem gcd_eq_spec (a b : ℤ) (E : ExtendedEuclid a b) :
    E.d.natAbs = Int.gcd a b :=
  E.gcd_eq

/-- Named projection of the Bézout identity of an `ExtendedEuclid` output:
`a * E.s + b * E.t = E.d`. -/
theorem bezout_spec (a b : ℤ) (E : ExtendedEuclid a b) :
    a * E.s + b * E.t = E.d :=
  E.bezout

/-- Membership spec: an `ExtendedEuclid` output is exactly an `IsCertificate` triple. -/
theorem isCertificate_iff (a b : ℤ) (E : ExtendedEuclid a b) :
    IsCertificate a b E.d E.s E.t ↔ E.d.natAbs = Int.gcd a b ∧ a * E.s + b * E.t = E.d :=
  sorry

end ExtendedEuclid

end
