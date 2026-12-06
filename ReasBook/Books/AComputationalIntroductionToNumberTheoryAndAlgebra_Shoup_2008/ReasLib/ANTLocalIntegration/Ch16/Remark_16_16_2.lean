/-
Authors: Yankun Wang
-/

module

public import Mathlib.Algebra.GroupWithZero.Associated
public import Mathlib.RingTheory.IntegralDomain
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch7.Theorem_7_2_2

/-!
# Remark 16.16.2: associates via units and mutual divisibility

Source (Shoup §16.9): for `a b` in an integral domain `D`, we call `a` and `b` *associate*
if `a = u * b` for some unit `u ∈ D*`. Equivalently, `a` and `b` are associate if and only if
`a ∣ b` and `b ∣ a`.

Translation: "associate" is mathlib's canonical relation
`Associated a b`, defined as `∃ u : Mˣ, a * u = b`, which agrees with `a = u * b` up to
commutativity. The mutual-divisibility characterization is `dvd_dvd_iff_associated`
(`[MonoidWithZero M] [IsLeftCancelMulZero M]`), instantiated below over an integral domain.
No new owner is introduced; the labeled declaration is a thin source-facing bridge.
-/

public section

namespace Ch16

universe u

variable {D : Type u} [CommRing D] [IsDomain D]

/-- Remark 16.16.2 (1): in an integral domain, `a` and `b` are associate, i.e. `a = u * b`
for some unit `u : D` (i.e. `u ∈ Dˣ`), exactly when `Associated a b` holds. -/
theorem associated_iff_isUnit_mul (a b : D) :
    Associated a b ↔ ∃ u : D, IsUnit u ∧ a = u * b :=
  sorry

end Ch16

end

/-!
Remark 16.16.2: canonical owners of the unit-multiple relation and the mutual-divisibility
characterization. The second sentence of the remark (`a ∣ b` and `b ∣ a` iff `a` and `b` are
associate) is already the integral-domain specialization recorded by Theorem 7.2.2.
-/
#check @Associated
#check @dvd_dvd_iff_associated
#check @Ch7.thm_7_2_2_dvd_dvd_iff_associated_of_isDomain
