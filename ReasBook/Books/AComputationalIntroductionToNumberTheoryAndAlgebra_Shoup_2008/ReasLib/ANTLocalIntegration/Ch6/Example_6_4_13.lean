/-
Authors: Yankun Wang
-/

module

public import Mathlib.Algebra.Group.Units.Equiv
public import Mathlib.Data.ZMod.Basic
public import Mathlib.Data.ZMod.Aut
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch6.Definition_6_4_3_Isomorphism

/-!
# Multiplication by `m` on `ZMod n` as an automorphism

Shoup, Example 6.47 (§6.4 Group homomorphisms and isomorphisms), rendered here as
Example 6.4.13: if `m.Coprime n`, then the `m`-multiplication map on `ZMod n`, which sends
`a` to `m • a`, is a group automorphism of `ZMod n`.

The reusable datum is the bundled automorphism `Ch6.mulAut h : AddAut (ZMod n)`, whose forward
map is `x ↦ m • x` and whose inverse is multiplication by the inverse of the unit underlying
`m`, coming from `ZMod.isUnit_iff_coprime`. The source's "group automorphism" claim is exposed
through `Ch6.IsGroupIso` applied to the endomorphism `x ↦ m • x`.
-/

public section

namespace Ch6

/-- The `m`-multiplication automorphism of `ZMod n` when `m.Coprime n`: the additive
automorphism sending `x` to `m • x`, with inverse given by multiplication by the inverse of the
unit underlying `m`. -/
noncomputable def mulAut {m n : ℕ} (h : m.Coprime n) : AddAut (ZMod n) :=
  AddAut.mulLeft ((ZMod.isUnit_iff_coprime m n).mpr h).unit

/-- Apply law for `Ch6.mulAut`: the `m`-multiplication automorphism sends `x` to `m • x`. -/
theorem mulAut_apply {m n : ℕ} (h : m.Coprime n) (x : ZMod n) :
    mulAut h x = m • x :=
  sorry

/-- Inverse apply law for `Ch6.mulAut`: the inverse sends `x` to multiplication by the inverse
of the unit underlying `m`. -/
theorem mulAut_symm_apply {m n : ℕ} (h : m.Coprime n) (x : ZMod n) :
    (mulAut h).symm x = (((ZMod.isUnit_iff_coprime m n).mpr h).unit)⁻¹ • x :=
  sorry

/-- The `m`-multiplication map on `ZMod n` is bijective when `m.Coprime n`. -/
theorem mulAut_bijective {m n : ℕ} (h : m.Coprime n) :
    Function.Bijective (fun x : ZMod n ↦ mulAut h x) :=
  sorry

/-- Example 6.4.13 (Shoup Example 6.47). If `gcd(m, n) = 1`, then the `m`-multiplication map on
`ℤₙ`, sending `a` to `m • a`, is a group automorphism: as an endomorphism of `ZMod n` it is a
group isomorphism in the sense of `Ch6.IsGroupIso`. -/
theorem mulAut_isGroupIso {m n : ℕ} (h : m.Coprime n) :
    Ch6.IsGroupIso (AddMonoidHom.mul (m : ZMod n)) :=
  sorry

/-- The multiplier may be any integer coprime to the positive modulus. -/
theorem integer_mulAut (m : ℤ) (n : ℕ) (hn : 0 < n) (h : Int.gcd m n = 1) :
    ∃ e : AddAut (ZMod n), ∀ a : ZMod n, e a = m • a :=
  sorry

end Ch6

end
