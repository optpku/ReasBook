/-
Authors: Yankun Wang
-/

module

public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch11.Exercise_11_6_6_Representation
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch10.Notation_10_5_1

/-!
# Computing `log_γ α` from a representation of `1` (Shoup §11.3, Exercise 11.6.9)

Source (Shoup, Exercise 11.12 (b), formalized here as Exercise 11.6.9): let `p` be a prime,
`q` a prime dividing `p - 1`, `γ ∈ Z_p^*` an element generating a subgroup `G` of `Z_p^*` of
order `q`, and `α ∈ G`. Given a representation `(r, s)` of `1` with respect to `γ` and `α`
such that `s ≠ 0`, one can efficiently compute `log_γ α`, namely
`log_γ α = -r · s⁻¹ (mod q)`.

The reusable algebraic core is the bridge
`DiscreteLog.logZMod_eq_representationExponent`, relating the canonical `ℤ_q` discrete
logarithm `Ch10.logZMod` to the computed residue `DiscreteLog.representationExponent`.
The source-facing entries state the concrete `(ZMod p)ˣ` setting: `s ≠ 0` together with
`s < q` and `q` prime makes `s` a unit modulo `q`, so the computed residue is read off
directly; no search over representations is required.

Statements only; every theorem-like body is exactly `:= sorry`.
-/

@[expose] public section

namespace DiscreteLog

universe u

/-- Bridge from the canonical `ℤ_q` discrete logarithm to the exponent computed from a
representation of `1` with respect to `γ` and `α`: if `orderOf γ ∣ q`, `α` lies in `⟨γ⟩`,
`s` is coprime to `q` and `γ ^ r * α ^ s = 1`, then `log_γ α = -r · s⁻¹` in `ℤ_q`, i.e. the
class of `α` equals the named residue `representationExponent r s q`. The coprimality condition
on `s` is required for `-r · s⁻¹` to be defined modulo `q`: when `s` is not a unit modulo `q`
the relation `γ ^ r * α ^ s = 1` does not determine `log_γ α`. -/
theorem logZMod_eq_representationExponent {G : Type u} [Group G] (γ α : G) (q : ℕ)
    (hOrder : orderOf γ = q) (hq : 0 < q) (h_α : α ∈ Subgroup.zpowers γ) (r s : ℕ)
    (h_unit : Nat.Coprime s q) (h_repr : γ ^ r * α ^ s = 1) :
    Ch10.logZMod γ q (hOrder ▸ dvd_refl q) α h_α = (representationExponent r s q : ZMod q) :=
  sorry

/-- Companion to `logZMod_eq_representationExponent` in the source's unit case: for positive `q`
and `s` coprime to `q`, the computed log `representationExponent r s q` is the source's answer
`-r · s⁻¹ (mod q)`, namely `s · representationExponent r s q = -r` in `ZMod q`. -/
theorem representationExponent_mul_eq_neg (r s q : ℕ) (h_q : 0 < q)
    (h_unit : Nat.Coprime s q) :
    (s : ZMod q) * (representationExponent r s q : ZMod q) = -(r : ZMod q) :=
  sorry

/-- Exercise 11.6.9 (1): in the source's setting `G = ⟨γ⟩ ⊆ (ZMod p)ˣ` with `p`, `q` prime,
`q ∣ p - 1` and `orderOf γ = q`, a representation `(r, s)` of `1` with `s ≠ 0` has `s`
invertible modulo `q`. Since `0 ≤ s < q` and `q` is prime, `s ≠ 0` forces `s` coprime to `q`;
this is the hypothesis under which `-r · s⁻¹ (mod q)` is defined. -/
theorem exercise_11_6_9_s_coprime (p q : ℕ) (hp : p.Prime) (hq : q.Prime) (hqdiv : q ∣ p - 1)
    (γ α : (ZMod p)ˣ) (hγ : orderOf γ = q) (hα : α ∈ Subgroup.zpowers γ)
    (e : Representation γ α 1 q) (hs : e.s ≠ 0) :
    Nat.Coprime e.s q :=
  sorry

/-- Exercise 11.6.9 (2): in the source's setting `G = ⟨γ⟩ ⊆ (ZMod p)ˣ` with `p`, `q` prime,
`q ∣ p - 1` and `orderOf γ = q`, given a representation `(r, s)` of `1` with respect to `γ` and
`α` such that `s ≠ 0`, we can efficiently compute `log_γ α`: the discrete logarithm equals the
residue `-r · s⁻¹ (mod q)`, carried by `representationExponent e.r e.s q`, read off
directly from the representation. -/
theorem exercise_11_6_9_logZMod (p q : ℕ) (hp : p.Prime) (hq : q.Prime) (hqdiv : q ∣ p - 1)
    (γ α : (ZMod p)ˣ) (hγ : orderOf γ = q) (hα : α ∈ Subgroup.zpowers γ)
    (e : Representation γ α 1 q) (hs : e.s ≠ 0) :
    Ch10.logZMod γ q (hγ ▸ dvd_refl q) α hα =
      (representationExponent e.r e.s q : ZMod q) :=
  sorry

/-- Exercise 11.6.9 (3): the same computed value viewed as an invertible residue: the unit of
`ℤ_q` attached to `e.s` satisfies `(ZMod.unitOfCoprime e.s _ : ZMod q)⁻¹ * (-e.r) = -r · s⁻¹`
and hence equals the computed logarithm `representationExponent e.r e.s q`. This is the
`(ZMod q)ˣ` view of the source's answer `-r · s⁻¹ mod q`. -/
theorem exercise_11_6_9_unitOfCoprime (p q : ℕ) (hp : p.Prime) (hq : q.Prime)
    (hqdiv : q ∣ p - 1)
    (γ α : (ZMod p)ˣ) (hγ : orderOf γ = q) (hα : α ∈ Subgroup.zpowers γ)
    (e : Representation γ α 1 q) (hs : e.s ≠ 0) :
    ((ZMod.unitOfCoprime e.s (exercise_11_6_9_s_coprime p q hp hq hqdiv γ α hγ hα e hs)
        : ZMod q)⁻¹ * (-(e.r : ZMod q))) =
      (representationExponent e.r e.s q : ZMod q) :=
  sorry

end DiscreteLog
