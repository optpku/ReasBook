/-
Authors: Yankun Wang
-/

module

public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch10.Notation_10_5_1

/-!
# Remark 10.5.3: representative-independence of `γ ^ x` for `x ∈ ℤ_q`

Source (Shoup, §10.5): "There can be no confusion, since if `x = [a']_q`, then `γ^{a'} = γ^a`."

For `γ` of finite order dividing `q`, the modular power `Ch10.powZMod γ q h : ZMod q → G` already
owns the notation `γ ^ x` for `x ∈ ℤ_q`. This remark records the representative-independence
bridge: any two exponents representing the same class in `ℤ_q` yield the same power, both for
natural and for integer representatives, together with the concrete setting `Z_p^*` and
`q = p - 1`.

Statements only; deferred proof bodies are exactly `:= sorry`.
-/

@[expose] public section

namespace Ch10

variable {G : Type*} [Group G]

/-- Remark 10.5.3: there can be no confusion, since if `x = [a']_q = [a]_q`, then
`γ ^ a' = γ ^ a`. For `γ : G` of finite order dividing `q`, two natural representatives in the
same class of `ℤ_q` give the same power of `γ`. -/
theorem powZMod_natCast_eq_of_natCast_eq (γ : G) (q : ℕ) (h : orderOf γ ∣ q) (a' a : ℕ)
    (hx : (a' : ZMod q) = (a : ZMod q)) : γ ^ a' = γ ^ a :=
  sorry

/-- Integer-representative form of the representative-independence of `γ ^ x`: if the integer
representatives `a'` and `a` define the same class in `ℤ_q`, then `γ ^ a' = γ ^ a`. -/
theorem powZMod_intCast_eq_of_intCast_eq (γ : G) (q : ℕ) (h : orderOf γ ∣ q) {a' a : ℤ}
    (hx : (a' : ZMod q) = (a : ZMod q)) : γ ^ a' = γ ^ a :=
  sorry

/-- The concrete `Z_p^*` case of the representative-independence of `γ ^ x`: for a prime `p`, a
generator `γ` of `(ZMod p)ˣ` and `q = p - 1`, natural representatives in the same class of
`ℤ_{p-1}` give the same power of `γ`. -/
theorem zmodUnits_two_powZMod_natCast_eq_of_natCast_eq {p : ℕ} (hp : p.Prime) {γ : (ZMod p)ˣ}
    (hgen : Subgroup.zpowers γ = ⊤) (a' a : ℕ)
    (hx : (a' : ZMod (p - 1)) = (a : ZMod (p - 1))) : γ ^ a' = γ ^ a :=
  sorry

end Ch10
