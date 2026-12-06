/-
Authors: Yankun Wang
-/

module

public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch10.Remark_10_1_2_CRT

/-!
# Remark 10.1.2 (source §10.2): the Chinese remainder decomposition of `ZMod n` and its units

Source (Shoup §7.5, recalled in §10.2). If `n = p₁ ^ e₁ ⋯ p_r ^ e_r` is the prime factorization
of `n`, the Chinese remainder theorem gives a ring isomorphism

`θ : ZMod n ≃+* Π i, ZMod (pᵢ ^ eᵢ)`, `[a]ₙ ↦ ([a]_{p₁ ^ e₁}, …, [a]_{p_r ^ e_r})`,

and restricting `θ` to units `ZMod nˣ` yields a group isomorphism
`ZMod nˣ ≃* Π i, (ZMod (pᵢ ^ eᵢ))ˣ`.

The ring isomorphism `θ` is mathlib's `ZMod.equivPi`; the unit-group isomorphism is the named
bridge `ZMod.unitsEquivPi` owned by `Ch10.Remark_10_1_2_CRT`. The source's oddness hypothesis on
`n` is not needed for this decomposition: it holds for every `n ≠ 0`, which is precisely the
side condition of `ZMod.equivPi`; oddness is only used downstream in §10.2.
-/

public section

/- Remark 10.1.2 (1): the ring isomorphism clause `θ : ZMod n ≃+* Π i, ZMod (pᵢ ^ eᵢ)` of the
Chinese remainder theorem, matching the source's map `[a]ₙ ↦ ([a]_{p₁ ^ e₁}, …, [a]_{p_r ^ e_r})`.
This is mathlib's canonical `ZMod.equivPi`, indexed by `n.primeFactors`; no new declaration is
needed here. Its representative formula is recovered by `ZMod.prodEquivPi_apply`. -/
#check @ZMod.equivPi

/- Remark 10.1.2 (2): restricting `θ` to units gives the group isomorphism
`ZMod nˣ ≃* Π i, (ZMod (pᵢ ^ eᵢ))ˣ` of the source; this is mathlib's canonical named bridge
`ZMod.unitsEquivPi`. The representative description `[a]ₙ ↦ ([a]_{p₁ ^ e₁}, …, [a]_{p_r ^ e_r})`
is `ZMod.unitsEquivPi_apply`. -/
#check @ZMod.unitsEquivPi
