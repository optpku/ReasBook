/-
Authors: Yankun Wang
-/

module

public import Mathlib.Data.ZMod.Basic
public import Mathlib.Data.Nat.ModEq
public import Mathlib.Data.Fintype.Prod

/-!
# Remark 2.4.3: the reduction map `I_15 → I_3 × I_5` is a bijection

Example 2.4.1 of this chapter prints, for the moduli `n₁ = 3` and `n₂ = 5`, the residue table
of the reduction map `τ : I_15 → I_3 × I_5`, `a ↦ (a mod 3, a mod 5)`. The source then observes
that as `a` ranges from `0` to `14`, the pairs `(a mod 3, a mod 5)` range over all pairs
`(a₁, a₂)` with `a₁ ∈ {0, 1, 2}` and `a₂ ∈ {0, …, 4}`, with every pair being hit exactly once.
This remark records that observation: the concrete reduction map `residuePair` is bijective.

The source's residue sets `I_m = {0, …, m - 1}` are the index types `Fin m`, so the map of the
remark is the concrete reduction map `residuePair : Fin 15 → Fin 3 × Fin 5`. The canonical owner
of the general reduction map is the ring equivalence
`ZMod.chineseRemainder h : ZMod (m * n) ≃+* ZMod m × ZMod n`, together with the dictionary
`ZMod.finEquiv m : Fin m ≃+* ZMod m`; `residuePair_eq_chineseRemainder` identifies `residuePair`
with it at the moduli `3` and `5`.
-/

public section

namespace CRTPair

/-- The coprimality fact `Nat.Coprime 3 5` consumed by `ZMod.chineseRemainder` at the moduli of
this remark. Recorded as a named statement so that the textbook constant `3 · 5 = 15` (rather than
an inline proof term) is the input to the bridge to the canonical reduction map. -/
theorem coprime_three_five : Nat.Coprime 3 5 :=
  sorry

/-- The concrete reduction map of the source table: `a ↦ (a mod 3, a mod 5)`, defined on the
residue range `I_15 = {0, …, 14}` with values in `I_3 × I_5 = Fin 3 × Fin 5`. This is the
source-facing data of the remark; the values `a mod 3` and `a mod 5` are recovered by
`residuePair_fst_val` and `residuePair_snd_val`. -/
def residuePair : Fin 15 → Fin 3 × Fin 5 :=
  fun a ↦ (⟨a.val % 3, Nat.mod_lt _ (by decide)⟩, ⟨a.val % 5, Nat.mod_lt _ (by decide)⟩)

/-- `residuePair` unfolds to the explicit residue pair of the source table. -/
theorem residuePair_apply (a : Fin 15) :
    residuePair a =
      (⟨a.val % 3, Nat.mod_lt _ (by decide)⟩, ⟨a.val % 5, Nat.mod_lt _ (by decide)⟩) :=
  sorry

/-- Remark 2.4.3: as `a` ranges over `I_15 = {0, …, 14}`, the pairs `(a mod 3, a mod 5)` range
over all pairs `(a₁, a₂)` with `a₁ ∈ {0, 1, 2}` and `a₂ ∈ {0, …, 4}`, with every pair being hit
exactly once. Formally, the reduction map `residuePair : Fin 15 → Fin 3 × Fin 5` is bijective. -/
theorem residuePair_bijective : Function.Bijective residuePair :=
  sorry

/-- Remark 2.4.3 in the source's own wording: every pair `p` of residues in `I_3 × I_5` is hit
exactly once, i.e. there is a unique `a` in `{0, …, 14}` with `residuePair a = p`. This is the
`∃!` reading of `residuePair_bijective`, recovered by `Function.Bijective.existsUnique`. -/
theorem residuePair_existsUnique (p : Fin 3 × Fin 5) :
    ∃! a : Fin 15, residuePair a = p :=
  sorry

/-- Specification of the first coordinate of the reduction map: for `a` in `{0, …, 14}`, the
first component of `residuePair a` has representative `a mod 3`, matching the `a mod 3` row of
the source table. -/
theorem residuePair_fst_val (a : Fin 15) : (residuePair a).1.val = a.val % 3 :=
  sorry

/-- Specification of the second coordinate of the reduction map: for `a` in `{0, …, 14}`, the
second component of `residuePair a` has representative `a mod 5`, matching the `a mod 5` row of
the source table. -/
theorem residuePair_snd_val (a : Fin 15) : (residuePair a).2.val = a.val % 5 :=
  sorry

/-- Bridge to the canonical owner: under the dictionary `ZMod.finEquiv n : Fin n ≃+* ZMod n`,
the concrete reduction map `residuePair` of this remark is the Chinese remainder equivalence
`ZMod.chineseRemainder` at the moduli `3` and `5`. This identifies `residuePair` with the source's
map `τ` for `n₁ = 3`, `n₂ = 5` (Example 2.4.1). -/
theorem residuePair_eq_chineseRemainder (a : Fin 15) :
    ZMod.chineseRemainder coprime_three_five (ZMod.finEquiv 15 a) =
      (ZMod.finEquiv 3 (residuePair a).1, ZMod.finEquiv 5 (residuePair a).2) :=
  sorry

end CRTPair

-- Canonical owners underlying this remark: the Chinese remainder equivalence for residue rings,
-- the residue-set dictionary `I_m ≃ ZMod m`, and the representative and bijectivity vocabulary
-- used by the declarations above.
#check ZMod.chineseRemainder
#check ZMod.finEquiv
#check ZMod.val_natCast
#check Function.Bijective.existsUnique
#check CRTPair.residuePair
#check CRTPair.residuePair_bijective

end
