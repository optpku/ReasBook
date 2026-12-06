/-
Authors: Yankun Wang
-/

module

public import Mathlib.Data.ZMod.Basic
public import Mathlib.Data.ZMod.QuotientRing

/-!
# Remark 2.4.2: the residue reduction map `I_n → I_{n₁} × ⋯ × I_{n_k}` is a bijection

Let `{n_i}_{i = 1}^{k}` be a pairwise relatively prime family of positive integers and set
`n := n_1 ⋯ n_k`. The source (Remark 2.4.2, following Notation 2.4.1 of §2.4) considers the map

`τ : I_n ⟶ I_{n_1} × ⋯ × I_{n_k}`, `a ↦ (a mod n_1, …, a mod n_k)`,

and asserts that it *is a bijection*: as `a` ranges over the residue range `I_n = {0, …, n - 1}`,
the tuples of remainders range over all tuples `(a_1, …, a_k)` with `a_i ∈ I_{n_i}`, each being hit
exactly once. This is the source's concrete restatement of the Chinese remainder theorem, packaged
as a bijection between the residue-index sets `I_m` rather than as a ring isomorphism.

Translation used below: the source's index set `I_m = {0, …, m - 1}` is the finite type `Fin m`
(see `Ch2/Notation_2_4_1_IndexSet.lean`); the source's finite list `n_1, …, n_k` is the family
`a : ι → ℕ` indexed by a `Fintype`, with product modulus `∏ i, a i`; the source's "relatively prime
in pairs" is the canonical condition `Pairwise (Nat.Coprime on a)`; the source's positivity of the
moduli is the ambient instance `[∀ i, NeZero (a i)]`; and the source's map `τ` is
`ZMod.crtReduction`, whose `i`-th component carries the representative `(j : ℕ) % a i`, i.e. the
source's `a mod n_i`, as recorded by `ZMod.crtReduction_apply_val`.

The canonical mathematical owner of the underlying ring-theoretic Chinese remainder map is
mathlib's `ZMod.prodEquivPi : ZMod (∏ i, a i) ≃+* Π i, ZMod (a i)`, whose components are the
residues `castHom … b`, and `ZMod.crtReduction_eq_prodEquivPi` identifies the source map with it
under the residue-set dictionary `ZMod.finEquiv : Fin m ≃+* ZMod m`. The labelled bijection
`ZMod.crtReduction_bijective` is the source assertion, and the companions split it into its
injective, surjective, and unique-existence readings.
-/

public section

open scoped Function

universe u

namespace ZMod

/-- The source's residue reduction map `τ`: for a family `a` of pairwise relatively
prime positive integers, the element `j` of the residue range `I_{∏ i, a i} = Fin (∏ i, a i)` is
sent to the tuple of its remainders `(j mod a i)_i` in `Π i, Fin (a i)`. The modulus `a i` is a
positive integer, recorded by the ambient instance `[∀ i, NeZero (a i)]`, so that the bound
proof `(j : ℕ) % a i < a i` is available and each target component `Fin (a i)` is well-formed. The
component representatives are pinned by `crtReduction_apply_val`. -/
def crtReduction {ι : Type u} [Fintype ι] (a : ι → ℕ) [∀ i, NeZero (a i)] :
    Fin (∏ i, a i) → Π i, Fin (a i) :=
  fun j i ↦ ⟨(j : ℕ) % a i, Nat.mod_lt _ (Nat.pos_of_ne_zero (NeZero.ne (a i)))⟩

/-- Value specification of the residue reduction map: the `i`-th component of
`ZMod.crtReduction a j` has representative `(j : ℕ) % a i`, matching the source's defining
formula `a ↦ (a mod n_1, …, a mod n_k)` for the reduction map `τ`. -/
theorem crtReduction_apply_val {ι : Type u} [Fintype ι] (a : ι → ℕ)
    [∀ i, NeZero (a i)] (j : Fin (∏ i, a i)) (i : ι) :
    ((crtReduction a j) i : ℕ) = (j : ℕ) % a i :=
  sorry

/-- Remark 2.4.2: for a pairwise relatively prime family `{n_i}_{i = 1}^{k}` of positive integers
with product `n := ∏ i, a i`, the residue reduction map
`τ : I_n → I_{n_1} × ⋯ × I_{n_k}`, `a ↦ (a mod n_1, …, a mod n_k)`, is a bijection. Formally, the
map `ZMod.crtReduction a : Fin (∏ i, a i) → Π i, Fin (a i)` is a bijection. -/
theorem crtReduction_bijective {ι : Type u} [Fintype ι] (a : ι → ℕ)
    [∀ i, NeZero (a i)] (h : Pairwise (Nat.Coprime on a)) :
    Function.Bijective (crtReduction a) :=
  sorry

/-- The "exactly once" half of the residue reduction map: two elements `j`, `j'` of the residue
range `I_n = {0, …, n - 1}` with the same tuple of remainders
`(j mod n_i)_i = (j' mod n_i)_i` are equal, i.e. `ZMod.crtReduction a` is injective. -/
theorem crtReduction_injective {ι : Type u} [Fintype ι] (a : ι → ℕ)
    [∀ i, NeZero (a i)] (h : Pairwise (Nat.Coprime on a)) :
    Function.Injective (crtReduction a) :=
  sorry

/-- The "range over all tuples" half of the residue reduction map: every tuple `p` of remainders
with `p i ∈ I_{n_i}` occurs as `(j mod n_i)_i` for some `j ∈ I_n`, i.e. `ZMod.crtReduction a`
is surjective. -/
theorem crtReduction_surjective {ι : Type u} [Fintype ι] (a : ι → ℕ)
    [∀ i, NeZero (a i)] (h : Pairwise (Nat.Coprime on a)) :
    Function.Surjective (crtReduction a) :=
  sorry

/-- The "hit exactly once" reading of the residue reduction map: every tuple `p` of remainders in
`I_{n_1} × ⋯ × I_{n_k}` is hit by a unique element `j` of `I_n = {0, …, n - 1}`, i.e.
`ZMod.crtReduction a j = p` for exactly one `j`. -/
theorem crtReduction_existsUnique {ι : Type u} [Fintype ι] (a : ι → ℕ)
    [∀ i, NeZero (a i)] (h : Pairwise (Nat.Coprime on a))
    (p : Π i, Fin (a i)) :
    ∃! j : Fin (∏ i, a i), crtReduction a j = p :=
  sorry

/-- Bridge to the canonical owner, at the level of the residue rings: for a pairwise relatively
prime family `a` of nonzero moduli, the `i`-th component of the canonical Chinese remainder ring
equivalence `ZMod.prodEquivPi a h` applied to `((j : ℕ) : ZMod (∏ i, a i))` is the residue of `j`
modulo `a i`, i.e. the image of the `i`-th component `a mod n_i` of the source map under the
residue-set dictionary `ZMod.finEquiv : Fin (a i) ≃+* ZMod (a i)`. This identifies the source's
reduction map `τ` with mathlib's `ZMod.prodEquivPi`. -/
theorem crtReduction_eq_prodEquivPi {ι : Type u} [Fintype ι] (a : ι → ℕ)
    [∀ i, NeZero (a i)] (h : Pairwise (Nat.Coprime on a))
    (j : Fin (∏ i, a i)) (i : ι) :
    prodEquivPi a h ((j : ℕ) : ZMod (∏ i, a i)) i =
      (finEquiv (a i)) (crtReduction a j i) :=
  sorry

end ZMod

end
