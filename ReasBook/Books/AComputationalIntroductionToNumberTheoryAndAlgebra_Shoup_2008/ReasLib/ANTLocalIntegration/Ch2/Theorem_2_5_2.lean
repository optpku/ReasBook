/-
Authors: Yankun Wang
-/

module

public import Mathlib.Data.ZMod.Basic
public import Mathlib.Data.ZMod.QuotientRing
public import Mathlib.Data.ZMod.Units
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch2.Exercise_2_5_1

/-!
# Theorem 2.5.2: the Chinese remainder map

Let `{n_i}_{i = 1}^{k}` be a pairwise relatively prime family of positive integers and let
`n := ∏ i, n_i`. Theorem 2.5.2 studies the Chinese remainder map

`θ : Z_n ⟶ Z_{n_1} × ⋯ × Z_{n_k}`, `[a]_n ↦ ([a]_{n_1}, …, [a]_{n_k})`,

and establishes (i) its definition is unambiguous, (ii) it is bijective, and (iii) it is compatible
with ring operations: (a) `θ(α + β) = (α_1 + β_1, …, α_k + β_k)`, (b) `θ(-α) = (-α_1, …, -α_k)`,
(c) `θ(α β) = (α_1 β_1, …, α_k β_k)`, and (d) `α ∈ Z_n^*` if and only if `α_i ∈ Z_{n_i}^*` for all
`i`, in which case `θ(α⁻¹) = (α_1⁻¹, …, α_k⁻¹)`.

Translation used below: the map `θ` of the theorem is mathlib's `ZMod.prodEquivPi`, the ring
equivalence `ZMod (∏ i, a i) ≃+* Π i, ZMod (a i)` for a `Fintype`-indexed family `a` of pairwise
coprime moduli; the source's finite list `n_1, …, n_k` is the family `a : ι → ℕ` with
`n = ∏ i, a i`; the source's componentwise definition `θ([a]_n) = ([a]_{n_1}, …, [a]_{n_k})` is the
`@[simp]` lemma `ZMod.prodEquivPi_apply`; the source's tuple notation `(α_1, …, α_k)` is recovered
as the function `fun i ↦ ZMod.prodEquivPi a h α i`; and `α ∈ Z_n^*` is a unit of the residue ring,
i.e. a term of the unit group `(ZMod (∏ i, a i))ˣ`. The elementary integer form
`ZMod.chineseRemainder` is the `k = 2` shadow of the same map.

The map is a ring equivalence (`Type`-valued data) supplied entirely by mathlib; the declarations
below are the source-facing predicate companions naming the clauses of the theorem.
-/

public section

open scoped Function

universe u

namespace ZMod

/-- Theorem 2.5.2 (i): the definition of `θ` is unambiguous. Two integer representatives `m`, `m'`
that reduce to the same residue modulo `n = ∏ i, a i` have the same tuple of residues
`([m]_{n_1}, …, [m]_{n_k}) = ([m']_{n_1}, …, [m']_{n_k})`, so `[a]_n ↦ ([a]_{n_1}, …)` is a
well-defined map on residue classes; this is genuine representative-independence, not mere
function congruence. -/
theorem prodEquivPi_apply_cast_eq {ι : Type u} [Fintype ι] (a : ι → ℕ)
    (h : Pairwise (Nat.Coprime on a)) {m m' : ℤ}
    (hmm' : (m : ZMod (∏ i, a i)) = (m' : ZMod (∏ i, a i))) :
    (fun i ↦ (m : ZMod (a i))) = fun i ↦ (m' : ZMod (a i)) :=
  by
    funext i
    let θ := (Pi.evalRingHom (fun j ↦ ZMod (a j)) i).comp (prodEquivPi a h).toRingHom
    simpa only [map_intCast] using congrArg θ hmm'

/-- Component dictionary for part (i): for every integer `m` the Chinese remainder map `θ`
sends the residue `[m]_n` to the tuple of residues `([m]_{n_1}, …, [m]_{n_k})`, i.e.
`θ(m : Z_n) = fun i ↦ (m : Z_{n_i})`. This is the source's defining formula for `θ`, obtained by
specializing the `@[simp]` component lemma `ZMod.prodEquivPi_apply` to the natural reduction
`castHom`. -/
theorem prodEquivPi_apply_intCast {ι : Type u} [Fintype ι] (a : ι → ℕ)
    (h : Pairwise (Nat.Coprime on a)) (m : ℤ) :
    prodEquivPi a h (m : ZMod (∏ i, a i)) = fun i ↦ (m : ZMod (a i)) :=
  by
    exact map_intCast (prodEquivPi a h) m

/-- Theorem 2.5.2 (ii): the Chinese remainder map `θ : Z_n ⟶ Z_{n_1} × ⋯ × Z_{n_k}` is bijective.
This is the content of the Chinese remainder theorem: every tuple of residues
`(α_1, …, α_k)` arises from a unique `[a]_n`. -/
theorem prodEquivPi_bijective {ι : Type u} [Fintype ι] (a : ι → ℕ)
    (h : Pairwise (Nat.Coprime on a)) :
    Function.Bijective (prodEquivPi a h) :=
  by
    exact (prodEquivPi a h).bijective

/-- Theorem 2.5.2 (iii.a): the Chinese remainder map `θ` is additive, `θ(α + β) = θ(α) + θ(β)`.
Componentwise, if `θ(α) = (α_1, …, α_k)` and `θ(β) = (β_1, …, β_k)`, this is the source's identity
`θ(α + β) = (α_1 + β_1, …, α_k + β_k)`. -/
theorem prodEquivPi_add {ι : Type u} [Fintype ι] (a : ι → ℕ)
    (h : Pairwise (Nat.Coprime on a)) (α β : ZMod (∏ i, a i)) :
    prodEquivPi a h (α + β) = prodEquivPi a h α + prodEquivPi a h β :=
  by
    exact map_add (prodEquivPi a h) α β

/-- Theorem 2.5.2 (iii.b): the Chinese remainder map `θ` commutes with negation,
`θ(-α) = -θ(α)`. Componentwise, if `θ(α) = (α_1, …, α_k)`, this is the source's identity
`θ(-α) = (-α_1, …, -α_k)`. -/
theorem prodEquivPi_neg {ι : Type u} [Fintype ι] (a : ι → ℕ)
    (h : Pairwise (Nat.Coprime on a)) (α : ZMod (∏ i, a i)) :
    prodEquivPi a h (-α) = -prodEquivPi a h α :=
  by
    exact map_neg (prodEquivPi a h) α

/-- Theorem 2.5.2 (iii.c): the Chinese remainder map `θ` is multiplicative,
`θ(α β) = θ(α) θ(β)`. Componentwise, if `θ(α) = (α_1, …, α_k)` and `θ(β) = (β_1, …, β_k)`, this
is the source's identity `θ(α β) = (α_1 β_1, …, α_k β_k)`. -/
theorem prodEquivPi_mul {ι : Type u} [Fintype ι] (a : ι → ℕ)
    (h : Pairwise (Nat.Coprime on a)) (α β : ZMod (∏ i, a i)) :
    prodEquivPi a h (α * β) = prodEquivPi a h α * prodEquivPi a h β :=
  map_mul (prodEquivPi a h) α β

/-- Theorem 2.5.2 (iii.d), first half: `α ∈ Z_n^*` if and only if every component `α_i` lies in
`Z_{n_i}^*`. Concretely, the residue `α : Z_n` is a unit exactly when each `θ(α) i : Z_{n_i}` is a
unit, i.e. `α` is coprime to `n = ∏ i, a i` iff it is coprime to each `n_i`. -/
theorem prodEquivPi_isUnit_iff {ι : Type u} [Fintype ι] (a : ι → ℕ)
    (h : Pairwise (Nat.Coprime on a)) (α : ZMod (∏ i, a i)) :
    IsUnit α ↔ ∀ i, IsUnit (prodEquivPi a h α i) :=
  by
    let θ := prodEquivPi a h
    constructor
    · intro hu i
      exact hu.map ((Pi.evalRingHom (fun j ↦ ZMod (a j)) i).comp θ.toRingHom)
    · intro hu
      classical
      choose v hv using hu
      let w : (Π i, ZMod (a i))ˣ :=
        { val := fun i => (v i : ZMod (a i))
          inv := fun i => (((v i)⁻¹ : (ZMod (a i))ˣ) : ZMod (a i))
          val_inv := funext fun i => (v i).val_inv
          inv_val := funext fun i => (v i).inv_val }
      exact (MulEquiv.isUnit_map θ).mp ⟨w, funext hv⟩

/-- Theorem 2.5.2 (iii.d), second half: if `u ∈ Z_n^*` then `θ(u⁻¹) = (α_1⁻¹, …, α_k⁻¹)`, where
`θ(u) = (α_1, …, α_k)`. The `i`-th component of the unit tuple of `u⁻¹` is the inverse of the
`i`-th component of the unit tuple of `u`; this is stated through the units bridge
`prodEquivPi_units`, whose underlying function is the restriction of `θ` to the unit groups. -/
theorem prodEquivPi_inv {ι : Type u} [Fintype ι] (a : ι → ℕ)
    (h : Pairwise (Nat.Coprime on a)) (u : (ZMod (∏ i, a i))ˣ) :
    ((prodEquivPi_units a h u⁻¹ : (Π i, ZMod (a i))ˣ) : Π i, ZMod (a i))
      = fun i ↦ (((prodEquivPi_units a h u : (Π i, ZMod (a i))ˣ) : Π i, ZMod (a i)) i)⁻¹ :=
  by
    rw [map_inv]
    funext i
    exact (ZMod.inv_coe_unit (Units.map (Pi.evalMonoidHom (fun j ↦ ZMod (a j)) i)
      (prodEquivPi_units a h u))).symm

-- Canonical mathlib owners underlying Theorem 2.5.2: the Chinese remainder map `θ`, its
-- componentwise definition, the two-modulus shadow, and the coprime/unit dictionary.
#check ZMod.prodEquivPi
#check ZMod.prodEquivPi_apply
#check ZMod.chineseRemainder
#check ZMod.isUnit_iff_coprime
#check ZMod.unitOfCoprime
#check IsUnit

end ZMod

end
