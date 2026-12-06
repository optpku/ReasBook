/-
Authors: Yankun Wang
-/

module

public import Mathlib.Algebra.Group.Subgroup.ZPowers.Basic
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch15.Assumption_15_2_1_PrimeUnits
public import Mathlib.NumberTheory.PrimeCounting

/-!
# Exercise 15.2.2 (foundation): the Stage-1 relations of Algorithm SEDL

Shoup, §15.2 *An algorithm for discrete logarithms*. With `p`, `q` primes, `q ∣ p - 1`,
`q ∤ ((p - 1) / q)`, a generator `γ` of a subgroup `G ≤ Z_p^*` of order `q`, `α ∈ G`, and
`H ≤ Z_p^*` the subgroup of order `m := (p - 1) / q` (the image of the `q`-power map), the first
stage of Algorithm SEDL collects relations

> `γ^{rᵢ} α^{sᵢ} δᵢ = π₁^{eᵢ₁} ⋯ π_k^{eᵢ_k}`   (15.2)

for `i = 1, …, k + 1`, where `rᵢ, sᵢ, eᵢ₁, …, eᵢ_k ∈ ℤ` and `δᵢ ∈ H`. The primes `p₁, …, p_k`
enumerate the primes up to the smoothness parameter `y`, and `πⱼ = [pⱼ]_p`.

Translation. The single relation (15.2) is the core owner `SedlRelation`: integer exponents
`r`, `s`, the exponent vector `e : Fin k → ℤ`, the shift `δ`, the membership `hδ : δ ∈ H`, and the
displayed group equality. The source's sampling `δᵢ := δ̂ᵢ^q` is a special case of `δᵢ ∈ H`; the
subgroup `H = (powMonoidHom q).range` is bridged to the image of the `q`-power map by
`discreteLogShiftMem_iff`. The prime enumeration is `SedlPrimes`, which records `y < p`, each
enumerated prime is an actual prime `≤ y`, and `πⱼ = [pⱼ]_p` is tied to the enumeration by `coe_pi`.
The `k + 1`-indexed family is `SedlRelations`, with `ofRelations` as its construct.
-/

public section

namespace Ch15

/-- The prime enumeration `p₁, …, p_k` of the first stage of Algorithm SEDL: a smoothness parameter
`y` with `y < p`, and an enumeration of `k` primes, each at most `y`. -/
structure SedlPrimes (p : ℕ) where
  /-- The smoothness parameter `y` of Algorithm SEDL. -/
  y : ℕ
  /-- The index bound `k`, the number of primes up to `y`. -/
  k : ℕ
  /-- The enumerated primes `p₁, …, p_k`. -/
  primes : Fin k → ℕ
  /-- The standing assumption `y < p` of §15.2. -/
  hy : isSmoothnessParameter p y
  /-- Each `pⱼ` is an honest prime at most `y`: the members of `Nat.primesLE y`. -/
  mem_primesLE : ∀ j, primes j ∈ Nat.primesLE y

/-- Companion for `SedlPrimes`: every enumerated `pⱼ` is an honest prime at most the smoothness
parameter `y`. -/
theorem SedlPrimes.prime_le {p : ℕ} (P : SedlPrimes p) (j : Fin P.k) :
    (P.primes j).Prime ∧ P.primes j ≤ P.y :=
  sorry

/-- Companion for `SedlPrimes`: the index bound `k` is the cardinality of the primes up to `y`. -/
theorem SedlPrimes.k_eq_card {p : ℕ} (P : SedlPrimes p) :
    P.k = (Nat.primesLE P.y).card :=
  sorry

/-- The source unit `πⱼ := [pⱼ]_p ∈ Z_p^*` of an enumeration `P` of the primes up to `y`. -/
noncomputable def SedlPrimes.pi {p : ℕ} (P : SedlPrimes p) (j : Fin P.k) : (ZMod p)ˣ :=
  ZMod.unitOfCoprime (P.primes j) (by
    obtain ⟨hjy, hjprime⟩ := Nat.mem_primesLE.mp (P.mem_primesLE j)
    exact (Nat.Prime.coprime_iff_not_dvd hjprime).mpr (by
      intro hdvd
      sorry))

/-- The display `πⱼ := [pⱼ]_p`, read inside `ZMod p`: the unit attached to an enumerated prime
coerces to the residue of that prime. -/
theorem SedlPrimes.coe_pi {p : ℕ} (P : SedlPrimes p) (j : Fin P.k) :
    (P.pi j : ZMod p) = (P.primes j : ZMod p) :=
  sorry

/-- The relation (15.2) of the first stage of Algorithm SEDL: integers `rᵢ, sᵢ` and an exponent
vector `eᵢ : Fin k → ℤ` with

`γ ^ rᵢ * α ^ sᵢ * δᵢ = ∏ j, π (P.primes j) ^ (eᵢ j)`   and   `δᵢ ∈ H`. -/
structure SedlRelation (p : ℕ) (γ α : (ZMod p)ˣ) (H : Subgroup (ZMod p)ˣ)
    (P : SedlPrimes p) (π : ℕ → (ZMod p)ˣ) : Type where
  /-- The integer exponent `rᵢ` of `γ`. -/
  r : ℤ
  /-- The integer exponent `sᵢ` of `α`. -/
  s : ℤ
  /-- The exponent vector `(eᵢ₁, …, eᵢ_k) ∈ ℤ^k` of `π₁, …, π_k`. -/
  e : Fin P.k → ℤ
  /-- The shift `δᵢ ∈ Z_p^*` of the relation. -/
  δ : (ZMod p)ˣ
  /-- The source condition `δᵢ ∈ H`. -/
  hδ : δ ∈ H
  /-- The displayed relation (15.2) `γ^{rᵢ} α^{sᵢ} δᵢ = π₁^{eᵢ₁} ⋯ π_k^{eᵢ_k}`. -/
  relation : γ ^ r * α ^ s * δ = ∏ j, π (P.primes j) ^ (e j)

/-- Constructor for `SedlRelation` from the primitive source data `rᵢ, sᵢ, eᵢ, δᵢ` together with
the membership `δᵢ ∈ H` and the displayed relation (15.2). -/
def SedlRelation.bmake (p : ℕ) (γ α : (ZMod p)ˣ) (H : Subgroup (ZMod p)ˣ)
    (P : SedlPrimes p) (π : ℕ → (ZMod p)ˣ) (r s : ℤ) (e : Fin P.k → ℤ)
    (δ : (ZMod p)ˣ) (hδ : δ ∈ H)
    (h : γ ^ r * α ^ s * δ = ∏ j, π (P.primes j) ^ (e j)) :
    SedlRelation p γ α H P π :=
  ⟨r, s, e, δ, hδ, h⟩

/-- The exponent vector `vᵢ := (eᵢ₁, …, eᵢ_k)` of a relation (15.2), read as a function of the
prime index. -/
def SedlRelation.exp {p : ℕ} {γ α : (ZMod p)ˣ} {H : Subgroup (ZMod p)ˣ}
    {P : SedlPrimes p} {π : ℕ → (ZMod p)ˣ}
    (R : SedlRelation p γ α H P π) : Fin P.k → ℤ :=
  R.e

/-- Projection companion for `SedlRelation.exp`: the exponent vector of `R` is its coordinate
function `R.e`. -/
theorem sedlRelation_exp {p : ℕ} {γ α : (ZMod p)ˣ} {H : Subgroup (ZMod p)ˣ}
    {P : SedlPrimes p} {π : ℕ → (ZMod p)ˣ}
    (R : SedlRelation p γ α H P π) :
    R.exp = R.e :=
  sorry

/-- Companion exposing the displayed relation (15.2) of `R` with all data projected:
`γ ^ R.r * α ^ R.s * R.δ = ∏ j, π (P.primes j) ^ (R.exp j)`. -/
theorem sedlRelation_relation {p : ℕ} {γ α : (ZMod p)ˣ} {H : Subgroup (ZMod p)ˣ}
    {P : SedlPrimes p} {π : ℕ → (ZMod p)ˣ}
    (R : SedlRelation p γ α H P π) :
    γ ^ R.r * α ^ R.s * R.δ = ∏ j, π (P.primes j) ^ (R.exp j) :=
  sorry

/-- The relations (15.2) of the first stage of Algorithm SEDL, `k + 1` of them, indexed by
`i = 1, …, k + 1` (zero-based `i : Fin (P.k + 1)`). -/
structure SedlRelations (p : ℕ) (γ α : (ZMod p)ˣ) (H : Subgroup (ZMod p)ˣ)
    (P : SedlPrimes p) (π : ℕ → (ZMod p)ˣ) where
  /-- The family of relations (15.2), indexed by `i = 1, …, k + 1`. -/
  rel : Fin (P.k + 1) → SedlRelation p γ α H P π

/-- Constructor for `SedlRelations` from a `k + 1`-indexed family of individual relations (15.2). -/
def SedlRelations.ofRelations (p : ℕ) (γ α : (ZMod p)ˣ) (H : Subgroup (ZMod p)ˣ)
    (P : SedlPrimes p) (π : ℕ → (ZMod p)ˣ)
    (rel : Fin (P.k + 1) → SedlRelation p γ α H P π) :
    SedlRelations p γ α H P π :=
  ⟨rel⟩

/-- Coordinatewise form of (15.2) for the `i`-th member of the family, with its shift in `H` and
the displayed equality exposed. -/
theorem sedlRelations_relation {p : ℕ} {γ α : (ZMod p)ˣ} {H : Subgroup (ZMod p)ˣ}
    {P : SedlPrimes p} {π : ℕ → (ZMod p)ˣ}
    (S : SedlRelations p γ α H P π) (i : Fin (P.k + 1)) :
    γ ^ (S.rel i).r * α ^ (S.rel i).s * (S.rel i).δ
      = ∏ j, π (P.primes j) ^ ((S.rel i).exp j) :=
  sorry

/-- Coordinatewise source condition: the `i`-th shift `δᵢ` of a Stage-1 family lies in `H`. -/
theorem sedlRelations_shift_mem_H {p : ℕ} {γ α : (ZMod p)ˣ} {H : Subgroup (ZMod p)ˣ}
    {P : SedlPrimes p} {π : ℕ → (ZMod p)ˣ}
    (S : SedlRelations p γ α H P π) (i : Fin (P.k + 1)) :
    (S.rel i).δ ∈ H :=
  sorry

/-- `H` is closed under products, so the product `δ := ∏ᵢ δᵢ^{cᵢ}` of shifts in `H` (the Stage-2
assembly of `k + 1` relations (15.2)) again lies in `H`. -/
theorem sedlRelation_prod_mem_H (p : ℕ) (H : Subgroup (ZMod p)ˣ) {k : ℕ}
    (δ : Fin (k + 1) → (ZMod p)ˣ) (hδ : ∀ i, δ i ∈ H) (c : Fin (k + 1) → ℤ) :
    ∏ i, δ i ^ (c i) ∈ H :=
  H.prod_mem (fun i _ ↦ H.zpow_mem (hδ i) (c i))

/-- Complement companion (15.2): `H` is abelian, so multiplying `R.δ` onto the right of a relation
whose right-hand product lies in `H` gives `γ ^ R.r * α ^ R.s ∈ H`, i.e.
`(γ ^ R.r * α ^ R.s)⁻¹ ∈ H`. -/
theorem sedlRelation_left_mem_H {p : ℕ} {γ α : (ZMod p)ˣ} {H : Subgroup (ZMod p)ˣ}
    {P : SedlPrimes p} {π : ℕ → (ZMod p)ˣ}
    (R : SedlRelation p γ α H P π)
    (hright : (∏ j, π (P.primes j) ^ (R.exp j)) ∈ H) :
    γ ^ R.r * α ^ R.s ∈ H :=
  sorry

/-- The source's sampling `δᵢ := δ̂ᵢ^q` lands in `H` when `H = (powMonoidHom q).range`, i.e.
`H` is the image of the `q`-power map on `Z_p^*`. -/
theorem discreteLogShiftMem (p q : ℕ) (H : Subgroup (ZMod p)ˣ)
    (hH : H = (powMonoidHom q).range) (δhat : (ZMod p)ˣ) :
    δhat ^ q ∈ H :=
  hH.symm ▸ MonoidHom.mem_range.mpr ⟨δhat, rfl⟩

/-- The generator view of `H`: when `H = (powMonoidHom q).range`, membership `δ ∈ H` is exactly
the image of the source's sampled shift `δ := δ̂ ^ q`. -/
theorem discreteLogShiftMem_iff (p q : ℕ) (H : Subgroup (ZMod p)ˣ)
    (hH : H = (powMonoidHom q).range) (δ : (ZMod p)ˣ) :
    δ ∈ H ↔ ∃ δhat : (ZMod p)ˣ, δhat ^ q = δ := by
  rw [hH]
  exact MonoidHom.mem_range

/-- The SEDL setup of §15.2: `p` and `q` are primes, `q ∣ p - 1`, `q ∤ ((p - 1) / q)`, `γ`
generates the order-`q` subgroup `G = Subgroup.zpowers γ`, `α ∈ G`, and `H` is the source subgroup
of order `m = (p - 1) / q`, the image of the `q`-power map. -/
structure SedlSetup (p q : ℕ) where
  /-- `p` is prime. -/
  hp : p.Prime
  /-- `q` is prime. -/
  hq : q.Prime
  /-- `q` divides `p - 1`, so `H` has order `m := (p - 1) / q`. -/
  hq_dvd : q ∣ p - 1
  /-- `q ∤ m`, so `γ` of order `q` and `H` of order `m` intersect trivially. -/
  hq_not_dvd : ¬q ∣ (p - 1) / q
  /-- The generator `γ` of the order-`q` subgroup `G = Subgroup.zpowers γ`. -/
  γ : (ZMod p)ˣ
  /-- The source element `α ∈ G`. -/
  α : (ZMod p)ˣ
  /-- `γ` generates the order-`q` subgroup `G`. -/
  hγ : orderOf γ = q
  /-- The source element `α` lies in `G = Subgroup.zpowers γ`. -/
  hα : α ∈ Subgroup.zpowers γ
  /-- The source subgroup `H`, the image of the `q`-power map, of order `m = (p - 1) / q`. -/
  H : Subgroup (ZMod p)ˣ
  /-- The defining identification `H = (powMonoidHom q).range`. -/
  hH : H = (powMonoidHom q).range

/-- Companion for `SedlSetup`: `H` is the subgroup of `m := (p - 1) / q`-th powers, i.e. exactly the
image of the `q`-power map. -/
theorem SedlSetup.mem_H_iff {p q : ℕ} (S : SedlSetup p q) (δ : (ZMod p)ˣ) :
    δ ∈ S.H ↔ ∃ δhat : (ZMod p)ˣ, δhat ^ q = δ :=
  sorry

/-- Complement companion (15.2): when the right-hand product `∏ⱼ πⱼ^{eⱼ}` of a relation (15.2) lies
in `H`, the relation gives `γ ^ R.r * α ^ R.s ∈ H`. -/
theorem SedlSetup.left_mem_H {p q : ℕ} {γ α : (ZMod p)ˣ} {H : Subgroup (ZMod p)ˣ}
    {P : SedlPrimes p} {π : ℕ → (ZMod p)ˣ}
    (R : SedlRelation p γ α H P π)
    (hright : (∏ j, π (P.primes j) ^ (R.exp j)) ∈ H) :
    γ ^ R.r * α ^ R.s ∈ H :=
  sorry

end Ch15

end

-- Canonical owners behind (15.2): the prime unit `πⱼ = [pⱼ]_p`, the subgroup `H` as the
-- `q`-power image (with its generator view), the relation owner, and its family.
#check @Ch15.primeUnit
#check @Ch15.primeUnit_coe
#check @powMonoidHom
#check @Subgroup.zpowers
#check @Subgroup.mem_zpowers
#check @Ch15.SedlPrimes
#check @Ch15.SedlPrimes.pi
#check @Ch15.SedlPrimes.coe_pi
#check @Ch15.SedlRelation
#check @Ch15.SedlRelation.bmake
#check @Ch15.SedlRelations
#check @Ch15.SedlRelations.ofRelations
#check @Ch15.SedlSetup
#check @Ch15.discreteLogShiftMem_iff
