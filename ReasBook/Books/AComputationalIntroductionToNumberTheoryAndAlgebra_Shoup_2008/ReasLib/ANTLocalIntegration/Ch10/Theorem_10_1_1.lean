/-
Authors: Yankun Wang
-/

module

public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch10.Definition_10_1_3_Carmichael
public import Mathlib.Algebra.Group.Subgroup.Ker
public import Mathlib.GroupTheory.OrderOfElement
import Mathlib.FieldTheory.Finite.Basic

/-!
# Theorem 10.1 (source §10.2)

Source: *"If `n` is prime, then `Lₙ = Zₙ*`. If `n` is composite and `Lₙ ⊊ Zₙ*`, then
`|Lₙ| ≤ (n-1)/2`."* Here `Lₙ` is the existing chapter owner `Ch10.fermatSet n` (the set
`{α ∈ Zₙ⁺ : α^(n-1) = 1}`, Definition 10.1.2) and `Zₙ*` is the underlying-residue range of the
unit group `(ZMod n)ˣ`.

The proof identifies `Lₙ` with the kernel of the `(n-1)`-power map on `Zₙ*`, i.e. the bundled
subgroup `Ch10.powerKernel n`, and uses divisibility of subgroup orders. The two logically
independent clauses are the atomic labeled declarations `prime_fermatSet_eq_units` and
`composite_fermatSet_card_le`; the kernel-level forms are companions, and
`powerKernel_coe_eq_fermatSet` / `card_fermatSet_eq_card_powerKernel` transport between the layers.
Statements only; deferred proof bodies are exactly `:= sorry`.
-/

@[expose] public section

namespace Ch10

/-- The bundled subgroup of `Zₙ* = (ZMod n)ˣ`: the kernel of the monoid homomorphism
`u ↦ u ^ (n - 1)`, i.e. the source's `Lₙ` read inside the unit group. -/
def powerKernel (n : ℕ) : Subgroup (ZMod n)ˣ :=
  (powMonoidHom (n - 1)).ker

/-- Membership specification for `powerKernel`: a unit `u` of `ZMod n` lies in the power kernel if
and only if `u ^ (n - 1) = 1`, the source's defining formula on `Zₙ*`. -/
theorem mem_powerKernel {n : ℕ} (u : (ZMod n)ˣ) :
    u ∈ powerKernel n ↔ u ^ (n - 1) = 1 :=
  Iff.rfl

/-- Bridge from `powerKernel` to the source's set `Lₙ`: a unit lies in `powerKernel n` if and only
if its underlying residue lies in `fermatSet n`. -/
theorem mem_powerKernel_iff_mem_fermatSet {n : ℕ} (hn : 1 < n) (u : (ZMod n)ˣ) :
    u ∈ powerKernel n ↔ (u : ZMod n) ∈ fermatSet n :=
  by
    letI : Fact (1 < n) := ⟨hn⟩
    rw [mem_powerKernel, mem_fermatSet]
    constructor
    · intro hu
      refine ⟨Units.ne_zero _, ?_⟩
      simpa using congrArg (fun x : (ZMod n)ˣ ↦ (x : ZMod n)) hu
    · intro ha
      apply Units.ext
      simpa using ha.2

/-- Cardinality lemma behind the source's halving step: in a nontrivial finite group, a subgroup
that is neither the top subgroup nor the bottom subgroup has order at most half the order of the
group. -/
theorem card_le_half_of_ne_top {G : Type u} [Group G] [Finite G] [Nontrivial G]
    {H : Subgroup G} (hbot : H ≠ ⊥) (hH : H ≠ ⊤) :
    Nat.card H ≤ Nat.card G / 2 :=
  by
    have h0 : H.index ≠ 0 := Subgroup.index_ne_zero_of_finite
    have h1 : H.index ≠ 1 := fun h ↦ hH (Subgroup.index_eq_one.mp h)
    have hi : 2 ≤ H.index := by omega
    have hh : Nat.card H * 2 ≤ Nat.card G := by
      calc
        Nat.card H * 2 ≤ Nat.card H * H.index := Nat.mul_le_mul_left _ hi
        _ = Nat.card G := H.card_mul_index
    omega

/-- **Theorem 10.1.1 (1).** If `n` is prime, the source's set `Lₙ = fermatSet n` is all of
`Zₙ*`, represented as the underlying-residue range
`Set.range (fun u : (ZMod n)ˣ ↦ (u : ZMod n))` of the unit group. The modulus hypothesis
`1 < n` is kept explicit as it is implicit in the source's notion of `Zₙ⁺`. -/
theorem prime_fermatSet_eq_units {n : ℕ} (hcomp : 1 < n) (hn : n.Prime) :
    fermatSet n = Set.range (fun u : (ZMod n)ˣ ↦ (u : ZMod n)) :=
  by
    letI : Fact n.Prime := ⟨hn⟩
    ext y
    rw [Set.mem_range]
    constructor
    · intro hy
      exact ⟨Units.mk0 y ((mem_fermatSet n y).mp hy).1, rfl⟩
    · rintro ⟨u, rfl⟩
      exact (mem_powerKernel_iff_mem_fermatSet hcomp u).mp
        ((mem_powerKernel u).mpr (ZMod.units_pow_card_sub_one_eq_one n u))

/-- **Theorem 10.1.1 (2).** If `n` is composite and the source's set `Lₙ = fermatSet n` is
properly contained in `Zₙ* = Set.range (fun u : (ZMod n)ˣ ↦ (u : ZMod n))`, then
`|Lₙ| ≤ (n - 1) / 2`, with cardinality `Nat.card` on the subtype of `Lₙ` and natural-number
division. The strict containment hypothesis is essential as in the source. -/
theorem composite_fermatSet_card_le {n : ℕ} (hcomp : 1 < n) (hc : ¬ n.Prime)
    (hproper : fermatSet n ⊂ Set.range (fun u : (ZMod n)ˣ ↦ (u : ZMod n))) :
    Nat.card {a : ZMod n // a ∈ fermatSet n} ≤ (n - 1) / 2 :=
  by
    classical
    letI : NeZero n := ⟨by omega⟩
    have hsub (a : {a : ZMod n // a ∈ fermatSet n}) : ∃ u : (ZMod n)ˣ, (u : ZMod n) = a :=
      hproper.le a.2
    let f : {a : ZMod n // a ∈ fermatSet n} → powerKernel n := fun a ↦
      ⟨(hsub a).choose, (mem_powerKernel_iff_mem_fermatSet hcomp _).mpr
        ((hsub a).choose_spec.symm ▸ a.2)⟩
    have hf : Function.Injective f := by
      intro a b hab
      apply Subtype.ext
      exact (hsub a).choose_spec.symm.trans
        ((congrArg (fun x : powerKernel n ↦ (((x : (ZMod n)ˣ)) : ZMod n)) hab).trans
          (hsub b).choose_spec)
    have hh : powerKernel n ≠ ⊤ := by
      intro h
      apply hproper.not_ge
      rintro a ⟨u, rfl⟩
      apply (mem_powerKernel_iff_mem_fermatSet hcomp u).mp
      simp only [h, Subgroup.mem_top]
    have h0 : (powerKernel n).index ≠ 0 := Subgroup.index_ne_zero_of_finite
    have h1 : (powerKernel n).index ≠ 1 := fun h ↦ hh (Subgroup.index_eq_one.mp h)
    have hi : 2 ≤ (powerKernel n).index := by omega
    have hb : Nat.card (powerKernel n) * 2 ≤ Nat.card ((ZMod n)ˣ) := by
      calc
        Nat.card (powerKernel n) * 2 ≤ Nat.card (powerKernel n) * (powerKernel n).index :=
          Nat.mul_le_mul_left _ hi
        _ = Nat.card ((ZMod n)ˣ) := (powerKernel n).card_mul_index
    have hc' : Nat.card ((ZMod n)ˣ) < n := by
      rw [Nat.card_eq_fintype_card, ZMod.card_units_eq_totient]
      exact Nat.totient_lt n hcomp
    have ha := Nat.card_le_card_of_injective f hf
    omega

/-- The underlying-residue set of the kernel subgroup `powerKernel n` is exactly the source's set
`Lₙ = fermatSet n`. -/
theorem powerKernel_coe_eq_fermatSet (n : ℕ) (hn : 1 < n) :
    {a : ZMod n | ∃ u ∈ powerKernel n, (u : ZMod n) = a} = fermatSet n :=
  by
    ext a
    constructor
    · rintro ⟨u, hu, rfl⟩
      exact (mem_powerKernel_iff_mem_fermatSet hn u).mp hu
    · intro ha
      obtain ⟨u, rfl⟩ := IsUnit.of_pow_eq_one ((mem_fermatSet n a).mp ha).2 (by omega : n - 1 ≠ 0)
      exact ⟨u, (mem_powerKernel_iff_mem_fermatSet hn u).mpr ha, rfl⟩

/-- Cardinality transport from the source's set `Lₙ` to the kernel subgroup: the number of
residues in `fermatSet n` equals `Nat.card (powerKernel n)`. -/
theorem card_fermatSet_eq_card_powerKernel (n : ℕ) (hn : 1 < n) :
    Nat.card {a : ZMod n // a ∈ fermatSet n} = Nat.card (powerKernel n) :=
  by
    let f : powerKernel n → {a : ZMod n // a ∈ fermatSet n} := fun a ↦
      ⟨(a : (ZMod n)ˣ), (mem_powerKernel_iff_mem_fermatSet hn _).mp a.2⟩
    have hi : Function.Injective f := by
      intro a b hab
      apply Subtype.ext
      apply Units.ext
      exact congrArg Subtype.val hab
    have hs : Function.Surjective f := by
      intro a
      obtain ⟨u, hu⟩ := IsUnit.of_pow_eq_one ((mem_fermatSet n a).mp a.2).2 (by omega : n - 1 ≠ 0)
      exact ⟨⟨u, (mem_powerKernel_iff_mem_fermatSet hn u).mpr (hu.symm ▸ a.2)⟩, Subtype.ext hu⟩
    exact (Nat.card_congr (Equiv.ofBijective f ⟨hi, hs⟩)).symm

/-- Kernel-level form of the prime clause of **Theorem 10.1.1 (1)**: if `n` is prime, the kernel
`powerKernel n` is all of `Zₙ* = (ZMod n)ˣ`. -/
theorem prime_powerKernel_eq_top {n : ℕ} (hcomp : 1 < n) (hn : n.Prime) :
    powerKernel n = ⊤ :=
  by
    letI : Fact n.Prime := ⟨hn⟩
    apply top_unique
    intro u _
    change u ^ (n - 1) = 1
    exact ZMod.units_pow_card_sub_one_eq_one n u

/-- Kernel-level form of the composite clause of **Theorem 10.1.1 (2)**: for composite `n`
(`1 < n` and `n` not prime) with `powerKernel n ≠ ⊤`, i.e. `Lₙ ⊊ Zₙ*`, we have
`Nat.card (powerKernel n) ≤ (n - 1) / 2`. -/
theorem composite_powerKernel_card_le {n : ℕ} (hcomp : 1 < n) (hc : ¬ n.Prime)
    (hproper : powerKernel n ≠ ⊤) :
    Nat.card (powerKernel n) ≤ (n - 1) / 2 :=
  by
    letI : NeZero n := ⟨by omega⟩
    have h0 : (powerKernel n).index ≠ 0 := Subgroup.index_ne_zero_of_finite
    have h1 : (powerKernel n).index ≠ 1 := fun h ↦ hproper (Subgroup.index_eq_one.mp h)
    have hi : 2 ≤ (powerKernel n).index := by omega
    have hb : Nat.card (powerKernel n) * 2 ≤ Nat.card ((ZMod n)ˣ) := by
      calc
        Nat.card (powerKernel n) * 2 ≤ Nat.card (powerKernel n) * (powerKernel n).index :=
          Nat.mul_le_mul_left _ hi
        _ = Nat.card ((ZMod n)ˣ) := (powerKernel n).card_mul_index
    have hc' : Nat.card ((ZMod n)ˣ) < n := by
      rw [Nat.card_eq_fintype_card, ZMod.card_units_eq_totient]
      exact Nat.totient_lt n hcomp
    omega

end Ch10

end
